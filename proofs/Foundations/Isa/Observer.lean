module
public import Kraken.X64.Semantics

/-!
Unaudited x86 leakage policy. Like the source traces, record data access
starts and timing operands as words. The instruction and layout are public.
Only direct control transfers and returns are in scope. A return reveals
the target it pops, which no access address or branch bit implies.
-/
@[expose] public section
namespace X86Observer

inductive Event where
  | word (value : BitVec 64)
  | branch (taken : Bool)

/-- Information lost by execution. Extend this whitelist only after checking
the timing policy. In particular there is no masked or compress instruction
in this revision of Kraken. A shift by CL reveals its masked count. Vector
shifts, rotates and double shifts appear only with immediate counts. -/
def before [Kraken.Labels] (k : MachineData) (p : Std.Rco Int64) :
    Instr → Option (List Event)
  | .regular .W64 w op =>
    match op with
    | .prefetch .t0 a =>
      some [.word (a.interp (address_size := ⟨.W64⟩) k.regs p)]
    | .popcnt _ (.reg r) => some [.word ((k.regs.get r).zeroExtend 64)]
    | .jrcxz _ => some [.branch (k.regs.get (.low .rcx .W64) == 0)]
    | .jcc cond _ => some [.branch (cond.interp k.status)]
    | .jmp (.rel _) | .call (.rel _) | .ret | .nop _ | .push .. | .pop ..
    | .mov .. | .movzx .. | .lea .. | .cmovcc .. | .not .. | .xchg .. | .bswap ..
    | .mul .. | .imul .. | .neg ..
    | .rorx .. | .shlx .. | .shrx .. | .adcx .. | .adox .. | .mulx ..
    | .add .. | .adc .. | .sub .. | .sbb .. | .and .. | .or .. | .xor ..
    | .cmp .. | .test .. | .inc .. | .dec ..
    | .shl _ (.imm8 _) | .shr _ (.imm8 _) | .sar _ (.imm8 _) | .rol _ (.imm8 _) | .ror _ (.imm8 _)
    | .shld _ _ (.imm8 _) | .shrd _ _ (.imm8 _) => some []
    | .shl _ .cl | .shr _ .cl | .sar _ .cl =>
      some [.word (.ofNat 64 (ShiftCountExpr.interpMasked .cl k p w))]
    | _ => none
  | .avx .W64 w op =>
    match op with
    -- Like MOVDQU, legacy MOVUPS only transfers bits. The read or write
    -- address is recorded by `all` from the memory effect.
    | .movups (.avx _) (.mem _) | .movups (.mem _) (.avx _) =>
      match w with
      | .W128 => some []
      | _ => none
    | .movdqa .. | .movdqu .. | .vmovdqa .. | .vmovdqu .. | .vmovdqu32 .. | .vmovIn .. | .vmovOut .. | .vmovq ..
    | .vpadd .. | .vpshufb .. | .vpternlogd .. | .vinserti64x4 .. | .vzeroupper
    | .vpand .. | .vpandn .. | .vpor .. | .vpxor .. | .vpunpckl .. | .vpunpckh .. | .vpror ..
    | .vperm2i128 ..
    | .vpsll _ _ _ (.imm8 _) | .vpsrl _ _ _ (.imm8 _)
    | .padd .. | .pshufb .. | .palignr .. | .pblendw .. | .pshufd ..
    | .pand .. | .pandn .. | .por .. | .pxor .. | .punpckl .. | .punpckh ..
    | .psll _ _ (.imm8 _) | .psrl _ _ (.imm8 _)
    | .sha256rnds2 .. | .sha256msg1 .. | .sha256msg2 .. => some []
    | _ => none
  | _ => none

/-- Follow Kraken's effects, including every choice of undefined values.
Faults, MMIO and unimplemented operations cannot satisfy any postcondition. -/
def all (post : List Event → MachineState → Prop) : Effects → Prop
  | .done a => post [] a
  | @Kraken.Effects.undefined _ _ _ cont => ∀ v, all post (cont v)
  | .require_exec_access _ cont => all post (cont ())
  | .require_read_access span cont | .require_write_access span cont =>
    all (fun t => post (.word (.ofNat 64 span.lower.val) :: t)) (cont ())
  | _ => False

/-- Information revealed by where execution continues: a return's target. -/
def after : Instr → List Event → MachineState → List Event
  | .regular .W64 _ .ret, t, out => t ++ [.word out.pc.toBitVec]
  | _, t, _ => t

/-- Observe the same instruction that produces the final machine state. -/
def observe [Kraken.Labels] (i : Instr) (k : MachineData) (p : Std.Rco Int64)
    (post : List Event → MachineState → Prop) : Prop :=
  match before k p i with
  | none => False
  | some pre => all (fun t out => post (pre ++ after i t out) out)
      (i.interp k p (fun a => .done ⟨a, p.upper⟩) (fun pc a => .done ⟨a, pc⟩))

end X86Observer
