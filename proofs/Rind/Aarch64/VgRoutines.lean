module
meta import Cosim.ProgsAArch64
meta import Rind.Aarch64.VgCallSail
public import Rind.Aarch64.VgCallSail
public import Rind.Aarch64.VgReleased
public import Rind.Aarch64.RsaPrecompute
public import Rind.Aarch64.VgSha512Ct
public import Rind.Aarch64.VgMlKemReleased
public import Rind.Aarch64.VgMlKem768Ct
public import Rind.VgLeakage
import Rind.Aarch64.VgReady
public import Rind.VgAudit.Artifacts.ChaCha20.AArch64
import all Rind.VgAudit.Artifacts.ChaCha20.AArch64
public import Rind.VgAudit.Artifacts.ChaCha20Poly1305.AArch64
import all Rind.VgAudit.Artifacts.ChaCha20Poly1305.AArch64
public import Rind.VgAudit.Artifacts.EcP384.AArch64
import all Rind.VgAudit.Artifacts.EcP384.AArch64
public import Rind.VgAudit.Artifacts.EcdsaP384.AArch64
import all Rind.VgAudit.Artifacts.EcdsaP384.AArch64
public import Rind.VgAudit.Artifacts.MlKem.AArch64
import all Rind.VgAudit.Artifacts.MlKem.AArch64
public import Rind.VgAudit.Artifacts.Rsa.AArch64
import all Rind.VgAudit.Artifacts.Rsa.AArch64
public import Rind.VgAudit.Proof.Sha512.AArch64.Sha3Backend
import all Rind.VgAudit.Proof.Sha512.AArch64.Sha3Backend
-- The kernel evaluates these definitions, whose bodies are private.
import all ArmPilot.Scope
import all Init.Util
@[expose] public section

/-! Every registered VG routine meets its contract, and leaks only its public
inputs, in ArmPilot runs from its loaded words. -/

namespace ArmPilot.Routine.Linked
open VG VG.AArch64 rind.vg.aarch64 rind.aarch64

-- As in `Rind.Aarch64.Generated.VgCurvePrograms`.
set_option maxRecDepth 100000
set_option exponentiation.threshold 1024

-- The kernel places every routine below. A new registration must pass here to join them.
#guard Cosim.Progs.aarch64Routines.all (placeable ·.2)

theorem vg_chacha20_init_sail : OnSail vg_chacha20_init :=
  onSail _ (artifactInputs vg_chacha20_init.artifact rfl) (vgReady.placeable chacha20_init_ready rfl)

theorem vg_chacha20_apply_neon_sail : OnSail vg_chacha20_apply_neon :=
  onSail _ (artifactInputs vg_chacha20_apply_neon.artifact rfl) (vgReady.placeable chacha20_apply_neon_ready rfl)

theorem vg_chacha20_apply_sve2_sail : OnSail vg_chacha20_apply_sve2 :=
  onSail _ (artifactInputs vg_chacha20_apply_sve2.artifact rfl) (vgReady.placeable chacha20_apply_sve2_ready rfl)

theorem vg_chacha20_poly1305_seal_sve2_sail : OnSail vg_chacha20_poly1305_seal_sve2 :=
  onSail _ (artifactInputs vg_chacha20_poly1305_seal_sve2.artifact rfl) (vgReady.placeable seal_sve2_ready rfl)

theorem vg_chacha20_poly1305_open_sve2_sail : OnSail vg_chacha20_poly1305_open_sve2 :=
  onSail _ (artifactInputs vg_chacha20_poly1305_open_sve2.artifact rfl) (vgReady.placeable open_sve2_ready rfl)

theorem vg_chacha20_poly1305_seal_neon_sail : OnSail vg_chacha20_poly1305_seal_neon :=
  onSail _ (artifactInputs vg_chacha20_poly1305_seal_neon.artifact rfl) (vgReady.placeable seal_neon_ready rfl)

theorem vg_chacha20_poly1305_open_neon_sail : OnSail vg_chacha20_poly1305_open_neon :=
  onSail _ (artifactInputs vg_chacha20_poly1305_open_neon.artifact rfl) (vgReady.placeable open_neon_ready rfl)

theorem vg_ec_p384_public_key_sail : OnSail vg_ec_p384_public_key :=
  onSail _ (artifactInputs vg_ec_p384_public_key.artifact rfl) (vgReady.placeable vg_p384_public_key_ready rfl)

theorem vg_ecdsa_p384_verify_sail : OnSail vg_ecdsa_p384_verify :=
  onSail _ (artifactInputs vg_ecdsa_p384_verify.artifact rfl) (vgReady.placeable vg_p384_verify_ready rfl)

theorem vg_mlkem768_check_ek_sail : OnSail vg_mlkem768_check_ek :=
  onSail _ (artifactInputs vg_mlkem768_check_ek.artifact rfl) (vgReady.placeable mlkem768_check_ek_ready rfl)

theorem vg_mlkem768_encaps_x2_sha3_keccak_sha3_sail : OnSail vg_mlkem768_encaps_x2_sha3_keccak_sha3 :=
  onSail _ (artifactInputs vg_mlkem768_encaps_x2_sha3_keccak_sha3.artifact rfl)
    (vgReady.placeable (mlkem768_encaps_ready false) rfl)

theorem vg_mlkem768_encaps_h_x2_sha3_keccak_sha3_sail : OnSail vg_mlkem768_encaps_h_x2_sha3_keccak_sha3 :=
  onSail _ (artifactInputs vg_mlkem768_encaps_h_x2_sha3_keccak_sha3.artifact rfl)
    (vgReady.placeable (mlkem768_encaps_ready true) rfl)

theorem vg_rsa_public_precompute_sail : OnSail vg_rsa_public_precompute :=
  onSail _ (artifactInputs vg_rsa_public_precompute.artifact rfl) (vgReady.placeable rsa_ready rfl)

theorem vg_sha512_compress_sha512_sail : OnSail vg_sha512_compress_sha512 :=
  onSail vg_sha512_compress_sha512 (fun _ _ h => ⟨h, ⟨rfl,rfl,rfl,rfl,rfl⟩, fun _ post => post⟩)
    (vgReady.placeable sha512_ready rfl)

end ArmPilot.Routine.Linked

namespace rind.aarch64.vgTiming
open VG VG.AArch64 ArmPilot ArmPilot.Routine rind.vg.aarch64 aapcs64 leakage

set_option maxRecDepth 100000
set_option exponentiation.threshold 1024

/-- A state that a contract allows describes the machine. -/
def Described (prog : Prog isa) (stack : Nat) (Pre : State → Prop) (s : Running) : Prop :=
  ∃ a, Related a s.cpu ∧ a.syms = s.image.symbols ∧ a.sp.toNat % 16 = 0 ∧ Tabled (vgTables prog) stack a ∧ Pre a

/-- The machines hold the same values in these registers, in `sp` and in DIT. -/
def Public (rs : List (Fin 31)) (a b : Machine) : Prop := aapcs64.Public rs a b ∧ a.dit = b.dit

theorem gpr {rs : List (Fin 31)} {a b : Machine} {s u : State} (h : Public rs a b) (rel : Related s a)
    (rel' : Related u b) {r : Reg} (listed : rs.any (·.val == r.index) = true := by decide) : s.gpr r = u.gpr r := by
  obtain ⟨q, hq, eq⟩ := List.any_eq_true.mp listed
  rw [← rel.gpr, ← rel'.gpr, ← eq_of_beq eq]
  exact h.1.1 q hq

/-- What VG proves a program leaks is what the release words do. -/
theorem released {name' : String} {src : rind.vg.Source AArch64.target Cosim.Progs.aarch64Routines name'}
    (sail : OnSail src) {code : Code} {prog : Prog isa} {stack : Nat} {K : Inputs isa}
    {PubM : Machine → Machine → Prop} (printed : Cosim.Progs.aarch64Routines.lookup name' = some prog)
    (words : Released code prog) (ready : vgReady prog stack) (contract : K = project src.contract)
    (pub : ∀ {s u a b}, Related s a → Related u b → s.syms = u.syms → PubM a b → K.pub s u)
    (small : stack < 2 ^ 64 := by decide) (fn : code.inline = false := by rfl) :
    code.ConstantTime (Described prog stack K.pre) PubM := by
  obtain rfl : src.code = prog := Option.some.inj (src.printed.symm.trans printed)
  subst contract
  simp only [vgReady, Bool.and_eq_true, decide_eq_true_eq] at ready
  have deep := ready.1.2
  rintro im a b loaded pc ⟨s, rel, syms, align, tabled, pre⟩ ⟨u, rel', syms', align', tabled', pre'⟩ same
  have valid {s : State} (syms : s.syms = im.symbols) (align : s.sp.toNat % 16 = 0)
      (tabled : Tabled (vgTables src.code) stack s) :
      Linked.Valid im.model (fun f ws => (f, ws) ∈ vgTables src.code) s src.code.aarch64Depth :=
    ⟨syms, align, by omega, fun m f _ _ mem => tabled.immutable deep small f mem⟩
  obtain ⟨pcs, data, x, y, run, run', log, log', link, link'⟩ := (sail (words.loaded loaded)).2 pre pre'
    (pub rel rel' (syms.trans syms'.symm) same) rel rel' (valid syms align tabled) (valid syms' align' tabled') rfl pc
  refine ⟨pcs, data, x, y, ⟨.of_model run, ?_⟩, ⟨.of_model run', ?_⟩, log, log'⟩ <;> rw [Code.exit, fn]
  exacts [link, link']

/-- Without a slice of slices, a signature has no descriptors. -/
theorem descs_nil {n : Nat} {ps : List (String × Param)} (h : ps.all fun p => !p.2 matches .slices ..) (v) :
    Sig.descs n ps v = [] := by
  fun_induction Sig.descs n ps v <;> first
    | rfl
    | rename_i ih; exact ih (List.all_eq_true.mpr fun p hp => List.all_eq_true.mp h p (.tail _ hp))
    | exact absurd (List.all_eq_true.mp h _ (.head _)) nofun

/-- The first `n` registers hold the public arguments of a routine that lets `f` leak besides. -/
theorem inputs_pub {stack n : Nat} {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)}
    {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))} {w : Bool} {rs : List (Fin 31)}
    (args : abi.args ((sig.words 64).map (·.bits 64)) = some fun s => (argRegs.take n).map s.gpr)
    (regs : (argRegs.take n).all fun r => rs.any (·.val == r.index)) (plain : sig.params.all fun p => !p.2 matches .slices ..)
    {s u : State} {a b : Machine} (rel : Related s a) (rel' : Related u b) (same : Public rs a b)
    (leaks : ∀ f, leak = some f → Curry.apply (sig.words 64) f ((argRegs.take n).map (a.x ·.index)) a.mem =
      Curry.apply (sig.words 64) f ((argRegs.take n).map (b.x ·.index)) b.mem) :
    (inputs abi stack sig pre leak w).pub s u := by
  have eq : (argRegs.take n).map s.gpr = (argRegs.take n).map u.gpr := by
    exact List.map_congr_left fun r hr => gpr same rel rel' (List.all_eq_true.mp regs r hr)
  have api : abi.pub s u := ⟨rel.sp.symm.trans (same.1.2.trans rel'.sp), rel.dit.symm.trans (same.2.trans rel'.dit)⟩
  simp only [inputs, Sig.contract]
  rw [show abi.args ((sig.words abi.ptrBits).map (·.bits abi.ptrBits)) = _ from args]
  refine ⟨?_, fun i _ => congrArg (fun v : List (BitVec 64) => (v.getD i 0).setWidth _) eq, fun r hr => ?_⟩
  · cases leak with
    | none => exact api
    | some f =>
      refine ⟨api, ?_⟩
      have same := leaks f rfl
      rwa [rel.mem, rel'.mem, show (fun r : Reg => a.x r.index) = s.gpr from funext rel.gpr,
        show (fun r : Reg => b.x r.index) = u.gpr from funext rel'.gpr] at same
  · rw [descs_nil plain] at hr
    cases hr

theorem publicKey_consts {len stack : Nat} (cs : List (String × List (BitVec 64))) {s u : State}
    (h : (publicKeyContract len abi stack).pub s u) (syms : s.syms = u.syms) :
    (publicKeyContract len (abi.withConsts cs) stack).pub s u := by
  cases cs with
  | nil => exact h
  | cons => exact ⟨⟨h.1, fun _ _ => congrFun syms _⟩, h.2⟩

theorem verifyHash_consts {len stack : Nat} (cs : List (String × List (BitVec 64))) {s u : State}
    (h : (verifyHashContract len abi stack).pub s u) (syms : s.syms = u.syms) :
    (verifyHashContract len (abi.withConsts cs) stack).pub s u := by
  cases cs with
  | nil => exact h
  | cons => exact ⟨⟨⟨h.1.1, fun _ _ => congrFun syms _⟩, h.1.2⟩, h.2⟩

/-- `Public`, for a routine that also lets `f` of the entry leak. -/
def Leaks {α : Type} (f : Machine → α) (rs : List (Fin 31)) (a b : Machine) : Prop := Public rs a b ∧ f a = f b

theorem rsa : release.vg.vg_rsa_public_precompute.ConstantTime
    (Described VG.Impl.Rsa.AArch64.Fn.publicPrecompute 0 (rsaPublicPrecomputeInputs abi).pre)
    (Leaks (fun a => memoryBytes a.mem (a.x 2) (a.x 3).toNat) [0, 1, 2, 3, 4, 5]) :=
  released Linked.vg_rsa_public_precompute_sail rfl rsa_released rsa_ready rfl fun rel rel' _ same =>
    inputs_pub (n := 6) rfl rfl rfl rel rel' same.1 fun _ h => by
      cases h
      exact congrArg (List.map BitVec.toNat) same.2

theorem sha512 : release.vg.vg_sha512_compress_sha512.ConstantTime
    (Described sha512CompressProgram 0 sha512CompressInputs.pre) (Public [0, 1, 2, 3]) :=
  -- `sha512_compress_code` reads its round constants from VG's specification.
  (show sha512CompressProgram = sha512_compress_code from rfl) ▸ released Linked.vg_sha512_compress_sha512_sail rfl sha512_released sha512_ready rfl fun rel rel' _ same =>
    ⟨gpr same rel rel', gpr same rel rel', gpr same rel rel', gpr same rel rel',
      rel.sp.symm.trans (same.1.2.trans rel'.sp)⟩

theorem chacha20Init : release.vg.vg_chacha20_init.ConstantTime
    (Described chacha20_init_code 0 (chacha20InitContract abi 0).pre) (Public [0, 1, 2]) :=
  released Linked.vg_chacha20_init_sail rfl chacha20_init_released chacha20_init_ready rfl fun rel rel' _ same =>
    inputs_pub (n := 3) rfl rfl rfl rel rel' same nofun

/-- The state's count of keystream bytes left, which its block counter and the lengths so far determine. -/
def left (a : Machine) : BitVec 64 := Mem.readW a.mem (a.x 0 + 128) 64

theorem apply_pub {s u : State} {a b : Machine} (rel : Related s a) (rel' : Related u b)
    (same : Leaks left [0, 1, 2] a b) : (chacha20ApplyContract abi 0).pub s u :=
  inputs_pub (n := 3) rfl rfl rfl rel rel' same.1 fun _ h => by
    cases h
    exact congrArg (fun w : BitVec 64 => [w.toNat]) same.2

theorem chacha20ApplyNeon : release.vg.vg_chacha20_apply_neon.ConstantTime
    (Described chacha20_apply_neon_code 0 (chacha20ApplyContract abi 0).pre) (Leaks left [0, 1, 2]) :=
  released Linked.vg_chacha20_apply_neon_sail rfl chacha20_apply_neon_released chacha20_apply_neon_ready rfl
    fun rel rel' _ => apply_pub rel rel'

theorem chacha20ApplySve2 : release.vg.vg_chacha20_apply_sve2.ConstantTime
    (Described chacha20_apply_sve2_code 0 (chacha20ApplyContract abi 0).pre) (Leaks left [0, 1, 2]) :=
  released Linked.vg_chacha20_apply_sve2_sail rfl chacha20_apply_sve2_released chacha20_apply_sve2_ready rfl
    fun rel rel' _ => apply_pub rel rel'

theorem seal_pub {s u : State} {a b : Machine} (rel : Related s a) (rel' : Related u b)
    (same : Public [0, 1, 2, 3, 4, 5, 6] a b) : (sealContract abi 1280).pub s u :=
  inputs_pub (n := 7) rfl rfl rfl rel rel' same nofun

theorem sealNeon : release.vg.vg_chacha20_poly1305_seal_neon.ConstantTime
    (Described seal_neon_code 1280 (sealContract abi 1280).pre) (Public [0, 1, 2, 3, 4, 5, 6]) :=
  released Linked.vg_chacha20_poly1305_seal_neon_sail rfl seal_neon_released seal_neon_ready rfl
    fun rel rel' _ => seal_pub rel rel'

theorem sealSve2 : release.vg.vg_chacha20_poly1305_seal_sve2.ConstantTime
    (Described seal_sve2_code 1280 (sealContract abi 1280).pre) (Public [0, 1, 2, 3, 4, 5, 6]) :=
  released Linked.vg_chacha20_poly1305_seal_sve2_sail rfl seal_sve2_released seal_sve2_ready rfl
    fun rel rel' _ => seal_pub rel rel'

/-- Whether the tag is right. -/
def verdict (a : Machine) : Bool :=
  (spec.chacha20poly1305.open (memoryBytes a.mem (a.x 0) 32) (memoryBytes a.mem (a.x 1) 12)
    (memoryBytes a.mem (a.x 2) (a.x 3).toNat) (memoryBytes a.mem (a.x 4) (a.x 5).toNat)
    (memoryBytes a.mem (a.x 6) 16)).2

theorem open_pub {s u : State} {a b : Machine} (rel : Related s a) (rel' : Related u b)
    (same : Leaks verdict [0, 1, 2, 3, 4, 5, 6] a b) : (openZeroContract abi 1312).pub s u :=
  inputs_pub (n := 7) rfl rfl rfl rel rel' same.1 fun _ h => by
    cases h
    exact congrArg (fun c : Bool => [if c then 1 else 0]) same.2

theorem openNeon : release.vg.vg_chacha20_poly1305_open_neon.ConstantTime
    (Described open_neon_code 1312 (openZeroContract abi 1312).pre) (Leaks verdict [0, 1, 2, 3, 4, 5, 6]) :=
  released Linked.vg_chacha20_poly1305_open_neon_sail rfl open_neon_released open_neon_ready (openZero_eq ..)
    fun rel rel' _ => open_pub rel rel'

theorem openSve2 : release.vg.vg_chacha20_poly1305_open_sve2.ConstantTime
    (Described open_sve2_code 1312 (openZeroContract abi 1312).pre) (Leaks verdict [0, 1, 2, 3, 4, 5, 6]) :=
  released Linked.vg_chacha20_poly1305_open_sve2_sail rfl open_sve2_released open_sve2_ready (openZero_eq ..)
    fun rel rel' _ => open_pub rel rel'

theorem publicKey_pub {len : Nat} (cs) {s u : State} {a b : Machine} (rel : Related s a) (rel' : Related u b)
    (syms : s.syms = u.syms) (same : Public [0, 1, 2] a b) :
    (publicKeyContract len (abi.withConsts cs) 0).pub s u :=
  publicKey_consts cs (inputs_pub (n := 3) rfl rfl rfl rel rel' same nofun) syms

/-- The inputs of ECDSA verification: the public key, the digest and the signature. -/
def verified (len : Nat) (a : Machine) : List (BitVec 8) :=
  memoryBytes a.mem (a.x 0) (2 * len + 1) ++ memoryBytes a.mem (a.x 1) (a.x 2).toNat ++
    memoryBytes a.mem (a.x 3) (2 * len)

theorem verify_pub {len : Nat} (cs) {s u : State} {a b : Machine} (rel : Related s a) (rel' : Related u b)
    (syms : s.syms = u.syms) (same : Leaks (verified len) [0, 1, 2, 3, 4] a b) :
    (verifyHashContract len (abi.withConsts cs) 80).pub s u :=
  verifyHash_consts cs (inputs_pub (n := 5) rfl rfl rfl rel rel' same.1 fun _ h => by
    cases h
    exact congrArg (List.map BitVec.toNat) same.2) syms

theorem p384PublicKey : release.vg.vg_ec_p384_public_key.ConstantTime
    (Described vg_p384_public_key_code 0 (publicKeyContract 48 (abi.withConsts vg_p384_public_key_consts) 0).pre)
    (Public [0, 1, 2]) :=
  released Linked.vg_ec_p384_public_key_sail rfl vg_p384_public_key_released vg_p384_public_key_ready rfl
    fun rel rel' => publicKey_pub _ rel rel'

theorem p384Verify : release.vg.vg_ecdsa_p384_verify.ConstantTime
    (Described vg_p384_verify_code 80 (verifyHashContract 48 (abi.withConsts vg_p384_verify_consts) 80).pre)
    (Leaks (verified 48) [0, 1, 2, 3, 4]) :=
  released Linked.vg_ecdsa_p384_verify_sail rfl vg_p384_verify_released vg_p384_verify_ready rfl
    fun rel rel' => verify_pub _ rel rel'

theorem mlkemCheckEk : release.vg.vg_mlkem768_check_ek.ConstantTime
    (Described VG.Impl.MlKem.AArch64.Fn.checkEk 0 (checkEkContract abi).pre) (Public [0]) :=
  released Linked.vg_mlkem768_check_ek_sail rfl mlkem768_check_ek_released mlkem768_check_ek_ready rfl
    fun rel rel' _ same => inputs_pub (n := 1) rfl rfl rfl rel rel' same nofun

def rho (a : Machine) : List (BitVec 8) := (memoryBytes a.mem (a.x 0) 1184).drop 1152

theorem mlkemAbi_pub {s u : State} (h : abi.pub s u) (syms : s.syms = u.syms) :
    (encapsAbi VG.Impl.Sha3.AArch64.Sha3.Vector.callee).pub s u :=
  ⟨⟨h, fun _ _ => congrFun syms _⟩, fun _ _ => congrFun syms _⟩

theorem mlkemEncaps : release.vg.vg_mlkem768_encaps_x2_sha3_keccak_sha3.ConstantTime
    (Described (mlkem768EncapsCode false) 192
      (encapsContract (encapsAbi VG.Impl.Sha3.AArch64.Sha3.Vector.callee) 192).pre)
    (Leaks rho [0, 1, 2, 3, 4]) :=
  released Linked.vg_mlkem768_encaps_x2_sha3_keccak_sha3_sail rfl mlkem768_encaps_released
    (mlkem768_encaps_ready false) rfl fun rel rel' syms same => by
      have plain : (encapsContract abi 192).pub _ _ := inputs_pub (n := 5) rfl rfl rfl rel rel' same.1 fun _ h => by
        cases h
        exact congrArg (fun bs => (bs.take 32).map BitVec.toNat) same.2
      exact ⟨⟨mlkemAbi_pub plain.1.1 syms, plain.1.2⟩, plain.2⟩

theorem mlkemEncapsH : release.vg.vg_mlkem768_encaps_h_x2_sha3_keccak_sha3.ConstantTime
    (Described (mlkem768EncapsCode true) 192
      (encapsHContract (encapsAbi VG.Impl.Sha3.AArch64.Sha3.Vector.callee) 192).pre)
    (Leaks rho [0, 1, 2, 3, 4, 5]) :=
  released Linked.vg_mlkem768_encaps_h_x2_sha3_keccak_sha3_sail rfl mlkem768_encaps_h_released
    (mlkem768_encaps_ready true) (encapsH_eq ..) fun rel rel' syms same => by
      have plain : (encapsHContract abi 192).pub _ _ := inputs_pub (n := 6) rfl rfl rfl rel rel' same.1 fun _ h => by
        cases h
        exact congrArg (fun bs => (bs.take 32).map BitVec.toNat) same.2
      exact ⟨⟨mlkemAbi_pub plain.1.1 syms, plain.1.2⟩, plain.2⟩
end rind.aarch64.vgTiming
