-- Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
-- SPDX-License-Identifier: Apache-2.0

module
public import Rind.Aarch64.Funs
public import Rind.Aarch64.VgSha512
public import Rind.Sha2Lemmas
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# rind's SHA-512 block functions on aarch64

aws-lc-verification's NSym proof that aws-lc's `sha512_block_data_order_nohw`
computes `sha512_block_data_order_array_spec`, at the revision rind's README
cites (79730247), restated as an axiom about the opaque Rust wrapper
`compress_aligned` around rind's copy of that routine. rind copies it from aws-lc
d313cb9c, whose `sha512-armv8.pl` is the proven c21d40da's.

aws-lc-verification's SAW proof of the C assumes that spec on aarch64 and its
NSym proof discharges it, with the caveats its README lists: NSym's spec of
the block loop, `processBlocks_rec`, recurses from the last block where
cryptol-specs' `processBlocks` loops from the first (ArmSpecGap), which
`compress` restates as the first; and its block function,
`processBlock_Common_rec`, is `processBlock_Common` by `SHA512rec.icry`'s
`:prove processBlock_Common_equiv`. The spec's preconditions hold for every
call `compress_aligned`'s safety contract allows: `state` and `blocks` are
distinct allocations, both 8-byte aligned, the state as a `[u64; 8]` and the
input as an `Aligned`, which only an address check or an `align(8)` block
builds, behind its module's privacy, and `blocks` is a whole number of
blocks, at least one and, as a slice, fewer than 2^57. `compress_nohw`, which
is proven here, passes its input where it is aligned and an aligned copy of
each block otherwise.

The restatement, and that rind's naked function is aws-lc's object code with
the wrapper passing the pointers and block count the spec names, are trusted.

On the SHA-512 instructions rind runs pyca/verified-garbage's routine
instead, whose contract `Rind.Aarch64.VgSha512` restates.
-/

namespace rind.aarch64

/-- SAW assumes this specification of `sha512_block_data_order_nohw` on
Neoverse N1. NSym proves its recursive SHA-512 postcondition of that
symbol with the state initialization and preconditions below. Its
memory regions require the state and the input 8-byte aligned, which holds
for every call: the state is a `[u64; 8]`, and the input an `Aligned`, which
only `Aligned::new`, given an aligned slice, and `Block::aligned`, of an
`align(8)` block, build, as the `aligned` module keeps their fields private.
[SAW specification](https://github.com/awslabs/aws-lc-verification/blob/797302470c1703cbb1a3a6fa98daffef0bfd3d80/SAW/proof/SHA512/SHA512-common-specs.saw#L101) and [NSym postcondition](https://github.com/awslabs/aws-lc-verification/blob/797302470c1703cbb1a3a6fa98daffef0bfd3d80/NSym/proof/proofs/SHA512/sha512_block_data_order_unbounded.ml#L191).

```saw
let sha512_block_data_order_array_spec = do {
  // Precondition: The function uses the AVX+shrd code path
  global_alloc_init cap_sym {{ machine_cap }};

  // Precondition: `state_ptr` points to an array of 8 64 bit integers
  (state, state_ptr) <- ptr_to_fresh "state" (llvm_array 8 i64);

  // Precondition: `data_ptr` points to const memory that contains `num`
  // message blocks
  num <- crucible_fresh_var "num" i64;
  let len = {{ num * `SHA512_CBLOCK }};
  (data, data_ptr) <- ptr_to_fresh_array_readonly "data" len;

  crucible_precond {{ len != 0 }};

  // Call function with `state_ptr`, `data_ptr`, and `num`
  crucible_execute_func [state_ptr, data_ptr, (crucible_term num)];

  // Postcondition: The function has not changed the variable that decides the AVX+shrd code path
  global_points_to cap_sym {{ machine_cap }};

  // Postcondition: The data pointed to by `state_ptr` is equivalent to the
  // return value of the processBlock_Common Cryptol spec function applied to `state`
  // and `data`.
  crucible_points_to state_ptr (crucible_term {{ processBlocks state data 0 num }});
};
```

```saw
let func = if eval_bool {{ARCH@@[0..2] == "X86"}}
           then "sha512_block_data_order_avx"
           else if eval_bool {{MicroARCH == "neoverse_n1"}}
                then "sha512_block_data_order_nohw"
                else "sha512_block_data_order_hw";
```

```saw
sha512_block_data_order_array_ov <- llvm_verify_or_assume_fixpoint_asm m "../../build/x86/crypto/crypto_test" func
  [ ("K512", 5120) // Initializes the global for round constants, called K, at a size of 5120 bytes
  ]
  true
  {{ processBlocksLoop }}
  sha512_block_data_order_array_spec
  (do {
    simplify (cryptol_ss ());
    simplify (addsimps thms empty_ss);
    simplify (addsimp concat_assoc_thm empty_ss);
    goal_eval_unint ["processBlocksLoop", "S0", "S1", "s0", "s1", "Ch"];
    simplify (addsimps thms empty_ss);
    w4_unint_z3 ["processBlocksLoop", "S0", "S1", "s0", "s1", "Ch"];
  });
```

```saw
let llvm_verify_or_assume_fixpoint_asm m bin func globals pathsat loop spec tactic =
if asm_switch
  then if do_prove
       then llvm_verify_fixpoint_x86 m bin func globals pathsat loop spec tactic
       else crucible_llvm_unsafe_assume_spec m func spec
  else crucible_llvm_unsafe_assume_spec m func spec;
```

```ocaml
let state =
  Sha512_block_data_order_init.sha512_block_data_order_init_state
    ~num_blocks:num_blocks
    ~ctx_base:ctx_base
    ~ctx:(Some ctx)
    ~input_base:input_base
    ~input:None
    "State initialized for sha512_block_data_order.";;
```

```ocaml
let state =
  State.add_preconditions
    [(bvlt 64 (cb 64 0) num_blocks);
     (bveq 7 (bv_partsel num_blocks 57 7) bv_zero);]
    state;;
```

```ocaml
  let state =
    State.add_separate_mem_region
      ~name:"ctx_region" ~aw:64 ~dw:64
      ~base_addr:ctx_base ~size:(cb 64 (digest_size / 8))
      ~alignment:8
      state
  in
  let state =
    State.add_separate_mem_region
      ~name:"input_region" ~aw:64 ~dw:64
      ~base_addr:input_base
      ~size:num_bytes
      ~alignment:8
      state
  in
```

```ocaml
let loop_postcondition =
  let open State in
  let open Sha512_block_data_order_init in
  Assert
    ("sha512_block_data_order_loop_postcondition",
     (fun s ->
        (let n = Cryptol.CryBV(num_blocks) in
         let input = Cryptol.CryMem(input_region.memory) in
         let ctx_flat = Cryptol.join "0x8" "0x40" Cryptol.Bit (Cryptol.toCry2Dim ctx) in
         let spec_digest = (Cryptol.rev_digest_blocks
                             (Sha2.processblocks_rec ctx_flat n input)) in
         let (_, impl_digest) =
           (encapsulate ~name:"SHA512_BLK_IMPL"
              (read_mem_data 64 (State.make_pointer (sb 64 "ctx_base")) s))
         in
         (band_list
            [(bveq 64 (input_ptr s).offset (end_of_input_ptr s).offset);
             (bveq 512 impl_digest spec_digest)]))));;

add_assertion ~loop_id:0 loop_postcondition
  ~solver_options:Smtverify.all_checks_solver_defaults
  LoopPostCondition;;
```

```ocaml
      ~program_loc:Sha512_program.sha512_block_data_order_start_address
      ~program:Sha512_program.sha512_block_data_order_bytes
      ~pc:Sha512_program.sha512_block_data_order_start_address
```

```ocaml
let (sha512_block_data_order_start_address, sha512_block_data_order_dump) =
  Elf.symbol_contents ~section_name:".symtab" "sha512_block_data_order_nohw" elf;;
let sha512_block_data_order_bytes =
  (Elf.uint32_list_of_data sha512_block_data_order_dump);;
```
-/
@[step]
axiom compress_aligned_spec (state : Std.Array U64 8#usize) (blocks : low.aarch64.sha512.aligned.Aligned)
    (hm : blocks.bytes.length % 128 = 0) (hn : blocks.bytes.length ≠ 0) :
    low.aarch64.sha512.aligned.compress_aligned state blocks ⦃ r => r.val = compress state.val blocks.bytes.val ⦄

/-- The scalar path's loop over input that is not aligned compresses each
block in turn, through its aligned copy. -/
theorem compress_nohw_loop_spec (rest : Slice U8) (state : Std.Array U64 8#usize)
    (hm : rest.length % 128 = 0) :
    low.aarch64.sha512.compress_nohw_loop rest state ⦃ r => r.val = compress state.val rest.val ⦄ := by
  unfold low.aarch64.sha512.compress_nohw_loop
  apply loop.spec_decr_nat (fun x => x.1.length)
    (fun x => x.1.length % 128 = 0 ∧ compress x.2.val x.1.val = compress state.val rest.val)
  · rintro ⟨r, s⟩ ⟨hr, hc⟩
    simp only at hr hc
    unfold low.aarch64.sha512.compress_nohw_loop.body
    unfold core.slice.Slice.split_first_chunk
    by_cases hl : (128#usize).val ≤ r.length
    · simp only [dite_eq_left hl, low.aarch64.sha512.aligned.Block.new,
        low.aarch64.sha512.aligned.Block.aligned]
      step
      have h128 : 128 ≤ r.val.length := by simpa [Slice.length] using hl
      step with compress_aligned_spec as ⟨s', hs'⟩
      simp_all [Slice.length]
      refine ⟨by omega, ?_, by omega⟩
      rw [← compress_append _ _ _ (by simp; omega), List.take_append_drop, hc]
    · simp only [dite_eq_right hl]
      have : r.val = [] := by
        apply List.eq_nil_of_length_eq_zero
        simp [Slice.length] at hl hr; omega
      simpa [this] using hc
  · exact ⟨hm, rfl⟩

/-- The scalar path: the routine on the input where it is aligned, and on an
aligned copy of each block otherwise. -/
@[step]
theorem compress_nohw_spec (state : Std.Array U64 8#usize) (blocks : Slice U8)
    (hm : blocks.length % 128 = 0) (hn : blocks.length ≠ 0) :
    low.aarch64.sha512.compress_nohw state blocks ⦃ r => r.val = compress state.val blocks.val ⦄ := by
  unfold low.aarch64.sha512.compress_nohw low.aarch64.sha512.aligned.Aligned.new low.aarch64.sha512.aligned.is_aligned
  cases ha : sha512.addressAligned blocks
  · simpa using compress_nohw_loop_spec blocks state hm
  · simp
    step with compress_aligned_spec
    simp_all

/-- rind's SHA-512 dispatch checks the CPU for the SHA-512 instructions without
failing, and its entry guard and the debug build's check that one is held
pass. None reads an input. -/
def RunsSha512 : Prop :=
  (∃ e, low.entry.Entry.new_secret = ok e) ∧ low.entry.Entry.assert_held = ok () ∧
    ∃ c, low.aarch64.cpu.HaveSha3.check = ok c

@[step]
theorem sha512_new_secret_spec (h : RunsSha512) : low.entry.Entry.new_secret ⦃ _ => True ⦄ := by
  obtain ⟨⟨e, he⟩, -⟩ := h
  simp [he]

@[step]
theorem assert_held_spec (h : RunsSha512) : low.entry.Entry.assert_held ⦃ _ => True ⦄ := by
  obtain ⟨-, he, -⟩ := h
  simp [he]

/-- The entry guard is held, as `ct_equal` checks, which every target's
`RunsSha512` states. -/
theorem RunsSha512.held (h : RunsSha512) : low.entry.Entry.assert_held = ok () := h.2.1

/-- The dispatch runs either routine on a whole number of blocks, and returns
the state for none. -/
@[step]
theorem sha512_compress_blocks_spec (h : RunsSha512) (state : Std.Array U64 8#usize)
    (blocks : Slice U8) (hm : blocks.length % 128 = 0) :
    low.aarch64.sha512.sha512_compress_blocks state blocks ⦃ r =>
      r.val = compress state.val blocks.val ⦄ := by
  obtain ⟨-, -, c, hc⟩ := h
  unfold low.aarch64.sha512.sha512_compress_blocks
  step*
  · simp_all [compress_short]
  · rw [hc]
    cases c with
    | none =>
      step with compress_nohw_spec
      simp_all
    | some c =>
      step with compress_hw_spec
      simp_all

end rind.aarch64
