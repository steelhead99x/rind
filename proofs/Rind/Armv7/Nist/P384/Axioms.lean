module
public import Rind.Armv7.Nist.P384.OrderOps
public import Rind.Armv7.Nist.P384.Coordinates
public import Rind.Armv7.Nist.P384.Row
public import Rind.Armv7.P384AgreementKeyLoad
public import Rind.Armv7.EcdsaPanicFree
import Rind.HypothesisWitness
import all Rind.FunsExternal
import all Rind.Armv7.FunsExternal
import Rind.Armv7.Nist.Witnesses
@[expose] public section
set_option rind.requireWitness true
open rind.armv7.nist.P384

/-! Pin the dependencies of the ARMv7 P-384 arithmetic, SHA-384 and public APIs. -/

/-- info: rind.witness.noArguments witnesses rind.armv7.nist.P384.order_n384; outside facts: [] -/
#guard_msgs in
#check_witness order_n384 using rind.witness.noArguments

/-- info: 'rind.armv7.nist.P384.order_n384' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms order_n384

/-- info: rind.armv7.witness.modinv witnesses rind.armv7.nist.P384.modinv_n384; outside facts: [] -/
#guard_msgs in
#check_witness modinv_n384 using rind.armv7.witness.modinv

/-- info: 'rind.armv7.nist.P384.modinv_n384' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms modinv_n384

/-- info: rind.armv7.witness.p384arith.mulWide witnesses rind.armv7.nist.P384.mul_wide_spec; outside facts: [] -/
#guard_msgs in
#check_witness mul_wide_spec using rind.armv7.witness.p384arith.mulWide

/-- info: 'rind.armv7.nist.P384.mul_wide_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mul_wide_spec

/-- info: rind.armv7.witness.p384arith.sqrWide witnesses rind.armv7.nist.P384.sqr_wide_spec; outside facts: [] -/
#guard_msgs in
#check_witness sqr_wide_spec using rind.armv7.witness.p384arith.sqrWide

/-- info: 'rind.armv7.nist.P384.sqr_wide_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sqr_wide_spec

/-- info: rind.armv7.witness.p384arith.split witnesses rind.armv7.nist.P384.split_spec; outside facts: [] -/
#guard_msgs in
#check_witness split_spec using rind.armv7.witness.p384arith.split

/-- info: 'rind.armv7.nist.P384.split_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms split_spec

/-- info: rind.armv7.witness.p384arith.sqrWide witnesses rind.armv7.nist.P384.join_spec; outside facts: [] -/
#guard_msgs in
#check_witness join_spec using rind.armv7.witness.p384arith.sqrWide

/-- info: 'rind.armv7.nist.P384.join_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms join_spec

/-- info: rind.armv7.witness.p384arith.reduceN witnesses rind.armv7.nist.P384.reduce_n_spec; outside facts: [] -/
#guard_msgs in
#check_witness reduce_n_spec using rind.armv7.witness.p384arith.reduceN

/-- info: 'rind.armv7.nist.P384.reduce_n_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p384_selectznz_spec] -/
#guard_msgs in
#print axioms reduce_n_spec

/-- info: rind.armv7.witness.p384arith.reduceP witnesses rind.armv7.nist.P384.reduce_p_spec; outside facts: [] -/
#guard_msgs in
#check_witness reduce_p_spec using rind.armv7.witness.p384arith.reduceP

/-- info: 'rind.armv7.nist.P384.reduce_p_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p384_selectznz_spec] -/
#guard_msgs in
#print axioms reduce_p_spec

/-- info: rind.armv7.witness.p384arith.words witnesses rind.armv7.nist.P384.bignum_mod_n384_spec; outside facts: [] -/
#guard_msgs in
#check_witness bignum_mod_n384_spec using rind.armv7.witness.p384arith.words

/-- info: 'rind.armv7.nist.P384.bignum_mod_n384_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p384_selectznz_spec] -/
#guard_msgs in
#print axioms bignum_mod_n384_spec

/-- info: rind.armv7.witness.p384arith.words witnesses rind.armv7.nist.P384.bignum_tomont_p384_spec; outside facts: [] -/
#guard_msgs in
#check_witness bignum_tomont_p384_spec using rind.armv7.witness.p384arith.words

/-- info: 'rind.armv7.nist.P384.bignum_tomont_p384_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p384_selectznz_spec,
 fiat_p384_to_montgomery_spec] -/
#guard_msgs in
#print axioms bignum_tomont_p384_spec

/-- info: rind.armv7.witness.p384arith.unary witnesses rind.armv7.nist.P384.bignum_demont_p384_spec; outside facts: [] -/
#guard_msgs in
#check_witness bignum_demont_p384_spec using rind.armv7.witness.p384arith.unary

/-- info: 'rind.armv7.nist.P384.bignum_demont_p384_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p384_from_montgomery_spec] -/
#guard_msgs in
#print axioms bignum_demont_p384_spec

/-- info: rind.armv7.witness.p384arith.unary witnesses rind.armv7.nist.P384.bignum_neg_p384_spec; outside facts: [] -/
#guard_msgs in
#check_witness bignum_neg_p384_spec using rind.armv7.witness.p384arith.unary

/-- info: 'rind.armv7.nist.P384.bignum_neg_p384_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p384_opp_spec] -/
#guard_msgs in
#print axioms bignum_neg_p384_spec

/-- info: rind.armv7.witness.p384arith.binary witnesses rind.armv7.nist.P384.bignum_add_p384_spec; outside facts: [] -/
#guard_msgs in
#check_witness bignum_add_p384_spec using rind.armv7.witness.p384arith.binary

/-- info: 'rind.armv7.nist.P384.bignum_add_p384_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p384_add_spec] -/
#guard_msgs in
#print axioms bignum_add_p384_spec

/-- info: rind.armv7.witness.p384arith.binary witnesses rind.armv7.nist.P384.bignum_montmul_p384_spec; outside facts: [] -/
#guard_msgs in
#check_witness bignum_montmul_p384_spec using rind.armv7.witness.p384arith.binary

/-- info: 'rind.armv7.nist.P384.bignum_montmul_p384_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p384_selectznz_spec] -/
#guard_msgs in
#print axioms bignum_montmul_p384_spec

/-- info: rind.armv7.witness.p384arith.unary witnesses rind.armv7.nist.P384.bignum_montsqr_p384_spec; outside facts: [] -/
#guard_msgs in
#check_witness bignum_montsqr_p384_spec using rind.armv7.witness.p384arith.unary

/-- info: 'rind.armv7.nist.P384.bignum_montsqr_p384_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p384_selectznz_spec] -/
#guard_msgs in
#print axioms bignum_montsqr_p384_spec

/-- info: rind.armv7.witness.p384arith.words witnesses rind.armv7.nist.P384.bignum_inv_p384_spec; outside facts: [] -/
#guard_msgs in
#check_witness bignum_inv_p384_spec using rind.armv7.witness.p384arith.words

/-- info: 'rind.armv7.nist.P384.bignum_inv_p384_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p384_from_montgomery_spec,
 fiat_p384_selectznz_spec,
 fiat_p384_to_montgomery_spec] -/
#guard_msgs in
#print axioms bignum_inv_p384_spec

/-- info: rind.armv7.witness.p384arith.orderBinary witnesses rind.armv7.nist.P384.bignum_montmul_spec; outside facts: [] -/
#guard_msgs in
#check_witness bignum_montmul_spec using rind.armv7.witness.p384arith.orderBinary

/-- info: 'rind.armv7.nist.P384.bignum_montmul_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p384_selectznz_spec] -/
#guard_msgs in
#print axioms bignum_montmul_spec

/-- info: rind.armv7.witness.p384arith.orderBinary witnesses rind.armv7.nist.P384.bignum_modadd_spec; outside facts: [] -/
#guard_msgs in
#check_witness bignum_modadd_spec using rind.armv7.witness.p384arith.orderBinary

/-- info: 'rind.armv7.nist.P384.bignum_modadd_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p384_scalar_add_spec] -/
#guard_msgs in
#print axioms bignum_modadd_spec

/-- info: rind.armv7.witness.p384arith.orderUnary witnesses rind.armv7.nist.P384.bignum_demont_spec; outside facts: [] -/
#guard_msgs in
#check_witness bignum_demont_spec using rind.armv7.witness.p384arith.orderUnary

/-- info: 'rind.armv7.nist.P384.bignum_demont_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p384_scalar_from_montgomery_spec] -/
#guard_msgs in
#print axioms bignum_demont_spec

/-- info: rind.armv7.witness.p384arith.orderInverse witnesses rind.armv7.nist.P384.bignum_modinv_spec; outside facts: [] -/
#guard_msgs in
#check_witness bignum_modinv_spec using rind.armv7.witness.p384arith.orderInverse

/-- info: 'rind.armv7.nist.P384.bignum_modinv_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p384_scalar_from_montgomery_spec,
 fiat_p384_scalar_set_one_spec,
 fiat_p384_scalar_to_montgomery_spec,
 fiat_p384_selectznz_spec] -/
#guard_msgs in
#print axioms bignum_modinv_spec

/-- info: rind.armv7.witness.p384arith.double witnesses rind.armv7.nist.P384.p384_montjdouble_spec; outside facts: [] -/
#guard_msgs in
#check_witness p384_montjdouble_spec using rind.armv7.witness.p384arith.double

/-- info: 'rind.armv7.nist.P384.p384_montjdouble_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p384_add_spec,
 fiat_p384_selectznz_spec,
 fiat_p384_sub_spec] -/
#guard_msgs in
#print axioms p384_montjdouble_spec

/-- info: rind.armv7.witness.p384arith.jacAdd witnesses rind.armv7.nist.P384.p384_montjadd_spec; outside facts: [] -/
#guard_msgs in
#check_witness p384_montjadd_spec using rind.armv7.witness.p384arith.jacAdd

/-- info: 'rind.armv7.nist.P384.p384_montjadd_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p384_nonzero_spec,
 fiat_p384_selectznz_spec,
 fiat_p384_sub_spec] -/
#guard_msgs in
#print axioms p384_montjadd_spec

/-- info: rind.armv7.witness.p384arith.mixAdd witnesses rind.armv7.nist.P384.p384_montjmixadd_spec; outside facts: [] -/
#guard_msgs in
#check_witness p384_montjmixadd_spec using rind.armv7.witness.p384arith.mixAdd

/-- info: 'rind.armv7.nist.P384.p384_montjmixadd_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p384_nonzero_spec,
 fiat_p384_selectznz_spec,
 fiat_p384_set_one_spec,
 fiat_p384_sub_spec] -/
#guard_msgs in
#print axioms p384_montjmixadd_spec

/-- info: rind.armv7.witness.p384arith.affineRow witnesses rind.armv7.nist.P384.bignum_aff_point_select_p384_rows16; outside facts: [] -/
#guard_msgs in
#check_witness bignum_aff_point_select_p384_rows16 using rind.armv7.witness.p384arith.affineRow

/-- info: 'rind.armv7.nist.P384.bignum_aff_point_select_p384_rows16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bignum_aff_point_select_p384_rows16

/-- info: rind.armv7.witness.p384arith.jacRow witnesses rind.armv7.nist.P384.bignum_jac_point_select_p384_spec; outside facts: [] -/
#guard_msgs in
#check_witness bignum_jac_point_select_p384_spec using rind.armv7.witness.p384arith.jacRow

/-- info: 'rind.armv7.nist.P384.bignum_jac_point_select_p384_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bignum_jac_point_select_p384_spec

/-- info: rind.armv7.witness.sha384 witnesses rind.armv7.sha384_hashSpec; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   rind.armv7.low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ o, rind.armv7.low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness rind.armv7.sha384_hashSpec using rind.armv7.witness.sha384

/-- info: 'rind.armv7.sha384_hashSpec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 rind.armv7.sha512_block_data_order_neon_spec_generated,
 rind.armv7.sha512_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms rind.armv7.sha384_hashSpec

/-- info: rind.armv7.witness.p384arith.table witnesses rind.armv7.P384.tabulated; outside facts: [] -/
#guard_msgs in
#check_witness rind.armv7.P384.tabulated using rind.armv7.witness.p384arith.table

/-- info: 'rind.armv7.P384.tabulated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.armv7.P384.tabulated

/-- info: rind.armv7.witness.p384arith.precomp witnesses rind.armv7.P384.precomp_spec; outside facts: [] -/
#guard_msgs in
#check_witness rind.armv7.P384.precomp_spec using rind.armv7.witness.p384arith.precomp

/-- info: 'rind.armv7.P384.precomp_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p384_add_spec,
 fiat_p384_nonzero_spec,
 fiat_p384_selectznz_spec,
 fiat_p384_sub_spec] -/
#guard_msgs in
#print axioms rind.armv7.P384.precomp_spec

/-- info: rind.armv7.witness.p384arith.multiply witnesses rind.armv7.P384.multiply_spec; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness rind.armv7.P384.multiply_spec using rind.armv7.witness.p384arith.multiply

/-- info: 'rind.armv7.P384.multiply_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p384_add_spec,
 fiat_p384_nonzero_spec,
 fiat_p384_opp_spec,
 fiat_p384_selectznz_spec,
 fiat_p384_sub_spec] -/
#guard_msgs in
#print axioms rind.armv7.P384.multiply_spec

/-- info: rind.armv7.witness.p384arith.base witnesses rind.armv7.P384.base_multiply_spec; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness rind.armv7.P384.base_multiply_spec using rind.armv7.witness.p384arith.base

/-- info: 'rind.armv7.P384.base_multiply_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p384_add_spec,
 fiat_p384_nonzero_spec,
 fiat_p384_opp_spec,
 fiat_p384_selectznz_spec,
 fiat_p384_set_one_spec,
 fiat_p384_sub_spec] -/
#guard_msgs in
#print axioms rind.armv7.P384.base_multiply_spec

/-- info: rind.armv7.witness.p384arith.twin witnesses rind.armv7.P384.twin_multiply_spec; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e,
     rind.armv7.low.entry.Entry.new_public =
       Aeneas.Std.Result.ok
         e]; additional axioms: [rind.armv7.nist.P384.fiat_p384_from_montgomery_spec,
 rind.armv7.nist.P384.fiat_p384_to_montgomery_spec] -/
#guard_msgs in
#check_witness rind.armv7.P384.twin_multiply_spec using rind.armv7.witness.p384arith.twin with [rind.armv7.nist.P384.fiat_p384_from_montgomery_spec, rind.armv7.nist.P384.fiat_p384_to_montgomery_spec]

/-- info: 'rind.armv7.P384.twin_multiply_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p384_add_spec,
 fiat_p384_nonzero_spec,
 fiat_p384_opp_spec,
 fiat_p384_selectznz_spec,
 fiat_p384_set_one_spec,
 fiat_p384_sub_spec] -/
#guard_msgs in
#print axioms rind.armv7.P384.twin_multiply_spec

/-- info: rind.armv7.witness.p384arith.demont witnesses rind.armv7.P384.scalar_demont_spec; outside facts: [] -/
#guard_msgs in
#check_witness rind.armv7.P384.scalar_demont_spec using rind.armv7.witness.p384arith.demont

/-- info: 'rind.armv7.P384.scalar_demont_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p384_scalar_from_montgomery_spec] -/
#guard_msgs in
#print axioms rind.armv7.P384.scalar_demont_spec

/-- info: rind.witness.noArguments witnesses rind.armv7.p384_oid_spec; outside facts: [] -/
#guard_msgs in
#check_witness rind.armv7.p384_oid_spec using rind.witness.noArguments

/-- info: 'rind.armv7.p384_oid_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.armv7.p384_oid_spec

/-- info: rind.armv7.witness.p384Agree witnesses rind.armv7.p384_agree; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness rind.armv7.p384_agree using rind.armv7.witness.p384Agree

/-- info: 'rind.armv7.p384_agree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p384_add_spec,
 fiat_p384_from_montgomery_spec,
 fiat_p384_nonzero_spec,
 fiat_p384_opp_spec,
 fiat_p384_selectznz_spec,
 fiat_p384_sub_spec,
 fiat_p384_to_montgomery_spec] -/
#guard_msgs in
#print axioms rind.armv7.p384_agree

/-- info: rind.armv7.witness.p384Agree witnesses rind.armv7.p384_agree_panic_free; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness rind.armv7.p384_agree_panic_free using rind.armv7.witness.p384Agree

/-- info: 'rind.armv7.p384_agree_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p384_add_spec,
 fiat_p384_from_montgomery_spec,
 fiat_p384_nonzero_spec,
 fiat_p384_opp_spec,
 fiat_p384_selectznz_spec,
 fiat_p384_sub_spec,
 fiat_p384_to_montgomery_spec] -/
#guard_msgs (whitespace := lax) in
#print axioms rind.armv7.p384_agree_panic_free

/-- info: rind.armv7.witness.p384Secret witnesses rind.armv7.p384_shared_secret; outside facts: [] -/
#guard_msgs in
#check_witness rind.armv7.p384_shared_secret using rind.armv7.witness.p384Secret

/-- info: 'rind.armv7.p384_shared_secret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.armv7.p384_shared_secret

/-- info: rind.armv7.witness.p384Generate witnesses rind.armv7.p384_generate; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 48#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness rind.armv7.p384_generate using rind.armv7.witness.p384Generate

/-- info: 'rind.armv7.p384_generate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p384_add_spec,
 fiat_p384_from_montgomery_spec,
 fiat_p384_nonzero_spec,
 fiat_p384_opp_spec,
 fiat_p384_selectznz_spec,
 fiat_p384_set_one_spec,
 fiat_p384_sub_spec,
 fiat_p384_to_montgomery_spec] -/
#guard_msgs in
#print axioms rind.armv7.p384_generate

/-- info: rind.armv7.witness.load witnesses rind.armv7.p384_from_scalar; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness rind.armv7.p384_from_scalar using rind.armv7.witness.load

/-- info: 'rind.armv7.p384_from_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p384_add_spec,
 fiat_p384_from_montgomery_spec,
 fiat_p384_nonzero_spec,
 fiat_p384_opp_spec,
 fiat_p384_selectznz_spec,
 fiat_p384_set_one_spec,
 fiat_p384_sub_spec,
 fiat_p384_to_montgomery_spec] -/
#guard_msgs in
#print axioms rind.armv7.p384_from_scalar

/-- info: rind.armv7.witness.load witnesses rind.armv7.p384_from_scalar_panic_free; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness rind.armv7.p384_from_scalar_panic_free using rind.armv7.witness.load

/-- info: 'rind.armv7.p384_from_scalar_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p384_add_spec,
 fiat_p384_from_montgomery_spec,
 fiat_p384_nonzero_spec,
 fiat_p384_opp_spec,
 fiat_p384_selectznz_spec,
 fiat_p384_set_one_spec,
 fiat_p384_sub_spec,
 fiat_p384_to_montgomery_spec] -/
#guard_msgs (whitespace := lax) in
#print axioms rind.armv7.p384_from_scalar_panic_free

/-- info: rind.armv7.witness.load witnesses rind.armv7.p384_from_pkcs8; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness rind.armv7.p384_from_pkcs8 using rind.armv7.witness.load

/-- info: 'rind.armv7.p384_from_pkcs8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p384_add_spec,
 fiat_p384_from_montgomery_spec,
 fiat_p384_nonzero_spec,
 fiat_p384_opp_spec,
 fiat_p384_selectznz_spec,
 fiat_p384_set_one_spec,
 fiat_p384_sub_spec,
 fiat_p384_to_montgomery_spec] -/
#guard_msgs in
#print axioms rind.armv7.p384_from_pkcs8

/-- info: rind.armv7.witness.load witnesses rind.armv7.p384_from_pkcs8_panic_free; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness rind.armv7.p384_from_pkcs8_panic_free using rind.armv7.witness.load

/-- info: 'rind.armv7.p384_from_pkcs8_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p384_add_spec,
 fiat_p384_from_montgomery_spec,
 fiat_p384_nonzero_spec,
 fiat_p384_opp_spec,
 fiat_p384_selectznz_spec,
 fiat_p384_set_one_spec,
 fiat_p384_sub_spec,
 fiat_p384_to_montgomery_spec] -/
#guard_msgs (whitespace := lax) in
#print axioms rind.armv7.p384_from_pkcs8_panic_free

/-- info: rind.armv7.witness.load witnesses rind.armv7.p384_from_sec1; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness rind.armv7.p384_from_sec1 using rind.armv7.witness.load

/-- info: 'rind.armv7.p384_from_sec1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p384_add_spec,
 fiat_p384_from_montgomery_spec,
 fiat_p384_nonzero_spec,
 fiat_p384_opp_spec,
 fiat_p384_selectznz_spec,
 fiat_p384_set_one_spec,
 fiat_p384_sub_spec,
 fiat_p384_to_montgomery_spec] -/
#guard_msgs in
#print axioms rind.armv7.p384_from_sec1

/-- info: rind.armv7.witness.load witnesses rind.armv7.p384_from_sec1_panic_free; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness rind.armv7.p384_from_sec1_panic_free using rind.armv7.witness.load

/-- info: 'rind.armv7.p384_from_sec1_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p384_add_spec,
 fiat_p384_from_montgomery_spec,
 fiat_p384_nonzero_spec,
 fiat_p384_opp_spec,
 fiat_p384_selectznz_spec,
 fiat_p384_set_one_spec,
 fiat_p384_sub_spec,
 fiat_p384_to_montgomery_spec] -/
#guard_msgs (whitespace := lax) in
#print axioms rind.armv7.p384_from_sec1_panic_free

/-- info: rind.armv7.witness.p384Public witnesses rind.armv7.p384_public_key; outside facts: [] -/
#guard_msgs in
#check_witness rind.armv7.p384_public_key using rind.armv7.witness.p384Public

/-- info: 'rind.armv7.p384_public_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.armv7.p384_public_key

/-- info: rind.armv7.witness.p384EcdsaGenerate witnesses rind.armv7.p384_ecdsa_generate; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 rind.armv7.low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 48#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness rind.armv7.p384_ecdsa_generate using rind.armv7.witness.p384EcdsaGenerate

/-- info: 'rind.armv7.p384_ecdsa_generate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p384_add_spec,
 fiat_p384_from_montgomery_spec,
 fiat_p384_nonzero_spec,
 fiat_p384_opp_spec,
 fiat_p384_selectznz_spec,
 fiat_p384_set_one_spec,
 fiat_p384_sub_spec,
 fiat_p384_to_montgomery_spec] -/
#guard_msgs in
#print axioms rind.armv7.p384_ecdsa_generate

/-- info: rind.armv7.witness.ecdsaFromScalar witnesses rind.armv7.p384_ecdsa_from_scalar_and_public_key; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 rind.armv7.low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness rind.armv7.p384_ecdsa_from_scalar_and_public_key using rind.armv7.witness.ecdsaFromScalar

/-- info: 'rind.armv7.p384_ecdsa_from_scalar_and_public_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p384_add_spec,
 fiat_p384_from_montgomery_spec,
 fiat_p384_nonzero_spec,
 fiat_p384_opp_spec,
 fiat_p384_selectznz_spec,
 fiat_p384_set_one_spec,
 fiat_p384_sub_spec,
 fiat_p384_to_montgomery_spec] -/
#guard_msgs in
#print axioms rind.armv7.p384_ecdsa_from_scalar_and_public_key

/-- info: rind.armv7.witness.ecdsaFromScalar witnesses rind.armv7.p384_ecdsa_from_scalar_and_public_key_panic_free; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 rind.armv7.low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs (whitespace := lax) in
#check_witness rind.armv7.p384_ecdsa_from_scalar_and_public_key_panic_free using rind.armv7.witness.ecdsaFromScalar

/-- info: 'rind.armv7.p384_ecdsa_from_scalar_and_public_key_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p384_add_spec,
 fiat_p384_from_montgomery_spec,
 fiat_p384_nonzero_spec,
 fiat_p384_opp_spec,
 fiat_p384_selectznz_spec,
 fiat_p384_set_one_spec,
 fiat_p384_sub_spec,
 fiat_p384_to_montgomery_spec] -/
#guard_msgs (whitespace := lax) in
#print axioms rind.armv7.p384_ecdsa_from_scalar_and_public_key_panic_free

/-- info: rind.armv7.witness.ecdsaLoad witnesses rind.armv7.p384_ecdsa_from_pkcs8; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 rind.armv7.low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness rind.armv7.p384_ecdsa_from_pkcs8 using rind.armv7.witness.ecdsaLoad

/-- info: 'rind.armv7.p384_ecdsa_from_pkcs8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p384_add_spec,
 fiat_p384_from_montgomery_spec,
 fiat_p384_nonzero_spec,
 fiat_p384_opp_spec,
 fiat_p384_selectznz_spec,
 fiat_p384_set_one_spec,
 fiat_p384_sub_spec,
 fiat_p384_to_montgomery_spec] -/
#guard_msgs in
#print axioms rind.armv7.p384_ecdsa_from_pkcs8

/-- info: rind.armv7.witness.ecdsaLoad witnesses rind.armv7.p384_ecdsa_from_pkcs8_panic_free; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 rind.armv7.low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs (whitespace := lax) in
#check_witness rind.armv7.p384_ecdsa_from_pkcs8_panic_free using rind.armv7.witness.ecdsaLoad

/-- info: 'rind.armv7.p384_ecdsa_from_pkcs8_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p384_add_spec,
 fiat_p384_from_montgomery_spec,
 fiat_p384_nonzero_spec,
 fiat_p384_opp_spec,
 fiat_p384_selectznz_spec,
 fiat_p384_set_one_spec,
 fiat_p384_sub_spec,
 fiat_p384_to_montgomery_spec] -/
#guard_msgs (whitespace := lax) in
#print axioms rind.armv7.p384_ecdsa_from_pkcs8_panic_free

/-- info: rind.armv7.witness.ecdsaLoad witnesses rind.armv7.p384_ecdsa_from_sec1; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 rind.armv7.low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness rind.armv7.p384_ecdsa_from_sec1 using rind.armv7.witness.ecdsaLoad

/-- info: 'rind.armv7.p384_ecdsa_from_sec1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p384_add_spec,
 fiat_p384_from_montgomery_spec,
 fiat_p384_nonzero_spec,
 fiat_p384_opp_spec,
 fiat_p384_selectznz_spec,
 fiat_p384_set_one_spec,
 fiat_p384_sub_spec,
 fiat_p384_to_montgomery_spec] -/
#guard_msgs in
#print axioms rind.armv7.p384_ecdsa_from_sec1

/-- info: rind.armv7.witness.ecdsaLoad witnesses rind.armv7.p384_ecdsa_from_sec1_panic_free; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 rind.armv7.low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs (whitespace := lax) in
#check_witness rind.armv7.p384_ecdsa_from_sec1_panic_free using rind.armv7.witness.ecdsaLoad

/-- info: 'rind.armv7.p384_ecdsa_from_sec1_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p384_add_spec,
 fiat_p384_from_montgomery_spec,
 fiat_p384_nonzero_spec,
 fiat_p384_opp_spec,
 fiat_p384_selectznz_spec,
 fiat_p384_set_one_spec,
 fiat_p384_sub_spec,
 fiat_p384_to_montgomery_spec] -/
#guard_msgs (whitespace := lax) in
#print axioms rind.armv7.p384_ecdsa_from_sec1_panic_free

/-- info: rind.armv7.witness.p384Sign witnesses rind.armv7.p384_ecdsa_sign; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   rind.armv7.low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ o, rind.armv7.low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 16#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness rind.armv7.p384_ecdsa_sign using rind.armv7.witness.p384Sign

/-- info: 'rind.armv7.p384_ecdsa_sign' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 rind.armv7.sha512_block_data_order_neon_spec_generated,
 rind.armv7.sha512_block_data_order_nohw_spec_generated,
 fiat_p384_add_spec,
 fiat_p384_from_montgomery_spec,
 fiat_p384_nonzero_spec,
 fiat_p384_opp_spec,
 fiat_p384_scalar_add_spec,
 fiat_p384_scalar_from_montgomery_spec,
 fiat_p384_scalar_set_one_spec,
 fiat_p384_scalar_to_montgomery_spec,
 fiat_p384_selectznz_spec,
 fiat_p384_set_one_spec,
 fiat_p384_sub_spec,
 fiat_p384_to_montgomery_spec] -/
#guard_msgs in
#print axioms rind.armv7.p384_ecdsa_sign

/-- info: rind.armv7.witness.p384EcdsaPublic witnesses rind.armv7.p384_ecdsa_key_pair_public_key; outside facts: [] -/
#guard_msgs in
#check_witness rind.armv7.p384_ecdsa_key_pair_public_key using rind.armv7.witness.p384EcdsaPublic

/-- info: 'rind.armv7.p384_ecdsa_key_pair_public_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.armv7.p384_ecdsa_key_pair_public_key

/-- info: rind.armv7.witness.p384Verify witnesses rind.armv7.p384_ecdsa_key_pair_verify; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   rind.armv7.low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ o, rind.armv7.low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness rind.armv7.p384_ecdsa_key_pair_verify using rind.armv7.witness.p384Verify

/-- info: 'rind.armv7.p384_ecdsa_key_pair_verify' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 rind.armv7.sha512_block_data_order_neon_spec_generated,
 rind.armv7.sha512_block_data_order_nohw_spec_generated,
 fiat_p384_add_spec,
 fiat_p384_from_montgomery_spec,
 fiat_p384_nonzero_spec,
 fiat_p384_opp_spec,
 fiat_p384_scalar_from_montgomery_spec,
 fiat_p384_scalar_set_one_spec,
 fiat_p384_scalar_to_montgomery_spec,
 fiat_p384_selectznz_spec,
 fiat_p384_set_one_spec,
 fiat_p384_sub_spec,
 fiat_p384_to_montgomery_spec] -/
#guard_msgs in
#print axioms rind.armv7.p384_ecdsa_key_pair_verify

/-- info: rind.armv7.witness.p384New witnesses rind.armv7.p384_ecdsa_from_uncompressed; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   rind.armv7.low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ o, rind.armv7.low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness rind.armv7.p384_ecdsa_from_uncompressed using rind.armv7.witness.p384New

/-- info: 'rind.armv7.p384_ecdsa_from_uncompressed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 rind.armv7.sha512_block_data_order_neon_spec_generated,
 rind.armv7.sha512_block_data_order_nohw_spec_generated,
 fiat_p384_add_spec,
 fiat_p384_from_montgomery_spec,
 fiat_p384_nonzero_spec,
 fiat_p384_opp_spec,
 fiat_p384_scalar_from_montgomery_spec,
 fiat_p384_scalar_set_one_spec,
 fiat_p384_scalar_to_montgomery_spec,
 fiat_p384_selectznz_spec,
 fiat_p384_set_one_spec,
 fiat_p384_sub_spec,
 fiat_p384_to_montgomery_spec] -/
#guard_msgs in
#print axioms rind.armv7.p384_ecdsa_from_uncompressed

/-- info: rind.armv7.witness.p384New witnesses rind.armv7.p384_ecdsa_from_uncompressed_asn1; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   rind.armv7.low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ o, rind.armv7.low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness rind.armv7.p384_ecdsa_from_uncompressed_asn1 using rind.armv7.witness.p384New

/-- info: 'rind.armv7.p384_ecdsa_from_uncompressed_asn1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 rind.armv7.sha512_block_data_order_neon_spec_generated,
 rind.armv7.sha512_block_data_order_nohw_spec_generated,
 fiat_p384_add_spec,
 fiat_p384_from_montgomery_spec,
 fiat_p384_nonzero_spec,
 fiat_p384_opp_spec,
 fiat_p384_scalar_from_montgomery_spec,
 fiat_p384_scalar_set_one_spec,
 fiat_p384_scalar_to_montgomery_spec,
 fiat_p384_selectznz_spec,
 fiat_p384_set_one_spec,
 fiat_p384_sub_spec,
 fiat_p384_to_montgomery_spec] -/
#guard_msgs in
#print axioms rind.armv7.p384_ecdsa_from_uncompressed_asn1

/-- info: rind.armv7.witness.p384New witnesses rind.armv7.p384_ecdsa_public_key_new; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   rind.armv7.low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ o, rind.armv7.low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness rind.armv7.p384_ecdsa_public_key_new using rind.armv7.witness.p384New

/-- info: 'rind.armv7.p384_ecdsa_public_key_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 rind.armv7.sha512_block_data_order_neon_spec_generated,
 rind.armv7.sha512_block_data_order_nohw_spec_generated,
 fiat_p384_add_spec,
 fiat_p384_from_montgomery_spec,
 fiat_p384_nonzero_spec,
 fiat_p384_opp_spec,
 fiat_p384_scalar_from_montgomery_spec,
 fiat_p384_scalar_set_one_spec,
 fiat_p384_scalar_to_montgomery_spec,
 fiat_p384_selectznz_spec,
 fiat_p384_set_one_spec,
 fiat_p384_sub_spec,
 fiat_p384_to_montgomery_spec] -/
#guard_msgs in
#print axioms rind.armv7.p384_ecdsa_public_key_new

/-- info: rind.armv7.witness.p384New witnesses rind.armv7.p384_ecdsa_verify_panic_free; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   rind.armv7.low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ o, rind.armv7.low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o] -/
#guard_msgs (whitespace := lax) in
#check_witness rind.armv7.p384_ecdsa_verify_panic_free using rind.armv7.witness.p384New

/-- info: 'rind.armv7.p384_ecdsa_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 rind.armv7.sha512_block_data_order_neon_spec_generated,
 rind.armv7.sha512_block_data_order_nohw_spec_generated,
 fiat_p384_add_spec,
 fiat_p384_from_montgomery_spec,
 fiat_p384_nonzero_spec,
 fiat_p384_opp_spec,
 fiat_p384_scalar_from_montgomery_spec,
 fiat_p384_scalar_set_one_spec,
 fiat_p384_scalar_to_montgomery_spec,
 fiat_p384_selectznz_spec,
 fiat_p384_set_one_spec,
 fiat_p384_sub_spec,
 fiat_p384_to_montgomery_spec] -/
#guard_msgs (whitespace := lax) in
#print axioms rind.armv7.p384_ecdsa_verify_panic_free

/-- info: rind.armv7.witness.p384New witnesses rind.armv7.p521_ecdsa_spki_panic_free; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   rind.armv7.low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ o, rind.armv7.low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o] -/
#guard_msgs (whitespace := lax) in
#check_witness rind.armv7.p521_ecdsa_spki_panic_free using rind.armv7.witness.p384New

/-- info: 'rind.armv7.p521_ecdsa_spki_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 rind.armv7.sha512_block_data_order_neon_spec_generated,
 rind.armv7.sha512_block_data_order_nohw_spec_generated,
 rind.armv7.nist.P521.fiat_p521_add_spec,
 rind.armv7.nist.P521.fiat_p521_carry_mul_spec,
 rind.armv7.nist.P521.fiat_p521_carry_spec,
 rind.armv7.nist.P521.fiat_p521_carry_square_spec,
 rind.armv7.nist.P521.fiat_p521_opp_spec,
 rind.armv7.nist.P521.fiat_p521_relax_spec,
 rind.armv7.nist.P521.fiat_p521_sub_spec] -/
#guard_msgs (whitespace := lax) in
#print axioms rind.armv7.p521_ecdsa_spki_panic_free

/-- info: rind.armv7.witness.p384New witnesses rind.armv7.p384_ecdsa_spki_panic_free; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   rind.armv7.low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ o, rind.armv7.low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o] -/
#guard_msgs (whitespace := lax) in
#check_witness rind.armv7.p384_ecdsa_spki_panic_free using rind.armv7.witness.p384New

/-- info: 'rind.armv7.p384_ecdsa_spki_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 rind.armv7.sha512_block_data_order_neon_spec_generated,
 rind.armv7.sha512_block_data_order_nohw_spec_generated,
 fiat_p384_add_spec,
 fiat_p384_from_montgomery_spec,
 fiat_p384_nonzero_spec,
 fiat_p384_opp_spec,
 fiat_p384_scalar_from_montgomery_spec,
 fiat_p384_scalar_set_one_spec,
 fiat_p384_scalar_to_montgomery_spec,
 fiat_p384_selectznz_spec,
 fiat_p384_set_one_spec,
 fiat_p384_sub_spec,
 fiat_p384_to_montgomery_spec] -/
#guard_msgs (whitespace := lax) in
#print axioms rind.armv7.p384_ecdsa_spki_panic_free

/-- info: rind.armv7.witness.p384New witnesses rind.armv7.p384_ecdsa_public_key_new_asn1; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   rind.armv7.low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ o, rind.armv7.low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness rind.armv7.p384_ecdsa_public_key_new_asn1 using rind.armv7.witness.p384New

/-- info: 'rind.armv7.p384_ecdsa_public_key_new_asn1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 rind.armv7.sha512_block_data_order_neon_spec_generated,
 rind.armv7.sha512_block_data_order_nohw_spec_generated,
 fiat_p384_add_spec,
 fiat_p384_from_montgomery_spec,
 fiat_p384_nonzero_spec,
 fiat_p384_opp_spec,
 fiat_p384_scalar_from_montgomery_spec,
 fiat_p384_scalar_set_one_spec,
 fiat_p384_scalar_to_montgomery_spec,
 fiat_p384_selectznz_spec,
 fiat_p384_set_one_spec,
 fiat_p384_sub_spec,
 fiat_p384_to_montgomery_spec] -/
#guard_msgs in
#print axioms rind.armv7.p384_ecdsa_public_key_new_asn1

/-- info: rind.armv7.witness.p384New witnesses rind.armv7.p384_ecdsa_verify_asn1_panic_free; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   rind.armv7.low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ o, rind.armv7.low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o] -/
#guard_msgs (whitespace := lax) in
#check_witness rind.armv7.p384_ecdsa_verify_asn1_panic_free using rind.armv7.witness.p384New

/-- info: 'rind.armv7.p384_ecdsa_verify_asn1_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 rind.armv7.sha512_block_data_order_neon_spec_generated,
 rind.armv7.sha512_block_data_order_nohw_spec_generated,
 fiat_p384_add_spec,
 fiat_p384_from_montgomery_spec,
 fiat_p384_nonzero_spec,
 fiat_p384_opp_spec,
 fiat_p384_scalar_from_montgomery_spec,
 fiat_p384_scalar_set_one_spec,
 fiat_p384_scalar_to_montgomery_spec,
 fiat_p384_selectznz_spec,
 fiat_p384_set_one_spec,
 fiat_p384_sub_spec,
 fiat_p384_to_montgomery_spec] -/
#guard_msgs (whitespace := lax) in
#print axioms rind.armv7.p384_ecdsa_verify_asn1_panic_free

/-- info: rind.armv7.witness.p384Sha256Safe witnesses rind.armv7.p384_ecdsa_sha256_verify_panic_free; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   rind.armv7.low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, rind.armv7.low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, rind.armv7.low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness rind.armv7.p384_ecdsa_sha256_verify_panic_free using rind.armv7.witness.p384Sha256Safe

/-- info: 'rind.armv7.p384_ecdsa_sha256_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 rind.armv7.sha256_block_data_order_hw_spec_generated,
 rind.armv7.sha256_block_data_order_neon_spec_generated,
 rind.armv7.sha256_block_data_order_nohw_spec_generated,
 fiat_p384_add_spec,
 fiat_p384_from_montgomery_spec,
 fiat_p384_nonzero_spec,
 fiat_p384_opp_spec,
 fiat_p384_scalar_from_montgomery_spec,
 fiat_p384_scalar_set_one_spec,
 fiat_p384_scalar_to_montgomery_spec,
 fiat_p384_selectznz_spec,
 fiat_p384_set_one_spec,
 fiat_p384_sub_spec,
 fiat_p384_to_montgomery_spec] -/
#guard_msgs in
#print axioms rind.armv7.p384_ecdsa_sha256_verify_panic_free

/-- info: rind.armv7.witness.p384Sha256Safe witnesses rind.armv7.p384_ecdsa_sha256_spki_panic_free; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   rind.armv7.low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, rind.armv7.low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, rind.armv7.low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok t] -/
#guard_msgs (whitespace := lax) in
#check_witness rind.armv7.p384_ecdsa_sha256_spki_panic_free using rind.armv7.witness.p384Sha256Safe

/-- info: 'rind.armv7.p384_ecdsa_sha256_spki_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 rind.armv7.sha256_block_data_order_hw_spec_generated,
 rind.armv7.sha256_block_data_order_neon_spec_generated,
 rind.armv7.sha256_block_data_order_nohw_spec_generated,
 fiat_p384_add_spec,
 fiat_p384_from_montgomery_spec,
 fiat_p384_nonzero_spec,
 fiat_p384_opp_spec,
 fiat_p384_scalar_from_montgomery_spec,
 fiat_p384_scalar_set_one_spec,
 fiat_p384_scalar_to_montgomery_spec,
 fiat_p384_selectznz_spec,
 fiat_p384_set_one_spec,
 fiat_p384_sub_spec,
 fiat_p384_to_montgomery_spec] -/
#guard_msgs (whitespace := lax) in
#print axioms rind.armv7.p384_ecdsa_sha256_spki_panic_free

/-- info: rind.armv7.witness.p384New witnesses rind.armv7.p384_ecdsa_sha512_verify_panic_free; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   rind.armv7.low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ o, rind.armv7.low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness rind.armv7.p384_ecdsa_sha512_verify_panic_free using rind.armv7.witness.p384New

/-- info: 'rind.armv7.p384_ecdsa_sha512_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 rind.armv7.sha512_block_data_order_neon_spec_generated,
 rind.armv7.sha512_block_data_order_nohw_spec_generated,
 fiat_p384_add_spec,
 fiat_p384_from_montgomery_spec,
 fiat_p384_nonzero_spec,
 fiat_p384_opp_spec,
 fiat_p384_scalar_from_montgomery_spec,
 fiat_p384_scalar_set_one_spec,
 fiat_p384_scalar_to_montgomery_spec,
 fiat_p384_selectznz_spec,
 fiat_p384_set_one_spec,
 fiat_p384_sub_spec,
 fiat_p384_to_montgomery_spec] -/
#guard_msgs in
#print axioms rind.armv7.p384_ecdsa_sha512_verify_panic_free

/-- info: rind.armv7.witness.p384New witnesses rind.armv7.p384_ecdsa_sha512_spki_panic_free; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   rind.armv7.low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ o, rind.armv7.low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness rind.armv7.p384_ecdsa_sha512_spki_panic_free using rind.armv7.witness.p384New

/-- info: 'rind.armv7.p384_ecdsa_sha512_spki_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 rind.armv7.sha512_block_data_order_neon_spec_generated,
 rind.armv7.sha512_block_data_order_nohw_spec_generated,
 fiat_p384_add_spec,
 fiat_p384_from_montgomery_spec,
 fiat_p384_nonzero_spec,
 fiat_p384_opp_spec,
 fiat_p384_scalar_from_montgomery_spec,
 fiat_p384_scalar_set_one_spec,
 fiat_p384_scalar_to_montgomery_spec,
 fiat_p384_selectznz_spec,
 fiat_p384_set_one_spec,
 fiat_p384_sub_spec,
 fiat_p384_to_montgomery_spec] -/
#guard_msgs in
#print axioms rind.armv7.p384_ecdsa_sha512_spki_panic_free
