module
public import Rind.Armv7.P256AgreementKeyLoad
public import Rind.Armv7.EcdsaPanicFree
public import Rind.Armv7.Nist.OrderOps
public import Rind.Armv7.Nist.P384.Axioms
public import Rind.Armv7.DerDecode
public import Rind.Armv7.P256Table
public import Rind.Der.EcdsaSig
import Rind.HypothesisWitness
import all Rind.FunsExternal
import all Rind.Armv7.FunsExternal
import Rind.Armv7.Nist.Witnesses
@[expose] public section
set_option rind.requireWitness true
open rind.armv7.nist

/-! The carry, borrow and dispatch proofs use only Lean's standard axioms.
The field operations additionally use the specified fiat-crypto contracts. -/

/-- info: rind.witness.noArguments witnesses rind.armv7.nist.order_n256; outside facts: [] -/
#guard_msgs in
#check_witness order_n256 using rind.witness.noArguments

/-- info: 'rind.armv7.nist.order_n256' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms order_n256

/-- info: rind.armv7.witness.modinv witnesses rind.armv7.nist.modinv_n256; outside facts: [] -/
#guard_msgs in
#check_witness modinv_n256 using rind.armv7.witness.modinv

/-- info: 'rind.armv7.nist.modinv_n256' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms modinv_n256

/-- info: rind.armv7.witness.mulAdd witnesses rind.armv7.nist.mul_add_spec; outside facts: [] -/
#guard_msgs in
#check_witness mul_add_spec using rind.armv7.witness.mulAdd

/-- info: 'rind.armv7.nist.mul_add_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mul_add_spec

/-- info: rind.armv7.witness.mulWide witnesses rind.armv7.nist.mul_wide_spec; outside facts: [] -/
#guard_msgs in
#check_witness mul_wide_spec using rind.armv7.witness.mulWide

/-- info: 'rind.armv7.nist.mul_wide_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mul_wide_spec

/-- info: rind.armv7.witness.add witnesses rind.armv7.nist.add_spec; outside facts: [] -/
#guard_msgs in
#check_witness add_spec using rind.armv7.witness.add

/-- info: 'rind.armv7.nist.add_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms add_spec

/-- info: rind.armv7.witness.mulWide witnesses rind.armv7.nist.sub_spec; outside facts: [] -/
#guard_msgs in
#check_witness sub_spec using rind.armv7.witness.mulWide

/-- info: 'rind.armv7.nist.sub_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sub_spec

/-- info: rind.armv7.witness.reduce witnesses rind.armv7.nist.reduce_spec; outside facts: [] -/
#guard_msgs in
#check_witness reduce_spec using rind.armv7.witness.reduce

/-- info: 'rind.armv7.nist.reduce_spec' depends on axioms: [propext, Classical.choice, Quot.sound, fiat_p256_selectznz_spec] -/
#guard_msgs in
#print axioms reduce_spec

/-- info: rind.armv7.witness.subtract witnesses rind.armv7.nist.subtract_if_above_spec; outside facts: [] -/
#guard_msgs in
#check_witness subtract_if_above_spec using rind.armv7.witness.subtract

/-- info: 'rind.armv7.nist.subtract_if_above_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p256_selectznz_spec] -/
#guard_msgs in
#print axioms subtract_if_above_spec

/-- info: rind.armv7.witness.nonzero witnesses rind.armv7.nist.nonzero_spec; outside facts: [] -/
#guard_msgs in
#check_witness nonzero_spec using rind.armv7.witness.nonzero

/-- info: 'rind.armv7.nist.nonzero_spec' depends on axioms: [propext, Classical.choice, Quot.sound, fiat_p256_nonzero_spec] -/
#guard_msgs in
#print axioms nonzero_spec

/-- info: rind.armv7.witness.sqrWide witnesses rind.armv7.nist.sqr_wide_spec; outside facts: [] -/
#guard_msgs in
#check_witness sqr_wide_spec using rind.armv7.witness.sqrWide

/-- info: 'rind.armv7.nist.sqr_wide_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sqr_wide_spec

/-- info: rind.armv7.witness.split witnesses rind.armv7.nist.split_spec; outside facts: [] -/
#guard_msgs in
#check_witness split_spec using rind.armv7.witness.split

/-- info: 'rind.armv7.nist.split_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms split_spec

/-- info: rind.armv7.witness.sqrWide witnesses rind.armv7.nist.join_spec; outside facts: [] -/
#guard_msgs in
#check_witness join_spec using rind.armv7.witness.sqrWide

/-- info: 'rind.armv7.nist.join_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms join_spec

/-- info: rind.armv7.witness.reduceN witnesses rind.armv7.nist.reduce_n_spec; outside facts: [] -/
#guard_msgs in
#check_witness reduce_n_spec using rind.armv7.witness.reduceN

/-- info: 'rind.armv7.nist.reduce_n_spec' depends on axioms: [propext, Classical.choice, Quot.sound, fiat_p256_selectznz_spec] -/
#guard_msgs in
#print axioms reduce_n_spec

/-- info: rind.armv7.witness.reduceP witnesses rind.armv7.nist.reduce_p_spec; outside facts: [] -/
#guard_msgs in
#check_witness reduce_p_spec using rind.armv7.witness.reduceP

/-- info: 'rind.armv7.nist.reduce_p_spec' depends on axioms: [propext, Classical.choice, Quot.sound, fiat_p256_selectznz_spec] -/
#guard_msgs in
#print axioms reduce_p_spec

/-- info: rind.armv7.witness.fsMul witnesses rind.armv7.nist.fs_mul_spec; outside facts: [] -/
#guard_msgs in
#check_witness fs_mul_spec using rind.armv7.witness.fsMul

/-- info: 'rind.armv7.nist.fs_mul_spec' depends on axioms: [propext, Classical.choice, Quot.sound, fiat_p256_selectznz_spec] -/
#guard_msgs in
#print axioms fs_mul_spec

/-- info: rind.armv7.witness.fsSqr witnesses rind.armv7.nist.fs_sqr_spec; outside facts: [] -/
#guard_msgs in
#check_witness fs_sqr_spec using rind.armv7.witness.fsSqr

/-- info: 'rind.armv7.nist.fs_sqr_spec' depends on axioms: [propext, Classical.choice, Quot.sound, fiat_p256_selectznz_spec] -/
#guard_msgs in
#print axioms fs_sqr_spec

/-- info: rind.armv7.witness.words witnesses rind.armv7.nist.bignum_mod_n256_spec; outside facts: [] -/
#guard_msgs in
#check_witness bignum_mod_n256_spec using rind.armv7.witness.words

/-- info: 'rind.armv7.nist.bignum_mod_n256_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p256_selectznz_spec] -/
#guard_msgs in
#print axioms bignum_mod_n256_spec

/-- info: rind.armv7.witness.words witnesses rind.armv7.nist.bignum_tomont_p256_spec; outside facts: [] -/
#guard_msgs in
#check_witness bignum_tomont_p256_spec using rind.armv7.witness.words

/-- info: 'rind.armv7.nist.bignum_tomont_p256_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p256_selectznz_spec,
 fiat_p256_to_montgomery_spec] -/
#guard_msgs in
#print axioms bignum_tomont_p256_spec

/-- info: rind.armv7.witness.unary witnesses rind.armv7.nist.bignum_demont_p256_spec; outside facts: [] -/
#guard_msgs in
#check_witness bignum_demont_p256_spec using rind.armv7.witness.unary

/-- info: 'rind.armv7.nist.bignum_demont_p256_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p256_from_montgomery_spec] -/
#guard_msgs in
#print axioms bignum_demont_p256_spec

/-- info: rind.armv7.witness.unary witnesses rind.armv7.nist.bignum_neg_p256_spec; outside facts: [] -/
#guard_msgs in
#check_witness bignum_neg_p256_spec using rind.armv7.witness.unary

/-- info: 'rind.armv7.nist.bignum_neg_p256_spec' depends on axioms: [propext, Classical.choice, Quot.sound, fiat_p256_opp_spec] -/
#guard_msgs in
#print axioms bignum_neg_p256_spec

/-- info: rind.armv7.witness.binary witnesses rind.armv7.nist.bignum_add_p256_spec; outside facts: [] -/
#guard_msgs in
#check_witness bignum_add_p256_spec using rind.armv7.witness.binary

/-- info: 'rind.armv7.nist.bignum_add_p256_spec' depends on axioms: [propext, Classical.choice, Quot.sound, fiat_p256_add_spec] -/
#guard_msgs in
#print axioms bignum_add_p256_spec

/-- info: rind.armv7.witness.binary witnesses rind.armv7.nist.bignum_montmul_p256_spec; outside facts: [] -/
#guard_msgs in
#check_witness bignum_montmul_p256_spec using rind.armv7.witness.binary

/-- info: 'rind.armv7.nist.bignum_montmul_p256_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p256_selectznz_spec] -/
#guard_msgs in
#print axioms bignum_montmul_p256_spec

/-- info: rind.armv7.witness.unary witnesses rind.armv7.nist.bignum_montsqr_p256_spec; outside facts: [] -/
#guard_msgs in
#check_witness bignum_montsqr_p256_spec using rind.armv7.witness.unary

/-- info: 'rind.armv7.nist.bignum_montsqr_p256_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p256_selectznz_spec] -/
#guard_msgs in
#print axioms bignum_montsqr_p256_spec

/-- info: rind.armv7.witness.words witnesses rind.armv7.nist.bignum_inv_p256_spec; outside facts: [] -/
#guard_msgs in
#check_witness bignum_inv_p256_spec using rind.armv7.witness.words

/-- info: 'rind.armv7.nist.bignum_inv_p256_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p256_from_montgomery_spec,
 fiat_p256_selectznz_spec,
 fiat_p256_to_montgomery_spec] -/
#guard_msgs in
#print axioms bignum_inv_p256_spec

/-- info: rind.armv7.witness.select witnesses rind.armv7.nist.select_point_spec; outside facts: [] -/
#guard_msgs in
#check_witness select_point_spec using rind.armv7.witness.select

/-- info: 'rind.armv7.nist.select_point_spec' depends on axioms: [propext, Classical.choice, Quot.sound, fiat_p256_selectznz_spec] -/
#guard_msgs in
#print axioms select_point_spec

/-- info: rind.armv7.witness.double witnesses rind.armv7.nist.p256_montjdouble_spec; outside facts: [] -/
#guard_msgs in
#check_witness p256_montjdouble_spec using rind.armv7.witness.double

/-- info: 'rind.armv7.nist.p256_montjdouble_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p256_add_spec,
 fiat_p256_selectznz_spec,
 fiat_p256_sub_spec] -/
#guard_msgs in
#print axioms p256_montjdouble_spec

/-- info: rind.armv7.witness.jacAdd witnesses rind.armv7.nist.p256_montjadd_spec; outside facts: [] -/
#guard_msgs in
#check_witness p256_montjadd_spec using rind.armv7.witness.jacAdd

/-- info: 'rind.armv7.nist.p256_montjadd_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p256_nonzero_spec,
 fiat_p256_selectznz_spec,
 fiat_p256_sub_spec] -/
#guard_msgs in
#print axioms p256_montjadd_spec

/-- info: rind.armv7.witness.mixAdd witnesses rind.armv7.nist.p256_montjmixadd_spec; outside facts: [] -/
#guard_msgs in
#check_witness p256_montjmixadd_spec using rind.armv7.witness.mixAdd

/-- info: 'rind.armv7.nist.p256_montjmixadd_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p256_nonzero_spec,
 fiat_p256_selectznz_spec,
 fiat_p256_set_one_spec,
 fiat_p256_sub_spec] -/
#guard_msgs in
#print axioms p256_montjmixadd_spec

/-- info: rind.armv7.witness.table witnesses rind.armv7.tabulated; outside facts: [] -/
#guard_msgs in
#check_witness rind.armv7.tabulated using rind.armv7.witness.table

/-- info: 'rind.armv7.tabulated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.armv7.tabulated

/-- info: rind.armv7.witness.naf witnesses rind.armv7.Naf.naf_spec; outside facts: [] -/
#guard_msgs in
#check_witness rind.armv7.Naf.naf_spec using rind.armv7.witness.naf

/-- info: 'rind.armv7.Naf.naf_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.armv7.Naf.naf_spec

/-- info: rind.witness.noArguments witnesses rind.armv7.p256_oid_spec; outside facts: [] -/
#guard_msgs in
#check_witness rind.armv7.p256_oid_spec using rind.witness.noArguments

/-- info: 'rind.armv7.p256_oid_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.armv7.p256_oid_spec

/-- info: rind.armv7.witness.sec1 witnesses rind.armv7.sec1_decode_spec; outside facts: [] -/
#guard_msgs in
#check_witness rind.armv7.sec1_decode_spec using rind.armv7.witness.sec1

/-- info: 'rind.armv7.sec1_decode_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.armv7.sec1_decode_spec

/-- info: rind.armv7.witness.sec1 witnesses rind.armv7.sec1_decode_pkcs8_spec; outside facts: [] -/
#guard_msgs in
#check_witness rind.armv7.sec1_decode_pkcs8_spec using rind.armv7.witness.sec1

/-- info: 'rind.armv7.sec1_decode_pkcs8_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.armv7.sec1_decode_pkcs8_spec

/-- info: rind.armv7.witness.der witnesses rind.der.der_to_fixed_correct; outside facts: [] -/
#guard_msgs in
#check_witness rind.der.der_to_fixed_correct using rind.armv7.witness.der

/-- info: 'rind.der.der_to_fixed_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.der.der_to_fixed_correct

/-- info: rind.armv7.witness.invert witnesses rind.armv7.nist.fs_invert_spec; outside facts: [] -/
#guard_msgs in
#check_witness fs_invert_spec using rind.armv7.witness.invert

/-- info: 'rind.armv7.nist.fs_invert_spec' depends on axioms: [propext, Classical.choice, Quot.sound, fiat_p256_selectznz_spec] -/
#guard_msgs in
#print axioms fs_invert_spec

/-- info: rind.armv7.witness.orderBinary witnesses rind.armv7.nist.bignum_montmul_spec; outside facts: [] -/
#guard_msgs in
#check_witness bignum_montmul_spec using rind.armv7.witness.orderBinary

/-- info: 'rind.armv7.nist.bignum_montmul_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p256_selectznz_spec] -/
#guard_msgs in
#print axioms bignum_montmul_spec

/-- info: rind.armv7.witness.orderBinary witnesses rind.armv7.nist.bignum_modadd_spec; outside facts: [] -/
#guard_msgs in
#check_witness bignum_modadd_spec using rind.armv7.witness.orderBinary

/-- info: 'rind.armv7.nist.bignum_modadd_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p256_scalar_add_spec] -/
#guard_msgs in
#print axioms bignum_modadd_spec

/-- info: rind.armv7.witness.orderUnary witnesses rind.armv7.nist.bignum_demont_spec; outside facts: [] -/
#guard_msgs in
#check_witness bignum_demont_spec using rind.armv7.witness.orderUnary

/-- info: 'rind.armv7.nist.bignum_demont_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p256_scalar_from_montgomery_spec] -/
#guard_msgs in
#print axioms bignum_demont_spec

/-- info: rind.armv7.witness.orderInverse witnesses rind.armv7.nist.bignum_modinv_spec; outside facts: [] -/
#guard_msgs in
#check_witness bignum_modinv_spec using rind.armv7.witness.orderInverse

/-- info: 'rind.armv7.nist.bignum_modinv_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p256_scalar_from_montgomery_spec,
 fiat_p256_scalar_to_montgomery_spec,
 fiat_p256_selectznz_spec] -/
#guard_msgs in
#print axioms bignum_modinv_spec

/-- info: rind.armv7.witness.multiply witnesses rind.armv7.nist.p256_montjscalarmul_spec; outside facts: [] -/
#guard_msgs in
#check_witness p256_montjscalarmul_spec using rind.armv7.witness.multiply

/-- info: 'rind.armv7.nist.p256_montjscalarmul_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p256_add_spec,
 fiat_p256_nonzero_spec,
 fiat_p256_opp_spec,
 fiat_p256_selectznz_spec,
 fiat_p256_sub_spec] -/
#guard_msgs in
#print axioms p256_montjscalarmul_spec

/-- info: rind.armv7.witness.p256Agree witnesses rind.armv7.p256_agree; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness rind.armv7.p256_agree using rind.armv7.witness.p256Agree

/-- info: 'rind.armv7.p256_agree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p256_add_spec,
 fiat_p256_from_montgomery_spec,
 fiat_p256_nonzero_spec,
 fiat_p256_opp_spec,
 fiat_p256_selectznz_spec,
 fiat_p256_sub_spec,
 fiat_p256_to_montgomery_spec] -/
#guard_msgs in
#print axioms rind.armv7.p256_agree

/-- info: rind.armv7.witness.p256Agree witnesses rind.armv7.p256_agree_panic_free; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness rind.armv7.p256_agree_panic_free using rind.armv7.witness.p256Agree

/-- info: 'rind.armv7.p256_agree_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p256_add_spec,
 fiat_p256_from_montgomery_spec,
 fiat_p256_nonzero_spec,
 fiat_p256_opp_spec,
 fiat_p256_selectznz_spec,
 fiat_p256_sub_spec,
 fiat_p256_to_montgomery_spec] -/
#guard_msgs (whitespace := lax) in
#print axioms rind.armv7.p256_agree_panic_free

/-- info: rind.armv7.witness.p256Secret witnesses rind.armv7.p256_shared_secret; outside facts: [] -/
#guard_msgs in
#check_witness rind.armv7.p256_shared_secret using rind.armv7.witness.p256Secret

/-- info: 'rind.armv7.p256_shared_secret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.armv7.p256_shared_secret

/-- info: rind.armv7.witness.base witnesses rind.armv7.nist.p256_scalarmulbase_spec; outside facts: [] -/
#guard_msgs in
#check_witness p256_scalarmulbase_spec using rind.armv7.witness.base

/-- info: 'rind.armv7.nist.p256_scalarmulbase_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p256_from_montgomery_spec,
 fiat_p256_nonzero_spec,
 fiat_p256_opp_spec,
 fiat_p256_selectznz_spec,
 fiat_p256_set_one_spec,
 fiat_p256_sub_spec] -/
#guard_msgs in
#print axioms p256_scalarmulbase_spec

/-- info: rind.armv7.witness.mux witnesses rind.armv7.nist.bignum_mux_spec; outside facts: [] -/
#guard_msgs in
#check_witness bignum_mux_spec using rind.armv7.witness.mux

/-- info: 'rind.armv7.nist.bignum_mux_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bignum_mux_spec

/-- info: rind.armv7.witness.p256Generate witnesses rind.armv7.p256_generate; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness rind.armv7.p256_generate using rind.armv7.witness.p256Generate

/-- info: 'rind.armv7.p256_generate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p256_add_spec,
 fiat_p256_from_montgomery_spec,
 fiat_p256_nonzero_spec,
 fiat_p256_opp_spec,
 fiat_p256_selectznz_spec,
 fiat_p256_set_one_spec,
 fiat_p256_sub_spec,
 fiat_p256_to_montgomery_spec] -/
#guard_msgs in
#print axioms rind.armv7.p256_generate

/-- info: rind.armv7.witness.load witnesses rind.armv7.p256_from_scalar; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness rind.armv7.p256_from_scalar using rind.armv7.witness.load

/-- info: 'rind.armv7.p256_from_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p256_add_spec,
 fiat_p256_from_montgomery_spec,
 fiat_p256_nonzero_spec,
 fiat_p256_opp_spec,
 fiat_p256_selectznz_spec,
 fiat_p256_set_one_spec,
 fiat_p256_sub_spec,
 fiat_p256_to_montgomery_spec] -/
#guard_msgs in
#print axioms rind.armv7.p256_from_scalar

/-- info: rind.armv7.witness.load witnesses rind.armv7.p256_from_scalar_panic_free; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness rind.armv7.p256_from_scalar_panic_free using rind.armv7.witness.load

/-- info: 'rind.armv7.p256_from_scalar_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p256_add_spec,
 fiat_p256_from_montgomery_spec,
 fiat_p256_nonzero_spec,
 fiat_p256_opp_spec,
 fiat_p256_selectznz_spec,
 fiat_p256_set_one_spec,
 fiat_p256_sub_spec,
 fiat_p256_to_montgomery_spec] -/
#guard_msgs (whitespace := lax) in
#print axioms rind.armv7.p256_from_scalar_panic_free

/-- info: rind.armv7.witness.load witnesses rind.armv7.p256_from_pkcs8; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness rind.armv7.p256_from_pkcs8 using rind.armv7.witness.load

/-- info: 'rind.armv7.p256_from_pkcs8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p256_add_spec,
 fiat_p256_from_montgomery_spec,
 fiat_p256_nonzero_spec,
 fiat_p256_opp_spec,
 fiat_p256_selectznz_spec,
 fiat_p256_set_one_spec,
 fiat_p256_sub_spec,
 fiat_p256_to_montgomery_spec] -/
#guard_msgs in
#print axioms rind.armv7.p256_from_pkcs8

/-- info: rind.armv7.witness.load witnesses rind.armv7.p256_from_pkcs8_panic_free; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness rind.armv7.p256_from_pkcs8_panic_free using rind.armv7.witness.load

/-- info: 'rind.armv7.p256_from_pkcs8_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p256_add_spec,
 fiat_p256_from_montgomery_spec,
 fiat_p256_nonzero_spec,
 fiat_p256_opp_spec,
 fiat_p256_selectznz_spec,
 fiat_p256_set_one_spec,
 fiat_p256_sub_spec,
 fiat_p256_to_montgomery_spec] -/
#guard_msgs (whitespace := lax) in
#print axioms rind.armv7.p256_from_pkcs8_panic_free

/-- info: rind.armv7.witness.load witnesses rind.armv7.p256_from_sec1; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness rind.armv7.p256_from_sec1 using rind.armv7.witness.load

/-- info: 'rind.armv7.p256_from_sec1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p256_add_spec,
 fiat_p256_from_montgomery_spec,
 fiat_p256_nonzero_spec,
 fiat_p256_opp_spec,
 fiat_p256_selectznz_spec,
 fiat_p256_set_one_spec,
 fiat_p256_sub_spec,
 fiat_p256_to_montgomery_spec] -/
#guard_msgs in
#print axioms rind.armv7.p256_from_sec1

/-- info: rind.armv7.witness.load witnesses rind.armv7.p256_from_sec1_panic_free; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness rind.armv7.p256_from_sec1_panic_free using rind.armv7.witness.load

/-- info: 'rind.armv7.p256_from_sec1_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p256_add_spec,
 fiat_p256_from_montgomery_spec,
 fiat_p256_nonzero_spec,
 fiat_p256_opp_spec,
 fiat_p256_selectznz_spec,
 fiat_p256_set_one_spec,
 fiat_p256_sub_spec,
 fiat_p256_to_montgomery_spec] -/
#guard_msgs (whitespace := lax) in
#print axioms rind.armv7.p256_from_sec1_panic_free

/-- info: rind.armv7.witness.p256Public witnesses rind.armv7.p256_public_key; outside facts: [] -/
#guard_msgs in
#check_witness rind.armv7.p256_public_key using rind.armv7.witness.p256Public

/-- info: 'rind.armv7.p256_public_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.armv7.p256_public_key

/-- info: rind.armv7.witness.p256EcdsaGenerate witnesses rind.armv7.p256_ecdsa_generate; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 rind.armv7.low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness rind.armv7.p256_ecdsa_generate using rind.armv7.witness.p256EcdsaGenerate

/-- info: 'rind.armv7.p256_ecdsa_generate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p256_add_spec,
 fiat_p256_from_montgomery_spec,
 fiat_p256_nonzero_spec,
 fiat_p256_opp_spec,
 fiat_p256_selectznz_spec,
 fiat_p256_set_one_spec,
 fiat_p256_sub_spec,
 fiat_p256_to_montgomery_spec] -/
#guard_msgs in
#print axioms rind.armv7.p256_ecdsa_generate

/-- info: rind.armv7.witness.ecdsaFromScalar witnesses rind.armv7.p256_ecdsa_from_scalar_and_public_key; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 rind.armv7.low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness rind.armv7.p256_ecdsa_from_scalar_and_public_key using rind.armv7.witness.ecdsaFromScalar

/-- info: 'rind.armv7.p256_ecdsa_from_scalar_and_public_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p256_add_spec,
 fiat_p256_from_montgomery_spec,
 fiat_p256_nonzero_spec,
 fiat_p256_opp_spec,
 fiat_p256_selectznz_spec,
 fiat_p256_set_one_spec,
 fiat_p256_sub_spec,
 fiat_p256_to_montgomery_spec] -/
#guard_msgs in
#print axioms rind.armv7.p256_ecdsa_from_scalar_and_public_key

/-- info: rind.armv7.witness.ecdsaFromScalar witnesses rind.armv7.p256_ecdsa_from_scalar_and_public_key_panic_free; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 rind.armv7.low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs (whitespace := lax) in
#check_witness rind.armv7.p256_ecdsa_from_scalar_and_public_key_panic_free using rind.armv7.witness.ecdsaFromScalar

/-- info: 'rind.armv7.p256_ecdsa_from_scalar_and_public_key_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p256_add_spec,
 fiat_p256_from_montgomery_spec,
 fiat_p256_nonzero_spec,
 fiat_p256_opp_spec,
 fiat_p256_selectznz_spec,
 fiat_p256_set_one_spec,
 fiat_p256_sub_spec,
 fiat_p256_to_montgomery_spec] -/
#guard_msgs (whitespace := lax) in
#print axioms rind.armv7.p256_ecdsa_from_scalar_and_public_key_panic_free

/-- info: rind.armv7.witness.ecdsaLoad witnesses rind.armv7.p256_ecdsa_from_pkcs8; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 rind.armv7.low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness rind.armv7.p256_ecdsa_from_pkcs8 using rind.armv7.witness.ecdsaLoad

/-- info: 'rind.armv7.p256_ecdsa_from_pkcs8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p256_add_spec,
 fiat_p256_from_montgomery_spec,
 fiat_p256_nonzero_spec,
 fiat_p256_opp_spec,
 fiat_p256_selectznz_spec,
 fiat_p256_set_one_spec,
 fiat_p256_sub_spec,
 fiat_p256_to_montgomery_spec] -/
#guard_msgs in
#print axioms rind.armv7.p256_ecdsa_from_pkcs8

/-- info: rind.armv7.witness.ecdsaLoad witnesses rind.armv7.p256_ecdsa_from_pkcs8_panic_free; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 rind.armv7.low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs (whitespace := lax) in
#check_witness rind.armv7.p256_ecdsa_from_pkcs8_panic_free using rind.armv7.witness.ecdsaLoad

/-- info: 'rind.armv7.p256_ecdsa_from_pkcs8_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p256_add_spec,
 fiat_p256_from_montgomery_spec,
 fiat_p256_nonzero_spec,
 fiat_p256_opp_spec,
 fiat_p256_selectznz_spec,
 fiat_p256_set_one_spec,
 fiat_p256_sub_spec,
 fiat_p256_to_montgomery_spec] -/
#guard_msgs (whitespace := lax) in
#print axioms rind.armv7.p256_ecdsa_from_pkcs8_panic_free

/-- info: rind.armv7.witness.ecdsaLoad witnesses rind.armv7.p256_ecdsa_from_sec1; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 rind.armv7.low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness rind.armv7.p256_ecdsa_from_sec1 using rind.armv7.witness.ecdsaLoad

/-- info: 'rind.armv7.p256_ecdsa_from_sec1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p256_add_spec,
 fiat_p256_from_montgomery_spec,
 fiat_p256_nonzero_spec,
 fiat_p256_opp_spec,
 fiat_p256_selectznz_spec,
 fiat_p256_set_one_spec,
 fiat_p256_sub_spec,
 fiat_p256_to_montgomery_spec] -/
#guard_msgs in
#print axioms rind.armv7.p256_ecdsa_from_sec1

/-- info: rind.armv7.witness.ecdsaLoad witnesses rind.armv7.p256_ecdsa_from_sec1_panic_free; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 rind.armv7.low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs (whitespace := lax) in
#check_witness rind.armv7.p256_ecdsa_from_sec1_panic_free using rind.armv7.witness.ecdsaLoad

/-- info: 'rind.armv7.p256_ecdsa_from_sec1_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p256_add_spec,
 fiat_p256_from_montgomery_spec,
 fiat_p256_nonzero_spec,
 fiat_p256_opp_spec,
 fiat_p256_selectznz_spec,
 fiat_p256_set_one_spec,
 fiat_p256_sub_spec,
 fiat_p256_to_montgomery_spec] -/
#guard_msgs (whitespace := lax) in
#print axioms rind.armv7.p256_ecdsa_from_sec1_panic_free

/-- info: rind.armv7.witness.p256Sign witnesses rind.armv7.p256_ecdsa_sign; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   rind.armv7.low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, rind.armv7.low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, rind.armv7.low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok t,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 16#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness rind.armv7.p256_ecdsa_sign using rind.armv7.witness.p256Sign

/-- info: 'rind.armv7.p256_ecdsa_sign' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 rind.armv7.sha256_block_data_order_hw_spec_generated,
 rind.armv7.sha256_block_data_order_neon_spec_generated,
 rind.armv7.sha256_block_data_order_nohw_spec_generated,
 fiat_p256_add_spec,
 fiat_p256_from_montgomery_spec,
 fiat_p256_nonzero_spec,
 fiat_p256_opp_spec,
 fiat_p256_scalar_add_spec,
 fiat_p256_scalar_from_montgomery_spec,
 fiat_p256_scalar_to_montgomery_spec,
 fiat_p256_selectznz_spec,
 fiat_p256_set_one_spec,
 fiat_p256_sub_spec,
 fiat_p256_to_montgomery_spec] -/
#guard_msgs in
#print axioms rind.armv7.p256_ecdsa_sign

/-- info: rind.armv7.witness.p256EcdsaPublic witnesses rind.armv7.p256_ecdsa_key_pair_public_key; outside facts: [] -/
#guard_msgs in
#check_witness rind.armv7.p256_ecdsa_key_pair_public_key using rind.armv7.witness.p256EcdsaPublic

/-- info: 'rind.armv7.p256_ecdsa_key_pair_public_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.armv7.p256_ecdsa_key_pair_public_key

/-- info: rind.armv7.witness.p256Verify witnesses rind.armv7.p256_ecdsa_key_pair_verify; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   rind.armv7.low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, rind.armv7.low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, rind.armv7.low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness rind.armv7.p256_ecdsa_key_pair_verify using rind.armv7.witness.p256Verify

/-- info: 'rind.armv7.p256_ecdsa_key_pair_verify' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 rind.armv7.sha256_block_data_order_hw_spec_generated,
 rind.armv7.sha256_block_data_order_neon_spec_generated,
 rind.armv7.sha256_block_data_order_nohw_spec_generated,
 fiat_p256_add_spec,
 fiat_p256_from_montgomery_spec,
 fiat_p256_nonzero_spec,
 fiat_p256_opp_spec,
 fiat_p256_scalar_from_montgomery_spec,
 fiat_p256_scalar_to_montgomery_spec,
 fiat_p256_selectznz_spec,
 fiat_p256_set_one_spec,
 fiat_p256_sub_spec,
 fiat_p256_to_montgomery_spec] -/
#guard_msgs in
#print axioms rind.armv7.p256_ecdsa_key_pair_verify

/-- info: rind.armv7.witness.p256New witnesses rind.armv7.p256_ecdsa_public_key_new; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   rind.armv7.low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, rind.armv7.low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, rind.armv7.low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness rind.armv7.p256_ecdsa_public_key_new using rind.armv7.witness.p256New

/-- info: 'rind.armv7.p256_ecdsa_public_key_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 rind.armv7.sha256_block_data_order_hw_spec_generated,
 rind.armv7.sha256_block_data_order_neon_spec_generated,
 rind.armv7.sha256_block_data_order_nohw_spec_generated,
 fiat_p256_add_spec,
 fiat_p256_from_montgomery_spec,
 fiat_p256_nonzero_spec,
 fiat_p256_opp_spec,
 fiat_p256_scalar_from_montgomery_spec,
 fiat_p256_scalar_to_montgomery_spec,
 fiat_p256_selectznz_spec,
 fiat_p256_set_one_spec,
 fiat_p256_sub_spec,
 fiat_p256_to_montgomery_spec] -/
#guard_msgs in
#print axioms rind.armv7.p256_ecdsa_public_key_new

/-- info: rind.armv7.witness.p256New witnesses rind.armv7.p256_ecdsa_verify_panic_free; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   rind.armv7.low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, rind.armv7.low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, rind.armv7.low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok t] -/
#guard_msgs (whitespace := lax) in
#check_witness rind.armv7.p256_ecdsa_verify_panic_free using rind.armv7.witness.p256New

/-- info: 'rind.armv7.p256_ecdsa_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 rind.armv7.sha256_block_data_order_hw_spec_generated,
 rind.armv7.sha256_block_data_order_neon_spec_generated,
 rind.armv7.sha256_block_data_order_nohw_spec_generated,
 fiat_p256_add_spec,
 fiat_p256_from_montgomery_spec,
 fiat_p256_nonzero_spec,
 fiat_p256_opp_spec,
 fiat_p256_scalar_from_montgomery_spec,
 fiat_p256_scalar_to_montgomery_spec,
 fiat_p256_selectznz_spec,
 fiat_p256_set_one_spec,
 fiat_p256_sub_spec,
 fiat_p256_to_montgomery_spec] -/
#guard_msgs (whitespace := lax) in
#print axioms rind.armv7.p256_ecdsa_verify_panic_free

/-- info: rind.armv7.witness.p256New witnesses rind.armv7.p256_ecdsa_spki_panic_free; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   rind.armv7.low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, rind.armv7.low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, rind.armv7.low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok t] -/
#guard_msgs (whitespace := lax) in
#check_witness rind.armv7.p256_ecdsa_spki_panic_free using rind.armv7.witness.p256New

/-- info: 'rind.armv7.p256_ecdsa_spki_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 rind.armv7.sha256_block_data_order_hw_spec_generated,
 rind.armv7.sha256_block_data_order_neon_spec_generated,
 rind.armv7.sha256_block_data_order_nohw_spec_generated,
 fiat_p256_add_spec,
 fiat_p256_from_montgomery_spec,
 fiat_p256_nonzero_spec,
 fiat_p256_opp_spec,
 fiat_p256_scalar_from_montgomery_spec,
 fiat_p256_scalar_to_montgomery_spec,
 fiat_p256_selectznz_spec,
 fiat_p256_set_one_spec,
 fiat_p256_sub_spec,
 fiat_p256_to_montgomery_spec] -/
#guard_msgs (whitespace := lax) in
#print axioms rind.armv7.p256_ecdsa_spki_panic_free

/-- info: rind.armv7.witness.p256New witnesses rind.armv7.p256_ecdsa_public_key_new_asn1; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   rind.armv7.low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, rind.armv7.low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, rind.armv7.low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness rind.armv7.p256_ecdsa_public_key_new_asn1 using rind.armv7.witness.p256New

/-- info: 'rind.armv7.p256_ecdsa_public_key_new_asn1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 rind.armv7.sha256_block_data_order_hw_spec_generated,
 rind.armv7.sha256_block_data_order_neon_spec_generated,
 rind.armv7.sha256_block_data_order_nohw_spec_generated,
 fiat_p256_add_spec,
 fiat_p256_from_montgomery_spec,
 fiat_p256_nonzero_spec,
 fiat_p256_opp_spec,
 fiat_p256_scalar_from_montgomery_spec,
 fiat_p256_scalar_to_montgomery_spec,
 fiat_p256_selectznz_spec,
 fiat_p256_set_one_spec,
 fiat_p256_sub_spec,
 fiat_p256_to_montgomery_spec] -/
#guard_msgs in
#print axioms rind.armv7.p256_ecdsa_public_key_new_asn1

/-- info: rind.armv7.witness.p256New witnesses rind.armv7.p256_ecdsa_verify_asn1_panic_free; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   rind.armv7.low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, rind.armv7.low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, rind.armv7.low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok t] -/
#guard_msgs (whitespace := lax) in
#check_witness rind.armv7.p256_ecdsa_verify_asn1_panic_free using rind.armv7.witness.p256New

/-- info: 'rind.armv7.p256_ecdsa_verify_asn1_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 rind.armv7.sha256_block_data_order_hw_spec_generated,
 rind.armv7.sha256_block_data_order_neon_spec_generated,
 rind.armv7.sha256_block_data_order_nohw_spec_generated,
 fiat_p256_add_spec,
 fiat_p256_from_montgomery_spec,
 fiat_p256_nonzero_spec,
 fiat_p256_opp_spec,
 fiat_p256_scalar_from_montgomery_spec,
 fiat_p256_scalar_to_montgomery_spec,
 fiat_p256_selectznz_spec,
 fiat_p256_set_one_spec,
 fiat_p256_sub_spec,
 fiat_p256_to_montgomery_spec] -/
#guard_msgs (whitespace := lax) in
#print axioms rind.armv7.p256_ecdsa_verify_asn1_panic_free

/-- info: rind.armv7.witness.p256Sha512Safe witnesses rind.armv7.p256_ecdsa_sha512_verify_panic_free; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   rind.armv7.low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ o, rind.armv7.low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness rind.armv7.p256_ecdsa_sha512_verify_panic_free using rind.armv7.witness.p256Sha512Safe

/-- info: 'rind.armv7.p256_ecdsa_sha512_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 rind.armv7.sha512_block_data_order_neon_spec_generated,
 rind.armv7.sha512_block_data_order_nohw_spec_generated,
 fiat_p256_add_spec,
 fiat_p256_from_montgomery_spec,
 fiat_p256_nonzero_spec,
 fiat_p256_opp_spec,
 fiat_p256_scalar_from_montgomery_spec,
 fiat_p256_scalar_to_montgomery_spec,
 fiat_p256_selectznz_spec,
 fiat_p256_set_one_spec,
 fiat_p256_sub_spec,
 fiat_p256_to_montgomery_spec] -/
#guard_msgs in
#print axioms rind.armv7.p256_ecdsa_sha512_verify_panic_free

/-- info: rind.armv7.witness.p256Sha512Safe witnesses rind.armv7.p256_ecdsa_sha512_spki_panic_free; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   rind.armv7.low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ o, rind.armv7.low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness rind.armv7.p256_ecdsa_sha512_spki_panic_free using rind.armv7.witness.p256Sha512Safe

/-- info: 'rind.armv7.p256_ecdsa_sha512_spki_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 rind.armv7.sha512_block_data_order_neon_spec_generated,
 rind.armv7.sha512_block_data_order_nohw_spec_generated,
 fiat_p256_add_spec,
 fiat_p256_from_montgomery_spec,
 fiat_p256_nonzero_spec,
 fiat_p256_opp_spec,
 fiat_p256_scalar_from_montgomery_spec,
 fiat_p256_scalar_to_montgomery_spec,
 fiat_p256_selectznz_spec,
 fiat_p256_set_one_spec,
 fiat_p256_sub_spec,
 fiat_p256_to_montgomery_spec] -/
#guard_msgs in
#print axioms rind.armv7.p256_ecdsa_sha512_spki_panic_free
