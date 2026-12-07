module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2.Caller
@[expose] public section

/-! The Argon2id index and prefix theorems use only Lean's standard axioms. -/

/-- info: 'Rind.Argon2.params_new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.params_new_spec

/-- info: 'Rind.Argon2.geometry_new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.geometry_new_spec

/-- info: 'Rind.Argon2.directRemainder' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.directRemainder

/-- info: 'Rind.Argon2.lane_of_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.lane_of_spec

/-- info: 'Rind.Argon2.reference_index_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.reference_index_spec

/-- info: 'Rind.Argon2.reference_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.reference_spec

/-- info: 'Rind.Argon2.reference_compressReady' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.reference_compressReady

/-- info: 'Rind.Argon2.fillPrefixes_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.fillPrefixes_full

/-- info: 'Rind.Argon2.prefixesBefore_eq_initialized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.prefixesBefore_eq_initialized

/-- info: 'Rind.Argon2.traversal_compressReady' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.traversal_compressReady
