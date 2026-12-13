module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2.Traversal
@[expose] public section

/-! The Argon2id index, prefix, and traversal theorems use only Lean's standard axioms. -/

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

/-- info: 'Rind.Argon2.params_new_legal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.params_new_legal

/-- info: 'Rind.Argon2.recommended_legal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.recommended_legal

/-- info: 'Rind.Argon2.geometry_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.geometry_valid

/-- info: 'Rind.Argon2.compress_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.compress_spec

/-- info: 'Rind.Argon2.fill_segments_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.fill_segments_spec

/-- info: 'Rind.Argon2.fill_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.fill_spec

/-- info: 'Rind.Argon2.traversal_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.traversal_spec
