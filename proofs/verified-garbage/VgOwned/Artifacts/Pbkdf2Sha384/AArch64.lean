-- Copyright (c) Individual contributors.
-- SPDX-License-Identifier: Apache-2.0 OR BSD-3-Clause

module
public import VgOwned.Pbkdf2.AArch64

namespace rind.vg.aarch64
open VG.Proof.Variants.MdHash.AArch64

@[expose] public def vg_pbkdf2_hmac_sha384_sha512.artifact := pbkdf2 sha384Sha3

end rind.vg.aarch64
