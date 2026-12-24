-- Copyright (c) Individual contributors.
-- SPDX-License-Identifier: Apache-2.0 OR BSD-3-Clause

module
public import VgOwned.Hmac.X86_64

namespace rind.vg.x86_64
open VG.Proof.Variants.MdHash.X86_64.Sha512Avx512

@[expose] public def vg_hmac_sha512_init_avx512.artifact := hmacInit init512

end rind.vg.x86_64
