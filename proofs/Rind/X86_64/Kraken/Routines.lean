module
public import Rind.X86_64.Kraken.Link
public import RindIsa.X86_64.Compare
public import RindIsa.X86_64.KeccakLanes
public import RindIsa.X86_64.KeccakPermute
public import RindIsa.X86_64.MontNohw
public import RindIsa.X86_64.RsazNorm2Red
public import RindIsa.X86_64.RsazRed2Norm
public import RindIsa.X86_64.Sha1
public import RindIsa.X86_64.Sha2
public import RindIsa.X86_64.Sha256x8
public import RindIsa.X86_64.Vpaes
public import RindIsa.X86_64.Zero

/-!
# The routines bound to their linked text

`Rind.X86_64.Kraken` proves each `Grounded`, and `Foundations/Isa/X86_64.lean`
links each one's bytes and compares the result with its text. The list is
apart from the proofs so that check need not load them.
-/

@[expose] public section
namespace Rind.X86_64.Ground

/-- A routine by its path in rind's build. -/
structure Routine where
  path : String
  needs : Needs := {}
  code : VG.Prog isa

def routines : List Routine :=
  [{ path := "cpu::ct_compare_16", code := Compare.fixed },
    { path := "cpu::ct_compare_bytes", code := Compare.bytes },
    { path := "cpu::zero_bytes_sse2", code := Zero.prog false },
    { path := "cpu::zero_bytes_avx2", code := Zero.prog true },
    { path := "mont::bn_mul_mont_nohw", needs := { stack := true }, code := MontNohw.prog },
    { path := "rsaz::rsaz_1024_norm2red_avx2", code := RsazNorm2Red.prog },
    { path := "rsaz::rsaz_1024_red2norm_avx2", code := RsazRed2Norm.prog },
    { path := "sha3_keccak4x_avx2::permute", needs := { stack := true }, code := KeccakPermute.prog },
    { path := "sha3_keccak_lanes::digests4", code := KeccakLanes.digests4 },
    { path := "sha3_keccak_lanes::digests8", code := KeccakLanes.digests8 },
    { path := "sha1::sha1_block_data_order_nohw", needs := { stack := true }, code := Sha1.prog },
    { path := "sha256::sha256_block_data_order_nohw", needs := { symbols := ["K256"], stack := true },
      code := Sha2.prog .scalar256 },
    { path := "sha256x8::compress", needs := { stack := true }, code := Sha256x8.prog },
    { path := "sha512::sha512_block_data_order_nohw", needs := { symbols := ["K512"], stack := true },
      code := Sha2.prog .scalar512 }] ++
  -- `vpaes_consts` holds every table, and an entry's calls push a return.
  [("vpaes_preheat", Vpaes.preheat), ("vpaes_schedule_transform", Vpaes.scheduleTransform),
    ("vpaes_schedule_mangle", Vpaes.scheduleMangle), ("vpaes_encrypt_core", Vpaes.encryptCore),
    ("vpaes_encrypt_core_2x", Vpaes.encryptCore2x), ("vpaes_decrypt_core", Vpaes.decryptCore),
    ("vpaes_encrypt", Vpaes.encrypt), ("vpaes_decrypt", Vpaes.decrypt),
    ("vpaes_ctr32_encrypt_blocks", Vpaes.ctr32EncryptBlocks), ("vpaes_cbc_encrypt", Vpaes.cbcEncrypt)].map
    fun (name, code) =>
      { path := s!"vpaes_x86_64::{name}", needs := { symbols := [Vpaes.constsName], stack := true }, code }

end Rind.X86_64.Ground
