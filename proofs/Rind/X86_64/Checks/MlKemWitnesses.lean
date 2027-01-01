module
import Rind.X86_64.AssemblyWitnesses
import Rind.X86_64.Generated.S2nMlKem
import Rind.X86_64.MlKemApiWitnesses
import Rind.X86_64.MlKemAvx2Witnesses
import Rind.X86_64.MlKemWitnesses
import Rind.X86_64.PanicFree
import Rind.X86_64.VgMlKem768Scrub
import Rind.X86_64.WitnessMarks
import all Rind.FunsExternal
import all Rind.X86_64.FunsExternal

open rind.x86_64

#check_witness rind.x86_64.MlKemCompress.d4_constant_time using rind.x86_64.witness.assembly.d4_constant_time
#check_witness rind.x86_64.MlKemCompress.d5_constant_time using rind.x86_64.witness.assembly.d5_constant_time
#check_witness rind.x86_64.MlKemCompress.d10_constant_time using rind.x86_64.witness.assembly.d10_constant_time
#check_witness rind.x86_64.MlKemCompress.d11_constant_time using rind.x86_64.witness.assembly.d11_constant_time
#check_witness rind.x86_64.MlKemCoding.decompress_spec using rind.x86_64.witness.mlkemDecompress
#check_witness rind.x86_64.MlKemCoding.to_message_bits_spec using rind.x86_64.witness.mlkemToMessage
#check_witness rind.x86_64.MlKemCoding.sample_cbd2_spec using rind.x86_64.witness.mlkemCbd2
#check_witness rind.x86_64.MlKemCoding.sample_cbd3_spec using rind.x86_64.witness.mlkemCbd3
#check_witness rind.x86_64.MlKemGeneric.compress_spec using rind.x86_64.witness.mlkemCompress
#check_witness rind.x86_64.MlKemGeneric.mlkem_compress_d4_spec using rind.x86_64.witness.mlkemCompress4
#check_witness rind.x86_64.MlKemGeneric.mlkem_compress_d5_spec using rind.x86_64.witness.mlkemCompress5
#check_witness rind.x86_64.MlKemGeneric.mlkem_compress_d10_spec using rind.x86_64.witness.mlkemCompress10
#check_witness rind.x86_64.MlKemGeneric.mlkem_compress_d11_spec using rind.x86_64.witness.mlkemCompress11
#check_witness rind.x86_64.MlKemPortable.mlkem_reduce_fallback_spec using rind.x86_64.witness.mlKemAvx2.reduceFallback
#check_witness rind.x86_64.MlKemPortable.mlkem_tomont_fallback_spec using rind.x86_64.witness.mlKemAvx2.tomontFallback
#check_witness rind.x86_64.MlKemPortable.mlkem_ntt_spec using rind.x86_64.witness.mlKemAvx2.portableNtt
#check_witness rind.x86_64.MlKemPortable.mlkem_intt_spec using rind.x86_64.witness.mlKemAvx2.portableIntt
#check_witness rind.x86_64.MlKemPortable.mlkem_mulcache_compute_spec using rind.x86_64.witness.mlKemAvx2.portableCache
#check_witness rind.x86_64.MlKemPortable.mlkem_basemul_k2_spec using rind.x86_64.witness.mlKemAvx2.portableBase2
#check_witness rind.x86_64.MlKemPortable.mlkem_basemul_k3_spec using rind.x86_64.witness.mlKemAvx2.portableBase3
#check_witness rind.x86_64.MlKemPortable.mlkem_basemul_k4_spec using rind.x86_64.witness.mlKemAvx2.portableBase4
#check_witness rind.x86_64.MlKemPortable.mlkem_tobytes_spec using rind.x86_64.witness.mlKemAvx2.portableBytes
#check_witness rind.x86_64.MlKemPortable.mlkem_rej_uniform_vartime_spec using rind.x86_64.witness.mlKemAvx2.portableReject
#check_witness rind.x86_64.MlKemGeneric.mlkem_frombytes_spec using rind.x86_64.witness.mlkemFromBytes
#check_witness rind.x86_64.MlKemRoutines.mlkem_rej_uniform_vartime_spec using rind.x86_64.witness.mlKemAvx2.reject
#check_witness rind.x86_64.vg_mlkem768_keygen_avx512_ct using rind.x86_64.vg_mlkem768_keygen_avx512_ct.witness
#check_witness rind.x86_64.vg_mlkem768_encaps_h_avx512_ct using rind.x86_64.vg_mlkem768_encaps_h_avx512_ct.witness
#check_witness rind.x86_64.vg_mlkem768_encaps_avx512_ct using rind.x86_64.vg_mlkem768_encaps_avx512_ct.witness
#check_witness rind.x86_64.vg_mlkem768_decaps_avx512_ct using rind.x86_64.vg_mlkem768_decaps_avx512_ct.witness
#check_witness rind.x86_64.vg_mlkem768_encaps_avx2_ct using rind.x86_64.vg_mlkem768_encaps_avx2_ct.witness
#check_witness rind.x86_64.vg_mlkem768_check_ek_avx2_ct using rind.x86_64.vg_mlkem768_check_ek_avx2_ct.witness
#check_witness rind.x86_64.vg_mlkem768_keygen_avx512_scrubbed using rind.witness.noArguments
#check_witness rind.x86_64.vg_mlkem768_encaps_h_avx512_scrubbed using rind.witness.noArguments
#check_witness rind.x86_64.vg_mlkem768_encaps_avx512_scrubbed using rind.witness.noArguments
#check_witness rind.x86_64.vg_mlkem768_decaps_avx512_scrubbed using rind.witness.noArguments
#check_witness rind.x86_64.vg_mlkem768_encaps_avx2_scrubbed using rind.witness.noArguments
#check_witness rind.x86_64.MlKemCbd.sample_poly_cbd_spec using rind.x86_64.witness.mlkemSample
#check_witness rind.x86_64.MlKemRoutines.q_data_eq using rind.x86_64.witness.mlKemAvx2.qData
#check_witness rind.x86_64.s2n.mlkem_ntt_ct using rind.x86_64.witness.assembly.mlkem_ntt_ct
#check_witness rind.x86_64.s2n.mlkem_intt_ct using rind.x86_64.witness.assembly.mlkem_intt_ct
#check_witness rind.x86_64.s2n.mlkem_basemul_k2_ct using rind.x86_64.witness.assembly.mlkem_basemul_k2_ct
#check_witness rind.x86_64.s2n.mlkem_basemul_k3_ct using rind.x86_64.witness.assembly.mlkem_basemul_k3_ct
#check_witness rind.x86_64.s2n.mlkem_basemul_k4_ct using rind.x86_64.witness.assembly.mlkem_basemul_k4_ct
#check_witness rind.x86_64.s2n.mlkem_mulcache_compute_ct using rind.x86_64.witness.assembly.mlkem_mulcache_compute_ct
#check_witness rind.x86_64.s2n.mlkem_tomont_ct using rind.x86_64.witness.assembly.mlkem_tomont_ct
#check_witness rind.x86_64.s2n.mlkem_frombytes_ct using rind.x86_64.witness.assembly.mlkem_frombytes_ct
#check_witness rind.x86_64.s2n.mlkem_tobytes_ct using rind.x86_64.witness.assembly.mlkem_tobytes_ct
#check_witness rind.x86_64.s2n.mlkem_unpack_ct using rind.x86_64.witness.assembly.mlkem_unpack_ct
#check_witness rind.x86_64.s2n.sha3_keccak4_f1600_alt_ct using rind.x86_64.witness.assembly.sha3_keccak4_f1600_alt_ct
#check_witness rind.x86_64.MlKemRoutines.mlkem_ntt_spec using rind.x86_64.witness.mlKemAvx2.ntt
#check_witness rind.x86_64.MlKemRoutines.mlkem_intt_spec using rind.x86_64.witness.mlKemAvx2.intt
#check_witness rind.x86_64.MlKemRoutines.mlkem_mulcache_compute_spec using rind.x86_64.witness.mlKemAvx2.mulcacheCompute
#check_witness rind.x86_64.MlKemRoutines.mlkem_basemul_k3_spec using rind.x86_64.witness.mlKemAvx2.basemulK3
#check_witness rind.x86_64.MlKemRoutines.mlkem_reduce_spec using rind.x86_64.witness.mlKemAvx2.reduce
#check_witness rind.x86_64.MlKemRoutines.mlkem_unpack_spec using rind.x86_64.witness.mlKemAvx2.unpack
#check_witness rind.x86_64.MlKemRoutines.mlkem_frombytes_spec using rind.x86_64.witness.mlKemAvx2.frombytes
#check_witness rind.x86_64.MlKemRoutines.mlkem_tobytes_spec using rind.x86_64.witness.mlKemAvx2.tobytes
#check_witness rind.x86_64.MlKemRoutines.mlkem_compress_d10_spec using rind.x86_64.witness.mlKemAvx2.compressD10
#check_witness rind.x86_64.MlKemRoutines.mlkem_compress_d4_spec using rind.x86_64.witness.mlKemAvx2.compressD4
#check_witness rind.x86_64.MlKemRoutines.mlkem_tomont_spec using rind.x86_64.witness.mlKemAvx2.tomont
#check_witness rind.x86_64.MlKemPke.kpke_decrypt_fips using rind.x86_64.witness.kem.decrypt
#check_witness rind.x86_64.MlKemEncrypt.kpke_encrypt_fips using rind.x86_64.witness.kem.encrypt with [
  rind.x86_64.mlkem_frombytes_generated, rind.x86_64.mlkem_rej_uniform_vartime_unchecked_generated,
  rind.x86_64.mlkem_unpack_generated]
#check_witness rind.x86_64.MlKemSample.decoded_new_spec using rind.x86_64.witness.kem.decoded
#check_witness rind.x86_64.MlKemKeygen.kpke_keygen_fips using rind.x86_64.witness.kem.kpke
#check_witness rind.x86_64.MlKemKem.encaps_rind_fips using rind.x86_64.witness.kem.encapsRind with [
  rind.x86_64.mlkem_frombytes_generated, rind.x86_64.mlkem_rej_uniform_vartime_unchecked_generated,
  rind.x86_64.mlkem_unpack_generated]
#check_witness rind.x86_64.MlKemKem.decaps_rind_fips using rind.x86_64.witness.kem.decapsRind with [
  rind.x86_64.mlkem_rej_uniform_vartime_unchecked_generated, rind.x86_64.mlkem_unpack_generated]
#check_witness rind.x86_64.MlKemKem.decaps_mitigated_fips using rind.x86_64.witness.kem.decaps with [
  rind.x86_64.mlkem_rej_uniform_vartime_unchecked_generated, rind.x86_64.mlkem_unpack_generated]
#check_witness rind.x86_64.MlKemKem.encaps_mitigated_fips using rind.x86_64.witness.kem.encap
#check_witness rind.x86_64.MlKemKem.parse_mitigated_fips using rind.x86_64.witness.kem.parse
#check_witness rind.x86_64.MlKemDecapKey.from_bytes_mitigated_fips using rind.x86_64.witness.kem.load
#check_witness rind.x86_64.MlKemDecapKey.parse_mitigated_fips using rind.x86_64.witness.kem.parseDk
#check_witness rind.x86_64.MlKemDecapKey.keygen_mitigated_fips using rind.x86_64.witness.kem.keygen
#check_witness rind.x86_64.MlKemDecapKey.decaps_undecoded_fips using rind.x86_64.witness.kem.undecoded
#check_witness rind.x86_64.MlKemDecapKey.decaps_parsed_fips using rind.x86_64.witness.kem.parsed
#check_witness rind.x86_64.MlKemDecapKey.encode_spec using rind.x86_64.witness.kem.encode
#check_witness rind.x86_64.MlKemApi.from_seed_fips using rind.x86_64.witness.kem.fromSeed
#check_witness rind.x86_64.MlKemApi.generate_fips using rind.x86_64.witness.kem.generate
#check_witness rind.x86_64.MlKemApi.decapsulate_fips using rind.x86_64.witness.kem.decapsulate
#check_witness rind.x86_64.MlKemApi.new_fips using rind.x86_64.witness.kem.newKey
#check_witness rind.x86_64.MlKemApi.encapsulation_key_new_fips using rind.x86_64.witness.kem.newPublic
#check_witness rind.x86_64.MlKemApi.encapsulate_fips using rind.x86_64.witness.kem.encapsulate
#check_witness rind.x86_64.mlkem_ciphertext_new_panic_free using rind.x86_64.witness.kem.ciphertextNew
#check_witness rind.x86_64.mlkem_encapsulation_key_new_panic_free using rind.x86_64.witness.kem.newPublic
#check_witness rind.x86_64.mlkem_decapsulation_key_new_panic_free using rind.x86_64.witness.kem.newKey
