module
public import Rind.X86_64.Kdf.Types
public import Rind.X86_64.Curves.Types
public import Rind.X86_64.XWingApi
@[expose] public section

/-! The live keys inside the eight concrete handles quoted in FunsExternal.
Each alias retains the algorithm's actual key type and private seed slot. -/
namespace rind.x86_64.setup

abbrev high.hpke.MlKem512Private := high.kem.Impl.DecapsulationKey (MlKemApi.alg .ML_KEM_512)
abbrev high.hpke.MlKem512Public := high.kem.Impl.EncapsulationKey (MlKemApi.alg .ML_KEM_512)
abbrev high.hpke.MlKem768Private := high.kem.Impl.DecapsulationKey (MlKemApi.alg .ML_KEM_768)
abbrev high.hpke.MlKem768Public := high.kem.Impl.EncapsulationKey (MlKemApi.alg .ML_KEM_768)
abbrev high.hpke.MlKem1024Private := high.kem.Impl.DecapsulationKey (MlKemApi.alg .ML_KEM_1024)
abbrev high.hpke.MlKem1024Public := high.kem.Impl.EncapsulationKey (MlKemApi.alg .ML_KEM_1024)
abbrev high.hpke.XWingPrivate := high.kem.Impl.DecapsulationKey XWingApi.xwing
abbrev high.hpke.XWingPublic := high.kem.Impl.EncapsulationKey XWingApi.xwing

end rind.x86_64.setup
