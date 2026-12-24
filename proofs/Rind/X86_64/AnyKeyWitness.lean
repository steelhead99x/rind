module
public import Rind.X86_64.AnyKey
public import Rind.X86_64.MlDsaApiWitnesses
public import Rind.X86_64.SlhDsaWitnesses
@[expose] public section

open Aeneas Aeneas.Std Result rind.spec
namespace rind.x86_64.witness

/-- Use the same parameter dictionaries as the individual loader witnesses,
with entries from both feature families present together. -/
theorem anyKeyLoad (h : Runs) (h256 : RunsP256) (h384 : RunsP384)
    (hi : NoCurveIfma) (hr : IfmaCheckReturns) (hl : LinuxBuild)
    (h3 : RunsSha3) (hm : dsa.Mcdt) (hc : slh.Checks) (h5 : RunsSha512) :
    hypotheses_of% anyKey.from_pkcs8_panic_free := by
  obtain ⟨_, _, _, _, a, ao, ap, ab, ag, al, _, _⟩ := dsa.pkcs44 h3 hm h.1
  obtain ⟨_, _, _, _, b, bo, bp, bb, bg, bl, _, _⟩ := dsa.pkcs65 h3 hm h.1
  obtain ⟨_, _, _, _, c, co, cp, cb, cg, cl, _, _⟩ := dsa.pkcs87 h3 hm h.1
  obtain ⟨hb, _, _, _, _, _, _, s, p, hp, hc', glue, pk, np, sk, ns, ⟨alg, ho⟩, der, _⟩ :=
    slh.pkcs8 hc h5 h3
  exact ⟨h, h256, h384, h5.held, ⟨none, hi⟩, hr, fun _ _ _ => hl,
    h3, hm, hb, h5, glue,
    [.ml44 a ao ap ab ag al, .ml65 b bo bp bb bg bl, .ml87 c co cp cb cg cl,
     .slh s p hp hc' pk np sk ns alg ho], der, trivial⟩

end rind.x86_64.witness
