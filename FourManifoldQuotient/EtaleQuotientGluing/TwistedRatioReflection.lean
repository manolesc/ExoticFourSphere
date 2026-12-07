import FourManifoldQuotient.EtaleQuotientGluing.TubeFaces

open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex

noncomputable section
namespace FourManifoldQuotient
namespace TwistedRatioInvConj

def reflectionFactor (k : Parameters) (w : ℂ) : ℂ := (unitVector (k.normalizedCutoffOneSub (-(conj w)⁻¹)) / unitVector (k.normalizedCutoffOneSub (-w))) ^ 2

lemma twistedRatioInvConj_apply (k : Parameters) (p : ComplexTwoSpace) : k.twistedRatioInvConj p = (reflectionFactor k p.2 / conj p.1, (conj p.2)⁻¹) := rfl

end TwistedRatioInvConj
end FourManifoldQuotient
