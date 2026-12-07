import FourManifoldQuotient.EtaleQuotientGluing.TubeFaces

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Metric Complex Filter

noncomputable section
namespace FourManifoldQuotient
namespace TwistedNegInvConj

def negInvConj (w : ℂ) : ℂ := -(conj w)⁻¹
def negInvUnitVectorSq (k : Parameters) (w : ℂ) : ℂ := -(unitVector (k.normalizedCutoffOneSub w))⁻¹ ^ 2
def reflectionMap (F : ℂ → ℂ) (p : ComplexTwoSpace) : ComplexTwoSpace := (F p.2 / conj p.1, negInvConj p.2)

theorem twistedNegInvConj_eq_reflectionMap (k : Parameters) : k.twistedNegInvConj = reflectionMap (negInvUnitVectorSq k) := rfl

end TwistedNegInvConj
end FourManifoldQuotient
