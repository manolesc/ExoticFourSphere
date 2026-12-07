import FourManifoldQuotient.TubeShearCutoffs.CutoffShearAndTubeProperties

open Set Complex

noncomputable section
namespace FourManifoldQuotient
namespace VerticalTubeCorner

lemma periodSqrt_eq (k : Parameters) : k.periodSqrt = Real.exp (-k.neckLength) * Real.sqrt k.cutoffRadius := rfl

lemma verticalTube_fst (k : Parameters) (p : ComplexTwoSpace) :
    (k.verticalTube p).1 = p.1 * ((Real.exp (-k.neckLength) * Real.sqrt (k.interpolatedNorm p.2) : ℝ) : ℂ) := rfl

end VerticalTubeCorner
end FourManifoldQuotient
