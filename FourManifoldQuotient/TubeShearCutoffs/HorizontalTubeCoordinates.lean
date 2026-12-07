import FourManifoldQuotient.TubeShearCutoffs.CutoffShearAndTubeProperties

open scoped Manifold ContDiff Topology
open Set Metric Complex Filter

noncomputable section
namespace FourManifoldQuotient
namespace HorizontalTube

variable {k : Parameters}

lemma horizontalTube_fst (p : ComplexTwoSpace) : (k.horizontalTube p).1 = k.horizontalShear (k.mobiusFirstCoord p) p.2 := rfl
lemma horizontalTube_snd (p : ComplexTwoSpace) : (k.horizontalTube p).2 = 2 / (2 - k.mobiusFirstCoord p) := rfl

end HorizontalTube
end FourManifoldQuotient
