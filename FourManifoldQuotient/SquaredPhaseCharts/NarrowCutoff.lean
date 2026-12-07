import FourManifoldQuotient.FourManifolds.ClosedFourManifold
import Mathlib.Geometry.Manifold.IntegralCurve.Basic
import FourManifoldQuotient.EtaleQuotientGluing.EtaleEquivalenceQuotient
import FourManifoldQuotient.EtaleQuotientGluing.NeckTubeModel

open scoped Manifold ContDiff Topology Real
open Set Metric Complex

noncomputable section
namespace FourManifoldQuotient
namespace Cutoff

def narrowCutoff (ρ : ℝ) : ℝ := smoothCutoff (2 * ρ - 1)

end Cutoff
end FourManifoldQuotient
