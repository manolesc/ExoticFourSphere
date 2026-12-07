import FourManifoldQuotient.TubeShearCutoffs.CutoffShearAndTubeProperties

open scoped Manifold ContDiff Topology
open Set Metric Filter

noncomputable section
namespace FourManifoldQuotient
namespace FaceRetraction

def radialScaleFactor (t : ℝ) (N : ℂ) : ℝ := max 1 (Real.exp t / ‖N‖)

def pushRadialOut (t : ℝ) (p : ComplexTwoSpace) : ComplexTwoSpace := (p.1 * (radialScaleFactor t p.1 : ℂ), p.2)

open Classical in
noncomputable def faceRetraction (k : Parameters) (D : TubeFace) (x : ℝ × ComplexTwoSpace) : ComplexTwoSpace :=
  if x.2 ∈ k.tube D then k.tubeChart D (pushRadialOut x.1 (Function.invFunOn (k.tubeChart D) D.chartDomain x.2)) else x.2

noncomputable def faceListRetraction (k : Parameters) : List TubeFace → ℝ × ComplexTwoSpace → ComplexTwoSpace
  | [], x => x.2
  | D :: L, x => faceRetraction k D (x.1, faceListRetraction k L x)

end FaceRetraction
end FourManifoldQuotient
