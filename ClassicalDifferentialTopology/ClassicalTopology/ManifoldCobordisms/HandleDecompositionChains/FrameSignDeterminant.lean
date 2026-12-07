import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.HandleDecompositionChains.AttachingSphereFrames

noncomputable section

open Set Function Filter Topology Metric
open scoped Manifold ContDiff Topology

namespace ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad

open ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement NondegenerateHeightFunction
open ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.ChartLocalHomology ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.FrameDeterminant

variable {n : ℕ} {C : ManifoldTriad.{0} n} {T : C.NondegenerateHeightFunction} {ξ : C.GradientLikeInteriorVectorField T.toFun} {l : ℕ}
  (D : IndexWindowData T ξ (l + 1))

namespace IndexWindowData

lemma basisSign_mul_realSign_det_eq_frameSign (z : ↥(D.gradientSlabData.heightFunction ⁻¹' {D.upperLevel})) (A : Fin D.unstableSphereDim → TangentSpace (𝓡 n) z)
    (B : Fin (l + 1) → TangentSpace (𝓡 n) z) :
    basisSign (tangentBasis z) (D.levelOrientation.toFun z) * realSign ((D.splitTangentBasis z).det (Sum.elim A B)) =
      frameSign (tangentBasis z) (D.levelOrientation.toFun z) (fun i => Fin.append A B (Fin.cast D.unstableSphereDim_add_index_eq.symm i)) := by
  rw [D.splitTangentBasis_det_sumElim z A B]
  rfl

end IndexWindowData

end ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad
