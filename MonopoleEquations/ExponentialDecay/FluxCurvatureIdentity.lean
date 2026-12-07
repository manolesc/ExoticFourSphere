import MonopoleEquations.ExponentialDecay.FluxCouplingEstimates
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Filter Metric Set
noncomputable section
namespace MonopoleEquations
namespace FluxCutoffIntegration
open PlanarFieldEquations

theorem potentialRe_apply (m : WarpedMetric) (c : ℂ → FieldSpace) (z : ℂ) (α : GaugeAlgebraBasisIndex 2 2) :
    potentialRe m c z α = Real.exp (m.logConformalFactor z) * connectionCoord 0 α (c z) := by simp [potentialRe, connectionCoord_apply]

theorem potentialIm_apply (m : WarpedMetric) (c : ℂ → FieldSpace) (z : ℂ) (α : GaugeAlgebraBasisIndex 2 2) :
    potentialIm m c z α = Real.exp (m.logConformalFactor z) * connectionCoord 2 α (c z) := by simp [potentialIm, connectionCoord_apply]

theorem contDiffOn_exp_mul_connectionCoord {m : WarpedMetric} {c : ℂ → FieldSpace} (hm : m.IsSmoothPositiveOn puncturedPlane) (hc : ContDiffOn ℝ ∞ c puncturedPlane) (i : Fin 4) (α : GaugeAlgebraBasisIndex 2 2) :
    ContDiffOn ℝ ∞ (fun z => Real.exp (m.logConformalFactor z) * connectionCoord i α (c z)) puncturedPlane :=
  hm.contDiffOn_logConformalFactor.exp.mul ((connectionCoord i α).contDiff.comp_contDiffOn hc)

theorem differentiableAt_exp_smul_connectionComponent {m : WarpedMetric} {c : ℂ → FieldSpace} (hm : m.IsSmoothPositiveOn puncturedPlane) (hc : ContDiffOn ℝ ∞ c puncturedPlane) (i : Fin 4) {z : ℂ}
    (hz : z ∈ puncturedPlane) : DifferentiableAt ℝ (fun z => Real.exp (m.logConformalFactor z) • (piLpProj GaugeAlgebra i ∘L orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace) (c z)) z := by
  have h1 : DifferentiableAt ℝ m.logConformalFactor z := (hm.contDiffOn_logConformalFactor.differentiableOn (by simp)).differentiableAt (puncturedPlane_mem_nhds hz)
  have h2 : DifferentiableAt ℝ c z := (hc.differentiableOn (by simp)).differentiableAt (puncturedPlane_mem_nhds hz)
  exact h1.exp.smul ((piLpProj GaugeAlgebra i ∘L orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace).differentiableAt.comp z h2)

theorem derivAlongReal_sub_derivAlongImag_eq_curvatureReIm_inr {m : WarpedMetric} {c : ℂ → FieldSpace} (hm : m.IsSmoothPositiveOn puncturedPlane) (hc : ContDiffOn ℝ ∞ c puncturedPlane) (b : Fin 2) {z : ℂ}
    (hz : z ∈ puncturedPlane) :
    derivAlongReal (fun z => potentialIm m c z (.inr b)) z - derivAlongImag (fun z => potentialRe m c z (.inr b)) z = curvatureReIm m c z (.inr b) := by
  have eT : potentialRe m c = fun z => Real.exp (m.logConformalFactor z) • (piLpProj GaugeAlgebra 0 ∘L orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace) (c z) := rfl
  have eH : potentialIm m c = fun z => Real.exp (m.logConformalFactor z) • (piLpProj GaugeAlgebra 2 ∘L orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace) (c z) := rfl
  have h1 : derivAlongReal (fun z => potentialIm m c z (.inr b)) z = derivAlongReal (potentialIm m c) z (.inr b) :=
    derivAlongReal_continuousLinearMap_comp (EuclideanSpace.proj (.inr b : GaugeAlgebraBasisIndex 2 2)) (f := potentialIm m c) (by rw [eH]; exact differentiableAt_exp_smul_connectionComponent hm hc 2 hz)
  have h2 : derivAlongImag (fun z => potentialRe m c z (.inr b)) z = derivAlongImag (potentialRe m c) z (.inr b) :=
    derivAlongImag_continuousLinearMap_comp (EuclideanSpace.proj (.inr b : GaugeAlgebraBasisIndex 2 2)) (f := potentialRe m c) (by rw [eT]; exact differentiableAt_exp_smul_connectionComponent hm hc 0 hz)
  rw [h1, h2]
  simp [curvatureReIm, bracket_apply_inr]

end FluxCutoffIntegration
end MonopoleEquations
