import MonopoleEquations.NeckMetricEstimates.LocalChartCoordinatePrimitive
open scoped RealInnerProductSpace ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace ScaledCoframeBounds
open HolomorphicMapRealForm BubbleGluing

variable {I : ScaledChart} {CB r : ℝ}

theorem scaledComplexSecondDerivMatrix_eq_coframeComplexSecondDeriv [Fact CoframeComplexSecondDerivCalculus] (h : ChartHypotheses I CB r) (hz : ScaledCoframeHypotheses I) (hp : LocalChartRegularOnBall I) {σ : ℝ} {ξ : RealFourSpace} (hw : (σ, ξ) ∈ smoothSet I)
    (hinv : (I.scaledCoframe (σ, ξ)).IsInvertible) :
    I.scaledComplexSecondDerivMatrix (σ, ξ) = coframeComplexSecondDeriv (fun y => I.scaledCoframe (σ, y)) (fun y => I.scaledPotential (σ, y)) ξ := by
  have hL : CoframeComplexSecondDerivCalculus := Fact.out
  have hP := isCoordinatePrimitive_scaledCoframe h hw hinv
  have hPK := isCoordinatePrimitive_coframe_localChart h hp hw hinv
  have hφ : IsSmoothNear I.localChart ξ := Filter.eventually_of_mem (isOpen_ball.mem_nhds hw.1) fun y hy =>
    hp.contDiffOn.contDiffAt (isOpen_ball.mem_nhds hy)
  have hu' := isSmoothNear_potential_localChart h hz hw
  have hT : IsSmoothNear (affineRescaling I) (chartPrimitive I σ ξ) :=
    Filter.Eventually.of_forall fun _ => (I.scaling.contDiff.add contDiff_const).contDiffAt
  have hJ : ∀ᶠ y in 𝓝 (chartPrimitive I σ ξ), NormalizesComplexStructure (fderiv ℝ (affineRescaling I) y) :=
    Filter.Eventually.of_forall fun y => by rw [(hasFDerivAt_affineRescaling y).fderiv, scaling_eq_diagonalCLM]; exact normalizesComplexStructure_diagonalCLM _ _
  have hr0 : I.scale ≠ 0 := (h.scale_eq ▸ h.scale_pos).ne'
  have hTi : (fderiv ℝ (affineRescaling I) (chartPrimitive I σ ξ)).IsInvertible := by
    rw [(hasFDerivAt_affineRescaling _).fderiv, scaling_eq_diagonalCLM]; exact isInvertible_diagonalCLM (mul_ne_zero hr0 (centerHeight_pos h).ne') hr0
  have hid : ∀ᶠ y in 𝓝 ξ, coframePrimitive I σ (I.localChart y) = affineRescaling I (chartPrimitive I σ y) := Filter.Eventually.of_forall (coframePrimitive_localChart_eq_affineRescaling h σ)
  have hr : IsSmoothNear (fun _ : RealFourSpace => 2 * Real.log (I.scale ^ 2 * I.centerHeight)) (chartPrimitive I σ ξ) := IsSmoothNearCalculus.isSmoothNear_const _ _
  have hlev : complexSecondDeriv (fun _ : RealFourSpace => 2 * Real.log (I.scale ^ 2 * I.centerHeight)) (chartPrimitive I σ ξ) = 0 := by
    have := complexSecondDerivCalculus_holds.complexSecondDeriv_const_add_linear (2 * Real.log (I.scale ^ 2 * I.centerHeight)) 0 (chartPrimitive I σ ξ)
    simpa using this
  have huu : ∀ᶠ y in 𝓝 ξ, I.scaledPotential (σ, y) = (I.baseChartData σ).potential I.exponent 0 (I.localChart y) +
      (fun _ : RealFourSpace => 2 * Real.log (I.scale ^ 2 * I.centerHeight)) (chartPrimitive I σ y) := Filter.Eventually.of_forall fun y => rfl
  obtain ⟨_, _, hinner, _⟩ := hL.holomorphic_coord_change (φ := I.localChart) (T := affineRescaling I) (u := fun y => I.scaledPotential (σ, y))
    (r := fun _ : RealFourSpace => 2 * Real.log (I.scale ^ 2 * I.centerHeight)) hP hPK hφ hu' hT hJ hTi hid hr hlev huu
  rw [(hasFDerivAt_affineRescaling _).fderiv, scaling_eq_diagonalCLM] at hinner
  refine ContinuousLinearMap.ext fun v => ext_inner_right ℝ fun w => ?_
  show ⟪I.scaling ((I.baseChartData σ).complexSecondDerivMatrix I.exponent 0 (I.localChart ξ) (I.scaling v)), w⟫ = _
  rw [scaling_eq_diagonalCLM, inner_diagonalCLM_left]
  exact hinner v w

end ScaledCoframeBounds
end MonopoleEquations
