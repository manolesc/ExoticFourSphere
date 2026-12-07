import MonopoleEquations.ThinTubeGluing.GaugeDeviationHigherOrder
open scoped Topology ContDiff
open Filter Set Metric
noncomputable section
namespace MonopoleEquations

theorem almostStabilizingGaugeEstimate_of_gaugeCovariance [Fact CurvatureGaugeCovariant] [Fact FactorwiseNormalizeIsSmoothRetraction] : AlmostStabilizingGaugeEstimate := by
  intro r s K U k e A hK hKc hKU he hA
  have hGC : CurvatureGaugeCovariant := Fact.out
  have hN : FactorwiseNormalizeIsSmoothRetraction := Fact.out
  obtain ⟨M, hM⟩ := GaugeDeviationBounds.exists_coefficientBounds k he hA hK hKU
  have hM0 := hM.bound_nonneg
  obtain ⟨D, hD⟩ := Metric.isBounded_iff.mp hK.isBounded
  have hD' : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ max D 0 := fun x hx y hy =>
    (dist_eq_norm x y ▸ hD hx hy).trans (le_max_left _ _)
  have key : ∀ j, j ≤ k + 1 → ∃ C, 0 ≤ C ∧ GaugeDeviationBounds.GaugeDeviationBound e A K U k j C := by
    intro j
    induction j with
    | zero => intro _; exact GaugeDeviationBounds.exists_gaugeDeviationBound_zero hGC hN he hA hKc hM (le_max_right _ _) hD'
    | succ j ih =>
      intro hj
      obtain ⟨C, hC0, hC⟩ := ih (by omega)
      exact ⟨_, by positivity, GaugeDeviationBounds.gaugeDeviationBound_succ hGC hN he hA hM (by omega) hC0 hC⟩
  obtain ⟨C, hC0, hC⟩ := key (k + 1) le_rfl
  exact ⟨C, hC0, hC⟩

instance instFactNearbyGaugeOfGaugeCovariance [Fact CurvatureGaugeCovariant] [Fact FactorwiseNormalizeIsSmoothRetraction] :
    Fact AlmostStabilizingGaugeEstimate := ⟨almostStabilizingGaugeEstimate_of_gaugeCovariance⟩

end MonopoleEquations
