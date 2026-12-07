import MonopoleEquations.WeightedAnalysis.CoshConnectionWeights
open scoped Topology ContDiff
noncomputable section
namespace MonopoleEquations
namespace WarpedMetricWeights
open WeightedPuncturedPlane ModelDeformationComplex
open PlanarFieldEquations hiding radialCutoff puncturedPlane

theorem contDiff_tauAt (p : PlanarFieldEquations.ParameterPath) : ContDiff ℝ ∞ p.tauAt := by
  unfold PlanarFieldEquations.ParameterPath.tauAt; exact contDiff_const.mul Real.smoothTransition.contDiff
theorem contDiff_exponentsAt (p : PlanarFieldEquations.ParameterPath) : ContDiff ℝ ∞ p.exponentsAt := by
  unfold PlanarFieldEquations.ParameterPath.exponentsAt; exact contDiff_const.add (Real.smoothTransition.contDiff.smul contDiff_const)
theorem contDiff_coneExponentAt (D : CouplingPath) : ContDiff ℝ ∞ D.coneExponentAt := by
  have : D.coneExponentAt = fun s => (2 + D.path.tauAt s) / 3 := rfl
  rw [this]; exact (contDiff_const.add (contDiff_tauAt D.path)).div_const _

section
variable {D : CouplingPath} (hD : D.IsAdmissible)
include hD
theorem tauAt_mem_Icc (s : ℝ) : D.path.tauAt s ∈ Set.Icc (0 : ℝ) 1 := (hD.path_isAdmissible.admissibleAt s).mem_unitInterval
theorem two_thirds_le_coneExponentAt_and_le_one (s : ℝ) : 2 / 3 ≤ D.coneExponentAt s ∧ D.coneExponentAt s ≤ 1 := by
  have h := tauAt_mem_Icc hD s
  have : D.coneExponentAt s = (2 + D.path.tauAt s) / 3 := rfl
  rw [this]; constructor <;> linarith [h.1, h.2]
theorem couplings_pos_and_sqrtTwiceCoupling_identities (f : GaugeFactor 2 2) : 0 < D.couplings f ∧ D.sqrtTwiceCoupling f * D.invSqrtTwiceCoupling f = 1 ∧ D.sqrtTwiceCoupling f * D.sqrtTwiceCoupling f = 2 * D.couplings f := by
  have ht : 0 < D.couplings f := by
    have h1 := hD.one_le_firstCoupling
    have h2 := hD.two_lt_secondCoupling
    unfold CouplingPath.couplings
    rcases f with f | f <;> fin_cases f <;> simp [doubletCouplings] <;> linarith
  refine ⟨ht, ?_, ?_⟩
  · unfold CouplingPath.sqrtTwiceCoupling CouplingPath.invSqrtTwiceCoupling
    exact mul_inv_cancel₀ (Real.sqrt_pos.2 (by linarith)).ne'
  · unfold CouplingPath.sqrtTwiceCoupling
    exact Real.mul_self_sqrt (by linarith)
end

section
variable [Fact ScaleFunctionsProperties]

theorem firstFiberWarp_warpedMetric_bounds {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (z : ℂ) : 1 ≤ (warpedMetric τ).firstFiberWarp z ∧ (warpedMetric τ).firstFiberWarp z ≤ Real.cosh z.re ∧
    Real.cosh z.re ≤ Real.cosh 1 * (warpedMetric τ).firstFiberWarp z := by
  have e : (warpedMetric τ).firstFiberWarp z = 1 + (1 - (1 - τ) * PlanarFieldEquations.radialCutoff z) * (Real.cosh z.re - 1) := rfl
  obtain ⟨c0, c1, -, c3⟩ := cutoff_mem_unitInterval_and_eq_one_or_zero z
  have hc : 1 ≤ Real.cosh z.re := Real.one_le_cosh _
  have h1c : 1 ≤ Real.cosh 1 := Real.one_le_cosh _
  have hb : 0 ≤ (1 - τ) * PlanarFieldEquations.radialCutoff z := mul_nonneg (by linarith [hτ.2]) c0
  have hb1 : (1 - τ) * PlanarFieldEquations.radialCutoff z ≤ 1 := mul_le_one₀ (by linarith [hτ.1]) c0 c1
  have hP1 : 1 ≤ (warpedMetric τ).firstFiberWarp z := by rw [e]; nlinarith
  refine ⟨hP1, by rw [e]; nlinarith, ?_⟩
  rcases le_or_gt 1 ‖z‖ with h | h
  · have : PlanarFieldEquations.radialCutoff z = 0 := c3 h
    rw [e, this]; nlinarith
  · have hr : Real.cosh z.re ≤ Real.cosh 1 := by
      rw [Real.cosh_le_cosh, abs_one]; exact (Complex.abs_re_le_norm z).trans h.le
    nlinarith
theorem secondFiberWarp_warpedMetric_bounds {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (z : ℂ) : 1 ≤ (warpedMetric τ).secondFiberWarp z ∧ (warpedMetric τ).secondFiberWarp z ≤ Real.cosh z.im ∧
    Real.cosh z.im ≤ Real.cosh 1 * (warpedMetric τ).secondFiberWarp z := by
  have e : (warpedMetric τ).secondFiberWarp z = 1 + (1 - (1 - τ) * PlanarFieldEquations.radialCutoff z) * (Real.cosh z.im - 1) := rfl
  obtain ⟨c0, c1, -, c3⟩ := cutoff_mem_unitInterval_and_eq_one_or_zero z
  have hc : 1 ≤ Real.cosh z.im := Real.one_le_cosh _
  have h1c : 1 ≤ Real.cosh 1 := Real.one_le_cosh _
  have hb : 0 ≤ (1 - τ) * PlanarFieldEquations.radialCutoff z := mul_nonneg (by linarith [hτ.2]) c0
  have hb1 : (1 - τ) * PlanarFieldEquations.radialCutoff z ≤ 1 := mul_le_one₀ (by linarith [hτ.1]) c0 c1
  have hP1 : 1 ≤ (warpedMetric τ).secondFiberWarp z := by rw [e]; nlinarith
  refine ⟨hP1, by rw [e]; nlinarith, ?_⟩
  rcases le_or_gt 1 ‖z‖ with h | h
  · have : PlanarFieldEquations.radialCutoff z = 0 := c3 h
    rw [e, this]; nlinarith
  · have hr : Real.cosh z.im ≤ Real.cosh 1 := by
      rw [Real.cosh_le_cosh, abs_one]; exact (Complex.abs_im_le_norm z).trans h.le
    nlinarith

theorem hasCompactSupport_radialCutoff_mul_cosh_re_sub_one : HasCompactSupport fun z : ℂ => PlanarFieldEquations.radialCutoff z * (Real.cosh z.re - 1) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 1) fun x hx => by
    have : 1 ≤ ‖x‖ := by
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx; exact hx.le
    have h0 : PlanarFieldEquations.radialCutoff x = 0 := (cutoff_mem_unitInterval_and_eq_one_or_zero x).2.2.2 this
    show PlanarFieldEquations.radialCutoff x * _ = 0
    rw [h0, zero_mul]
theorem hasCompactSupport_radialCutoff_mul_cosh_im_sub_one : HasCompactSupport fun z : ℂ => PlanarFieldEquations.radialCutoff z * (Real.cosh z.im - 1) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 1) fun x hx => by
    have : 1 ≤ ‖x‖ := by
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx; exact hx.le
    have h0 : PlanarFieldEquations.radialCutoff x = 0 := (cutoff_mem_unitInterval_and_eq_one_or_zero x).2.2.2 this
    show PlanarFieldEquations.radialCutoff x * _ = 0
    rw [h0, zero_mul]
end

end WarpedMetricWeights
end MonopoleEquations
