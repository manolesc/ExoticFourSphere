import MonopoleEquations.RadialAndCylinderGauges.BranchedCoverThreeHalvesPow
open scoped ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace BranchedCoverSmoothness
open PlanarFieldEquations
variable [Fact InterpolatedMetricFamilyProperties]

theorem contDiff_radialCutoff : ContDiff ℝ ∞ radialCutoff := (Fact.out : InterpolatedMetricFamilyProperties).1
theorem warpedMetric_zero_isSmoothPositiveOn_and_contDiff : (warpedMetric 0).IsSmoothPositiveOn puncturedPlane ∧ ContDiff ℝ ∞ (warpedMetric 0).firstFiberWarp ∧ ContDiff ℝ ∞ (warpedMetric 0).secondFiberWarp := by
  have h := (Fact.out : InterpolatedMetricFamilyProperties).2.2.2.2.2.1 0 ⟨le_rfl, zero_le_one⟩
  exact ⟨h.1, h.2.1, h.2.2.1⟩

theorem contDiffAt_zero_of_eq_of_norm_threeHalvesPow_le {f : ℂ → ℝ} (c : ℝ) (h : ∀ u, ‖threeHalvesPow u‖ ≤ 1 / 2 → f u = c) : ContDiffAt ℝ ∞ f 0 := by
  have : f =ᶠ[𝓝 0] fun _ => c := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with u hu
    exact h u (norm_threeHalvesPow_le_of_norm_lt (mem_ball_zero_iff.1 hu))
  exact contDiffAt_const.congr_of_eventuallyEq this

theorem contDiffAt_logConformalFactor_branchedCoverMetric (u0 : ℂ) : ContDiffAt ℝ ∞ branchedCoverMetric.logConformalFactor u0 := by
  rcases eq_or_ne u0 0 with rfl | h0
  · exact contDiffAt_zero_of_eq_of_norm_threeHalvesPow_le _ fun u hu => (branchedCoverMetric_eq_of_norm_threeHalvesPow_le hu).1
  · have hU := mem_rotatedSlitPlane_arg h0
    have : branchedCoverMetric.logConformalFactor =ᶠ[𝓝 u0] fun u => Real.log (3 / 2) + (1 - radialCutoff (threeHalvesPowBranch (Complex.arg u0) u)) * Real.log ‖u‖ / 2 := by
      filter_upwards [(isOpen_rotatedSlitPlane _).mem_nhds hU] with u hu
      rw [logConformalFactor_branchedCoverMetric_of_ne_zero (ne_zero_of_mem_rotatedSlitPlane hu), radialCutoff_eq_of_norm_eq (norm_threeHalvesPowBranch _ u)]
    refine ContDiffAt.congr_of_eventuallyEq ?_ this
    exact contDiffAt_const.add (((contDiffAt_const.sub (contDiff_radialCutoff.contDiffAt.comp u0 (contDiffAt_threeHalvesPowBranch _ hU))).mul
      ((Real.contDiffAt_log.2 (norm_ne_zero_iff.2 h0)).comp u0 (contDiffAt_norm ℝ h0))).div_const 2)

theorem contDiffAt_firstFiberWarp_branchedCoverMetric (u0 : ℂ) : ContDiffAt ℝ ∞ branchedCoverMetric.firstFiberWarp u0 := by
  rcases eq_or_ne u0 0 with rfl | h0
  · exact contDiffAt_zero_of_eq_of_norm_threeHalvesPow_le _ fun u hu => (branchedCoverMetric_eq_of_norm_threeHalvesPow_le hu).2.1
  · have hU := mem_rotatedSlitPlane_arg h0
    have : branchedCoverMetric.firstFiberWarp =ᶠ[𝓝 u0] fun u => (warpedMetric 0).firstFiberWarp (threeHalvesPowBranch (Complex.arg u0) u) := by
      filter_upwards [(isOpen_rotatedSlitPlane _).mem_nhds hU] with u hu
      show (warpedMetric 0).firstFiberWarp (threeHalvesPow u) = _
      exact firstFiberWarp_warpedMetric_zero_eq_of_sq_eq (by rw [threeHalvesPow_sq, threeHalvesPowBranch_sq])
    exact ContDiffAt.congr_of_eventuallyEq (warpedMetric_zero_isSmoothPositiveOn_and_contDiff.2.1.contDiffAt.comp u0 (contDiffAt_threeHalvesPowBranch _ hU)) this

theorem contDiffAt_secondFiberWarp_branchedCoverMetric (u0 : ℂ) : ContDiffAt ℝ ∞ branchedCoverMetric.secondFiberWarp u0 := by
  rcases eq_or_ne u0 0 with rfl | h0
  · exact contDiffAt_zero_of_eq_of_norm_threeHalvesPow_le _ fun u hu => (branchedCoverMetric_eq_of_norm_threeHalvesPow_le hu).2.2
  · have hU := mem_rotatedSlitPlane_arg h0
    have : branchedCoverMetric.secondFiberWarp =ᶠ[𝓝 u0] fun u => (warpedMetric 0).secondFiberWarp (threeHalvesPowBranch (Complex.arg u0) u) := by
      filter_upwards [(isOpen_rotatedSlitPlane _).mem_nhds hU] with u hu
      show (warpedMetric 0).secondFiberWarp (threeHalvesPow u) = _
      exact secondFiberWarp_warpedMetric_zero_eq_of_sq_eq (by rw [threeHalvesPow_sq, threeHalvesPowBranch_sq])
    exact ContDiffAt.congr_of_eventuallyEq (warpedMetric_zero_isSmoothPositiveOn_and_contDiff.2.2.contDiffAt.comp u0 (contDiffAt_threeHalvesPowBranch _ hU)) this

theorem branchedCoverMetric_isSmoothPositiveOn {U : Set ℂ} (hU : IsOpen U) : branchedCoverMetric.IsSmoothPositiveOn U where
  isOpen := hU
  contDiffOn_logConformalFactor := fun u _ => (contDiffAt_logConformalFactor_branchedCoverMetric u).contDiffWithinAt
  contDiffOn_firstFiberWarp := fun u _ => (contDiffAt_firstFiberWarp_branchedCoverMetric u).contDiffWithinAt
  contDiffOn_secondFiberWarp := fun u _ => (contDiffAt_secondFiberWarp_branchedCoverMetric u).contDiffWithinAt
  fiberWarps_pos := fun _ _ => ⟨firstFiberWarp_warpedMetric_zero_pos _, secondFiberWarp_warpedMetric_zero_pos _⟩

omit [Fact InterpolatedMetricFamilyProperties] in
theorem deriv_threeHalvesPowBranch (β : ℝ) {u : ℂ} (hu : u ∈ rotatedSlitPlane β) : deriv (threeHalvesPowBranch β) u =
    (Real.exp (branchedCoverMetric.logConformalFactor u - (warpedMetric 0).logConformalFactor (threeHalvesPowBranch β u)) : ℂ) *
      Complex.exp (((β + Complex.arg (u * Complex.exp (-β * Complex.I))) / 2 : ℝ) * Complex.I) := by
  have hv0 : u * Complex.exp (-β * Complex.I) ≠ 0 := Complex.slitPlane_ne_zero hu
  have hu0 := ne_zero_of_mem_rotatedSlitPlane hu
  have hnv : ‖u * Complex.exp (-β * Complex.I)‖ = ‖u‖ := by
    rw [norm_mul, Complex.norm_exp]; simp
  have hs : branchedCoverMetric.logConformalFactor u - (warpedMetric 0).logConformalFactor (threeHalvesPowBranch β u) = Real.log (3 / 2) + Real.log ‖u‖ / 2 := by
    rw [logConformalFactor_branchedCoverMetric_of_ne_zero hu0]
    have hc : radialCutoff (threeHalvesPowBranch β u) = radialCutoff (threeHalvesPow u) := radialCutoff_eq_of_norm_eq (norm_threeHalvesPowBranch β u)
    have hl : Real.log ‖threeHalvesPowBranch β u‖ = 3 / 2 * Real.log ‖u‖ := by
      rw [norm_threeHalvesPowBranch, norm_threeHalvesPow, Real.log_rpow (norm_pos_iff.2 hu0)]
    simp only [warpedMetric, coneExponent]; rw [hc, hl]; ring
  rw [(hasDerivAt_threeHalvesPowBranch β hu).deriv, hs, Real.exp_add, Real.exp_log (by norm_num)]
  rw [Complex.cpow_def_of_ne_zero hv0]
  have hl : Complex.log (u * Complex.exp (-β * Complex.I)) =
      (Real.log ‖u‖ : ℂ) + (Complex.arg (u * Complex.exp (-β * Complex.I)) : ℂ) * Complex.I := by
    rw [← hnv]; rfl
  rw [hl]
  have key : Complex.exp (3 / 2 * β * Complex.I) *
      Complex.exp (((Real.log ‖u‖ : ℂ) + (Complex.arg (u * Complex.exp (-β * Complex.I)) : ℂ) * Complex.I) *
        (3 / 2 - 1)) * Complex.exp (-β * Complex.I) =
      Complex.exp ((Real.log ‖u‖ : ℂ) / 2) *
        Complex.exp (((β : ℂ) + Complex.arg (u * Complex.exp (-β * Complex.I))) / 2 * Complex.I) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  push_cast at key ⊢
  linear_combination (3 / 2 : ℂ) * key

end BranchedCoverSmoothness
end MonopoleEquations
