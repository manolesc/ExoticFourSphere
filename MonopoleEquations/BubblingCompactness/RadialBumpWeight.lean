import MonopoleEquations.BubblingCompactness.DivergenceOfCompactlySupportedFields
open scoped ContDiff Topology
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.EllipsoidMeanDerivative

def radialBump (z : RealFourSpace) : ℝ := Real.smoothTransition (1 - ‖z‖ ^ 2)
def radialBumpWeight (z : RealFourSpace) : ℝ := 2 * deriv Real.smoothTransition (1 - ‖z‖ ^ 2)

theorem contDiff_radialBump : ContDiff ℝ ∞ radialBump :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))

theorem radialBump_nonneg (z : RealFourSpace) : 0 ≤ radialBump z := Real.smoothTransition.nonneg _

theorem radialBump_eq_zero_of_not_mem_ball {z : RealFourSpace} (hz : z ∉ ball (0 : RealFourSpace) 1) : radialBump z = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  simp only [mem_ball, dist_zero_right, not_lt] at hz
  nlinarith [norm_nonneg z]

theorem radialBumpWeight_eq_zero_of_not_mem_closedBall {z : RealFourSpace} (hz : z ∉ closedBall (0 : RealFourSpace) 1) : radialBumpWeight z = 0 := by
  simp only [mem_closedBall, dist_zero_right, not_le] at hz
  have hlt : 1 - ‖z‖ ^ 2 < 0 := by nlinarith [norm_nonneg z]
  have : Real.smoothTransition =ᶠ[𝓝 (1 - ‖z‖ ^ 2)] fun _ => 0 := by
    filter_upwards [Iio_mem_nhds hlt] with s hs
    exact Real.smoothTransition.zero_of_nonpos hs.le
  simp [radialBumpWeight, this.deriv_eq]

theorem radialBumpWeight_nonneg (z : RealFourSpace) : 0 ≤ radialBumpWeight z := by
  have := Real.smoothTransition.monotone.deriv_nonneg (x := 1 - ‖z‖ ^ 2)
  unfold radialBumpWeight; positivity

theorem continuous_radialBumpWeight : Continuous radialBumpWeight :=
  continuous_const.mul ((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl |>.comp
    (continuous_const.sub (continuous_norm.pow 2)))

theorem hasFDerivAt_radialBump (z : RealFourSpace) :
    HasFDerivAt radialBump (-(radialBumpWeight z) • (innerSL ℝ z : RealFourSpace →L[ℝ] ℝ)) z := by
  have h1 : HasFDerivAt (fun y : RealFourSpace => 1 - ‖y‖ ^ 2) (-(2 • (innerSL ℝ z : RealFourSpace →L[ℝ] ℝ))) z := by
    simpa using (hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_sub 1
  have h2 := (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero |>.differentiableAt
    (x := 1 - ‖z‖ ^ 2) |>.hasDerivAt
  have := h2.comp_hasFDerivAt z h1
  show HasFDerivAt (Real.smoothTransition ∘ fun y : RealFourSpace => 1 - ‖y‖ ^ 2) _ z
  refine this.congr_fderiv ?_
  ext v; simp [radialBumpWeight]; ring

theorem fderiv_radialBump_apply (z v : RealFourSpace) : fderiv ℝ radialBump z v = -(radialBumpWeight z * inner ℝ z v) := by
  rw [(hasFDerivAt_radialBump z).fderiv]; simp

theorem sum_fderiv_radialBump_smul_stdBasisVec (z : RealFourSpace) : ∑ m, fderiv ℝ radialBump z (stdBasisVec m) • stdBasisVec m = -(radialBumpWeight z • z) := by
  conv_rhs => arg 1; arg 2; rw [eq_sum_smul_stdBasisVec z]
  simp only [fderiv_radialBump_apply, Finset.smul_sum, ← Finset.sum_neg_distrib, smul_smul]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [stdBasisVec, EuclideanSpace.inner_single_right, neg_smul]

theorem integral_radialBumpWeight_pos : 0 < ∫ z, radialBumpWeight z := by
  obtain ⟨c, hc, hd⟩ := exists_deriv_eq_slope Real.smoothTransition (zero_lt_one' ℝ)
    Real.smoothTransition.continuous.continuousOn
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero).differentiableOn
  rw [Real.smoothTransition.one, Real.smoothTransition.zero] at hd
  norm_num at hd
  refine continuous_radialBumpWeight.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.intro (isCompact_closedBall 0 1) fun z hz => radialBumpWeight_eq_zero_of_not_mem_closedBall hz) radialBumpWeight_nonneg
    (x := Real.sqrt (1 - c) • stdBasisVec 0) ?_
  have hn : ‖Real.sqrt (1 - c) • stdBasisVec 0‖ ^ 2 = 1 - c := by
    rw [norm_smul, norm_stdBasisVec, mul_one, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (by linarith [hc.2])]
  simp only [radialBumpWeight, hn, sub_sub_cancel, hd]; norm_num

theorem exists_norm_iteratedFDeriv_radialBump_le : ∃ P : ℝ, 0 ≤ P ∧ ∀ z : RealFourSpace, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j radialBump z‖ ≤ P := by
  have hc : ∀ j : ℕ, ∃ C, ∀ z : RealFourSpace, ‖iteratedFDeriv ℝ j radialBump z‖ ≤ C := fun j =>
    (contDiff_radialBump.continuous_iteratedFDeriv (by exact_mod_cast le_top)).bounded_above_of_compact_support
      ((HasCompactSupport.intro (isCompact_closedBall (0 : RealFourSpace) 1) fun z hz =>
        radialBump_eq_zero_of_not_mem_ball (fun h => hz (ball_subset_closedBall h))).iteratedFDeriv j)
  obtain ⟨C0, h0⟩ := hc 0
  obtain ⟨C1, h1⟩ := hc 1
  obtain ⟨C2, h2⟩ := hc 2
  refine ⟨max (max C0 C1) (max C2 0), le_max_of_le_right (le_max_right _ _), fun z j hj => ?_⟩
  interval_cases j
  · exact (h0 z).trans (le_max_of_le_left (le_max_left _ _))
  · exact (h1 z).trans (le_max_of_le_left (le_max_right _ _))
  · exact (h2 z).trans (le_max_of_le_right (le_max_left _ _))

theorem exists_radialBumpWeight_le : ∃ Q : ℝ, ∀ z : RealFourSpace, radialBumpWeight z ≤ Q := by
  obtain ⟨Q, hQ⟩ := continuous_radialBumpWeight.bounded_above_of_compact_support
    (HasCompactSupport.intro (isCompact_closedBall (0 : RealFourSpace) 1) fun z hz => radialBumpWeight_eq_zero_of_not_mem_closedBall hz)
  exact ⟨Q, fun z => (le_abs_self _).trans ((Real.norm_eq_abs _).symm ▸ hQ z)⟩

end MonopoleEquations.EllipsoidMeanDerivative
