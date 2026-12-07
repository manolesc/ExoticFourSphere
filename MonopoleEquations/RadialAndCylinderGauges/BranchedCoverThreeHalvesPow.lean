import MonopoleEquations.RadialAndCylinderGauges.MetricAndCovarianceProperties
open scoped ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace BranchedCoverSmoothness
open PlanarFieldEquations

theorem threeHalvesPow_sq (u : ℂ) : threeHalvesPow u ^ 2 = u ^ 3 := by
  unfold threeHalvesPow
  rw [← Complex.cpow_nat_mul]
  have : ((2 : ℕ) : ℂ) * (3 / 2) = ((3 : ℕ) : ℂ) := by push_cast; norm_num
  rw [this, Complex.cpow_natCast]

theorem norm_threeHalvesPow (u : ℂ) : ‖threeHalvesPow u‖ = ‖u‖ ^ (3 / 2 : ℝ) := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp [threeHalvesPow]
  · rw [threeHalvesPow, Complex.norm_cpow_of_ne_zero hu]
    have h1 : (3 / 2 : ℂ).re = 3 / 2 := by norm_num
    have h2 : (3 / 2 : ℂ).im = 0 := by norm_num
    rw [h1, h2]; simp

theorem radialCutoff_eq_of_norm_eq {z w : ℂ} (h : ‖z‖ = ‖w‖) : radialCutoff z = radialCutoff w := by simp [radialCutoff, h]

theorem firstFiberWarp_warpedMetric_zero_neg (z : ℂ) : (warpedMetric 0).firstFiberWarp (-z) = (warpedMetric 0).firstFiberWarp z := by simp [warpedMetric, radialCutoff, Real.cosh_neg]
theorem secondFiberWarp_warpedMetric_zero_neg (z : ℂ) : (warpedMetric 0).secondFiberWarp (-z) = (warpedMetric 0).secondFiberWarp z := by simp [warpedMetric, radialCutoff, Real.cosh_neg]

theorem firstFiberWarp_warpedMetric_zero_eq_of_sq_eq {z w : ℂ} (h : z ^ 2 = w ^ 2) : (warpedMetric 0).firstFiberWarp z = (warpedMetric 0).firstFiberWarp w := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with rfl | rfl
  · rfl
  · exact firstFiberWarp_warpedMetric_zero_neg w
theorem secondFiberWarp_warpedMetric_zero_eq_of_sq_eq {z w : ℂ} (h : z ^ 2 = w ^ 2) : (warpedMetric 0).secondFiberWarp z = (warpedMetric 0).secondFiberWarp w := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with rfl | rfl
  · rfl
  · exact secondFiberWarp_warpedMetric_zero_neg w
theorem norm_eq_of_sq_eq {z w : ℂ} (h : z ^ 2 = w ^ 2) : ‖z‖ = ‖w‖ := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with rfl | rfl
  · rfl
  · exact norm_neg w

def threeHalvesPowBranch (β : ℝ) (u : ℂ) : ℂ :=
  Complex.exp (3 / 2 * β * Complex.I) * threeHalvesPow (u * Complex.exp (-β * Complex.I))
def rotatedSlitPlane (β : ℝ) : Set ℂ := {u | u * Complex.exp (-β * Complex.I) ∈ Complex.slitPlane}

theorem threeHalvesPowBranch_sq (β : ℝ) (u : ℂ) : threeHalvesPowBranch β u ^ 2 = u ^ 3 := by
  have h : Complex.exp (3 / 2 * β * Complex.I) ^ 2 * Complex.exp (-β * Complex.I) ^ 3 = 1 := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    convert Complex.exp_zero using 2; push_cast; ring
  rw [threeHalvesPowBranch, mul_pow, threeHalvesPow_sq, mul_pow]; linear_combination (u ^ 3) * h

theorem isOpen_rotatedSlitPlane (β : ℝ) : IsOpen (rotatedSlitPlane β) :=
  Complex.isOpen_slitPlane.preimage (continuous_id.mul continuous_const)

theorem ne_zero_of_mem_rotatedSlitPlane {β : ℝ} {u : ℂ} (hu : u ∈ rotatedSlitPlane β) : u ≠ 0 := by
  rintro rfl; simp [rotatedSlitPlane] at hu

theorem mem_rotatedSlitPlane_arg {u : ℂ} (hu : u ≠ 0) : u ∈ rotatedSlitPlane (Complex.arg u) := by
  simp only [rotatedSlitPlane, Set.mem_ofPred_eq]
  have h : u * Complex.exp (-(Complex.arg u : ℂ) * Complex.I) = (‖u‖ : ℂ) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I u]
    rw [mul_assoc, ← Complex.exp_add]; simp
  rw [h, Complex.ofReal_mem_slitPlane]; exact norm_pos_iff.2 hu

theorem hasDerivAt_threeHalvesPowBranch (β : ℝ) {u : ℂ} (hu : u ∈ rotatedSlitPlane β) :
    HasDerivAt (threeHalvesPowBranch β) (Complex.exp (3 / 2 * β * Complex.I) *
      (3 / 2 * (u * Complex.exp (-β * Complex.I)) ^ ((3 / 2 : ℂ) - 1) * Complex.exp (-β * Complex.I))) u := by
  have h1 : HasDerivAt (fun u : ℂ => u * Complex.exp (-β * Complex.I)) (Complex.exp (-β * Complex.I)) u := by
    simpa using (hasDerivAt_id u).mul_const (Complex.exp (-β * Complex.I))
  exact (h1.cpow_const hu).const_mul _

theorem contDiffAt_threeHalvesPowBranch (β : ℝ) {u : ℂ} (hu : u ∈ rotatedSlitPlane β) : ContDiffAt ℝ ∞ (threeHalvesPowBranch β) u := by
  have hd : DifferentiableOn ℂ (threeHalvesPowBranch β) (rotatedSlitPlane β) := fun v hv => (hasDerivAt_threeHalvesPowBranch β hv).differentiableAt.differentiableWithinAt
  exact ((hd.contDiffOn (isOpen_rotatedSlitPlane β)).restrict_scalars ℝ).contDiffAt ((isOpen_rotatedSlitPlane β).mem_nhds hu)

theorem norm_threeHalvesPowBranch (β : ℝ) (u : ℂ) : ‖threeHalvesPowBranch β u‖ = ‖threeHalvesPow u‖ := norm_eq_of_sq_eq (by rw [threeHalvesPowBranch_sq, threeHalvesPow_sq])

theorem mem_rotatedSlitPlane_iff {β : ℝ} {u : ℂ} : u ∈ rotatedSlitPlane β ↔ u * Complex.exp (-β * Complex.I) ∈ Complex.slitPlane := Iff.rfl

theorem radialCutoff_eq_one_of_norm_le {z : ℂ} (h : ‖z‖ ≤ 1 / 2) : radialCutoff z = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem branchedCoverMetric_eq_of_norm_threeHalvesPow_le {u : ℂ} (h : ‖threeHalvesPow u‖ ≤ 1 / 2) : branchedCoverMetric.logConformalFactor u = Real.log (3 / 2) ∧ branchedCoverMetric.firstFiberWarp u = 1 ∧ branchedCoverMetric.secondFiberWarp u = 1 := by
  have hc : radialCutoff (threeHalvesPow u) = 1 := radialCutoff_eq_one_of_norm_le h
  refine ⟨?_, ?_, ?_⟩
  · simp only [branchedCoverMetric]; split_ifs <;> simp [hc]
  · simp [branchedCoverMetric, warpedMetric, hc]
  · simp [branchedCoverMetric, warpedMetric, hc]

theorem norm_threeHalvesPow_le_of_norm_lt {u : ℂ} (h : ‖u‖ < 1 / 2) : ‖threeHalvesPow u‖ ≤ 1 / 2 := by
  rw [norm_threeHalvesPow]
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  · have := Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.2 hu) (by linarith) (by norm_num : (1 : ℝ) ≤ 3 / 2)
    rw [Real.rpow_one] at this; linarith

theorem logConformalFactor_branchedCoverMetric_of_ne_zero {u : ℂ} (hu : u ≠ 0) : branchedCoverMetric.logConformalFactor u = Real.log (3 / 2) + (1 - radialCutoff (threeHalvesPow u)) * Real.log ‖u‖ / 2 := by
  simp only [branchedCoverMetric]; rw [if_neg hu]

theorem logConformalFactor_branchedCoverMetric_eq_of_norm_eq {u w : ℂ} (h : ‖u‖ = ‖w‖) : branchedCoverMetric.logConformalFactor u = branchedCoverMetric.logConformalFactor w := by
  rcases eq_or_ne u 0 with rfl | hu
  · rw [norm_zero, eq_comm, norm_eq_zero] at h; rw [h]
  · have hw : w ≠ 0 := by rintro rfl; simp at h; exact hu h
    rw [logConformalFactor_branchedCoverMetric_of_ne_zero hu, logConformalFactor_branchedCoverMetric_of_ne_zero hw, radialCutoff_eq_of_norm_eq (by rw [norm_threeHalvesPow, norm_threeHalvesPow, h] : ‖threeHalvesPow u‖ = ‖threeHalvesPow w‖), h]

theorem firstFiberWarp_warpedMetric_zero_pos (z : ℂ) : 0 < (warpedMetric 0).firstFiberWarp z := by
  have h1 : radialCutoff z ≤ 1 := Real.smoothTransition.le_one _
  have h2 := Real.one_le_cosh z.re
  have := mul_nonneg (by linarith : 0 ≤ 1 - (1 - 0) * radialCutoff z) (by linarith : 0 ≤ Real.cosh z.re - 1)
  show 0 < 1 + (1 - (1 - 0) * radialCutoff z) * (Real.cosh z.re - 1); linarith
theorem secondFiberWarp_warpedMetric_zero_pos (z : ℂ) : 0 < (warpedMetric 0).secondFiberWarp z := by
  have h1 : radialCutoff z ≤ 1 := Real.smoothTransition.le_one _
  have h2 := Real.one_le_cosh z.im
  have := mul_nonneg (by linarith : 0 ≤ 1 - (1 - 0) * radialCutoff z) (by linarith : 0 ≤ Real.cosh z.im - 1)
  show 0 < 1 + (1 - (1 - 0) * radialCutoff z) * (Real.cosh z.im - 1); linarith

theorem norm_cubeRootOfUnity : ‖cubeRootOfUnity‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem cubeRootOfUnity_pow_three : cubeRootOfUnity ^ 3 = 1 := by
  rw [cubeRootOfUnity, ← Complex.exp_nat_mul]
  convert Complex.exp_two_pi_mul_I using 2; push_cast; ring

end BranchedCoverSmoothness
end MonopoleEquations
