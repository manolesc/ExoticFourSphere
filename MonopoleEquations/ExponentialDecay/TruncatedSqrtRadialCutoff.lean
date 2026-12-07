import MonopoleEquations.ExponentialDecay.ExteriorUnitaryGaugeDecay
open scoped ContDiff Topology
open MeasureTheory Filter
noncomputable section
namespace MonopoleEquations
namespace TruncatedNormCoshWeight

def sqrtSubSqDivSqrt (d m : ℝ) : ℝ := √m - 2 * d + d ^ 2 / √m

def truncSqrtSubSqDivSqrt (d s : ℝ) : ℝ := sqrtSubSqDivSqrt d (max s (d ^ 2))

def truncSqrtSubSqDivSqrtDeriv (d s : ℝ) : ℝ := (1 - d ^ 2 / max s (d ^ 2)) / (2 * √(max s (d ^ 2)))

lemma hasDerivAt_sqrtSubSqDivSqrt (d m : ℝ) (hm : 0 < m) : HasDerivAt (sqrtSubSqDivSqrt d) ((1 - d ^ 2 / m) / (2 * √m)) m := by
  have hs : 0 < √m := Real.sqrt_pos.2 hm
  have e : √m ^ 2 = m := Real.sq_sqrt hm.le
  have h1 := Real.hasDerivAt_sqrt hm.ne'
  have h2 := (h1.inv hs.ne').const_mul (d ^ 2)
  have h3 := (h1.sub_const (2 * d)).add h2
  have e2 : sqrtSubSqDivSqrt d = (fun x => √x - 2 * d) + fun y => d ^ 2 * (fun x => √x)⁻¹ y := by
    funext y; simp [sqrtSubSqDivSqrt, div_eq_mul_inv]
  rw [e2]; refine h3.congr_deriv ?_; rw [e]; field_simp; ring

lemma truncSqrtSubSqDivSqrtDeriv_eq_zero_of_le_sq (d s : ℝ) (hd : 0 < d) (hs : s ≤ d ^ 2) : truncSqrtSubSqDivSqrtDeriv d s = 0 := by
  have : d ^ 2 ≠ 0 := by positivity
  simp [truncSqrtSubSqDivSqrtDeriv, max_eq_right hs, this]

lemma hasDerivAt_truncSqrtSubSqDivSqrt (d : ℝ) (hd : 0 < d) (s : ℝ) : HasDerivAt (truncSqrtSubSqDivSqrt d) (truncSqrtSubSqDivSqrtDeriv d s) s := by
  have hd2 : 0 < d ^ 2 := by positivity
  rcases lt_trichotomy s (d ^ 2) with hs | hs | hs
  · rw [truncSqrtSubSqDivSqrtDeriv_eq_zero_of_le_sq d s hd hs.le]
    apply (hasDerivAt_const s (sqrtSubSqDivSqrt d (d ^ 2))).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hs] with y hy
    simp [truncSqrtSubSqDivSqrt, max_eq_right (show y < d ^ 2 from hy).le]
  · subst hs
    rw [truncSqrtSubSqDivSqrtDeriv_eq_zero_of_le_sq d _ hd le_rfl]
    have hL : HasDerivWithinAt (truncSqrtSubSqDivSqrt d) 0 (Set.Iic (d ^ 2)) (d ^ 2) :=
      (hasDerivWithinAt_const _ _ (sqrtSubSqDivSqrt d (d ^ 2))).congr (fun y hy => by simp [truncSqrtSubSqDivSqrt, max_eq_right (show y ≤ d ^ 2 from hy)])
        (by simp [truncSqrtSubSqDivSqrt])
    have hR : HasDerivWithinAt (truncSqrtSubSqDivSqrt d) 0 (Set.Ici (d ^ 2)) (d ^ 2) := by
      have := (hasDerivAt_sqrtSubSqDivSqrt d (d ^ 2) hd2).hasDerivWithinAt (s := Set.Ici (d ^ 2))
      rw [div_self hd2.ne', sub_self, zero_div] at this
      exact this.congr (fun y hy => by simp [truncSqrtSubSqDivSqrt, max_eq_left (show d ^ 2 ≤ y from hy)]) (by simp [truncSqrtSubSqDivSqrt])
    have := hL.union hR
    rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at this
  · have hp' : truncSqrtSubSqDivSqrtDeriv d s = (1 - d ^ 2 / s) / (2 * √s) := by simp [truncSqrtSubSqDivSqrtDeriv, max_eq_left hs.le]
    rw [hp']
    apply (hasDerivAt_sqrtSubSqDivSqrt d s (hd2.trans hs)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hs] with y hy
    simp [truncSqrtSubSqDivSqrt, max_eq_left (show d ^ 2 < y from hy).le]

lemma continuous_truncSqrtSubSqDivSqrtDeriv (d : ℝ) (hd : 0 < d) : Continuous (truncSqrtSubSqDivSqrtDeriv d) := by
  have hm : Continuous fun s : ℝ => max s (d ^ 2) := continuous_id.max continuous_const
  have hpos : ∀ s : ℝ, 0 < max s (d ^ 2) := fun s => lt_max_of_lt_right (by positivity)
  unfold truncSqrtSubSqDivSqrtDeriv
  refine Continuous.div (continuous_const.sub (continuous_const.div hm fun s => (hpos s).ne'))
    (continuous_const.mul hm.sqrt) fun s => ?_
  have := Real.sqrt_pos.2 (hpos s)
  positivity

lemma contDiff_one_truncSqrtSubSqDivSqrt (d : ℝ) (hd : 0 < d) : ContDiff ℝ 1 (truncSqrtSubSqDivSqrt d) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s => (hasDerivAt_truncSqrtSubSqDivSqrt d hd s).differentiableAt, ?_⟩
  have : deriv (truncSqrtSubSqDivSqrt d) = truncSqrtSubSqDivSqrtDeriv d := funext fun s => (hasDerivAt_truncSqrtSubSqDivSqrt d hd s).deriv
  rw [this]; exact continuous_truncSqrtSubSqDivSqrtDeriv d hd

lemma truncSqrtSubSqDivSqrt_eq_zero_of_le_sq (d s : ℝ) (hd : 0 < d) (hs : s ≤ d ^ 2) : truncSqrtSubSqDivSqrt d s = 0 := by
  simp only [truncSqrtSubSqDivSqrt, sqrtSubSqDivSqrt, max_eq_right hs, Real.sqrt_sq hd.le]
  field_simp; ring

lemma truncSqrtSubSqDivSqrt_nonneg (d s : ℝ) (hd : 0 < d) : 0 ≤ truncSqrtSubSqDivSqrt d s := by
  have hpos : 0 < max s (d ^ 2) := lt_max_of_lt_right (by positivity)
  have hr := Real.sqrt_pos.2 hpos
  simp only [truncSqrtSubSqDivSqrt, sqrtSubSqDivSqrt]
  set r := √(max s (d ^ 2))
  have : r - 2 * d + d ^ 2 / r = (r - d) ^ 2 / r := by field_simp; ring
  rw [this]; positivity

lemma sub_two_mul_le_truncSqrtSubSqDivSqrt_sq (d x : ℝ) (hd : 0 < d) (hx : 0 ≤ x) : x - 2 * d ≤ truncSqrtSubSqDivSqrt d (x ^ 2) := by
  by_cases hs : x ^ 2 ≤ d ^ 2
  · rw [truncSqrtSubSqDivSqrt_eq_zero_of_le_sq d _ hd hs]; nlinarith
  · rw [not_le] at hs
    have hx' : 0 < x := by nlinarith
    simp only [truncSqrtSubSqDivSqrt, sqrtSubSqDivSqrt, max_eq_left hs.le, Real.sqrt_sq hx]
    have : 0 ≤ d ^ 2 / x := by positivity
    linarith

lemma abs_truncSqrtSubSqDivSqrtDeriv_sq_mul_le_one (d x : ℝ) (hd : 0 < d) (hx : 0 ≤ x) : |truncSqrtSubSqDivSqrtDeriv d (x ^ 2)| * (2 * x) ≤ 1 := by
  by_cases hs : x ^ 2 ≤ d ^ 2
  · rw [truncSqrtSubSqDivSqrtDeriv_eq_zero_of_le_sq d _ hd hs]; simp
  · rw [not_le] at hs
    have hx' : 0 < x := by nlinarith
    have hx2 : 0 < x ^ 2 := by positivity
    simp only [truncSqrtSubSqDivSqrtDeriv, max_eq_left hs.le, Real.sqrt_sq hx]
    have h1 : d ^ 2 / x ^ 2 ≤ 1 := (div_le_one hx2).2 hs.le
    have h0 : 0 ≤ d ^ 2 / x ^ 2 := by positivity
    rw [abs_of_nonneg (div_nonneg (by linarith) (by positivity)), div_mul_cancel₀ _ (by positivity)]
    linarith

def radialCutoff (a b : ℝ) (z : ℂ) : ℝ := Real.smoothTransition ((‖z‖ ^ 2 - a ^ 2) / (b ^ 2 - a ^ 2))

lemma contDiff_radialCutoff (a b : ℝ) : ContDiff ℝ ∞ (radialCutoff a b) :=
  Real.smoothTransition.contDiff.comp (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _)

lemma radialCutoff_eq_zero_of_norm_le (a b : ℝ) (hab : 0 ≤ a ∧ a < b) (z : ℂ) (hz : ‖z‖ ≤ a) : radialCutoff a b z = 0 := by
  have hpos : 0 < b ^ 2 - a ^ 2 := by nlinarith [hab.1, hab.2]
  have : ‖z‖ ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz 2
  apply Real.smoothTransition.zero_of_nonpos
  rw [div_le_iff₀ hpos]; linarith

lemma radialCutoff_eq_one_of_le_norm (a b : ℝ) (hab : 0 ≤ a ∧ a < b) (z : ℂ) (hz : b ≤ ‖z‖) : radialCutoff a b z = 1 := by
  have hpos : 0 < b ^ 2 - a ^ 2 := by nlinarith [hab.1, hab.2]
  have : b ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ (by linarith [hab.1, hab.2]) hz 2
  apply Real.smoothTransition.one_of_one_le
  rw [le_div_iff₀ hpos]; linarith

lemma continuous_coshWeight : Continuous PlanarFieldEquations.coshWeight := by
  unfold PlanarFieldEquations.coshWeight
  exact (Real.continuous_cosh.comp Complex.continuous_re).mul (Real.continuous_cosh.comp Complex.continuous_im)

lemma coshWeight_pos (z : ℂ) : 0 < PlanarFieldEquations.coshWeight z := mul_pos (Real.cosh_pos _) (Real.cosh_pos _)

end TruncatedNormCoshWeight
end MonopoleEquations
