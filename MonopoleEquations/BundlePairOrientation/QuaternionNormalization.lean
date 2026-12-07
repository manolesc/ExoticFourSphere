import MonopoleEquations.BundlePairOrientation.OrientationSignProperties
open scoped Quaternion
noncomputable section
namespace MonopoleEquations
namespace QuaternionUnitSectionSquareRoot

def normalize (y : ℍ) : ℍ := ‖y‖⁻¹ • y

theorem norm_sq_eq_re_sq_add_im_sq (y : ℍ) : ‖y‖ ^ 2 = y.re ^ 2 + y.imI ^ 2 + y.imJ ^ 2 + y.imK ^ 2 := by
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']

theorem norm_normalize {y : ℍ} (hy : y ≠ 0) : ‖normalize y‖ = 1 := by
  unfold normalize
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]

theorem normalize_eq_self_of_norm_eq_one {y : ℍ} (hy : ‖y‖ = 1) : normalize y = y := by
  simp [normalize, hy]

theorem mul_star_eq_one_of_norm_eq_one {p : ℍ} (hp : ‖p‖ = 1) : p * star p = 1 := by
  rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hp]; simp

theorem star_mul_eq_one_of_norm_eq_one {p : ℍ} (hp : ‖p‖ = 1) : star p * p = 1 := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hp]; simp

def IsNotNonpositiveReal (y : ℍ) : Prop := ∀ c : ℝ, c ≤ 0 → y ≠ (c : ℍ)

theorem ne_zero_of_isNotNonpositiveReal {y : ℍ} (h : IsNotNonpositiveReal y) : y ≠ 0 := by
  have := h 0 le_rfl; simpa using this

theorem add_norm_ne_zero_of_isNotNonpositiveReal {y : ℍ} (h : IsNotNonpositiveReal y) : y + ‖y‖ • (1 : ℍ) ≠ 0 := by
  intro hz
  apply h (-‖y‖) (by linarith [norm_nonneg y])
  have : y = -(‖y‖ • (1:ℍ)) := eq_neg_of_add_eq_zero_left hz
  rw [this]; ext <;> simp

theorem isNotNonpositiveReal_normalize {y : ℍ} (h : IsNotNonpositiveReal y) : IsNotNonpositiveReal (normalize y) := by
  intro c hc hy
  have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr (ne_zero_of_isNotNonpositiveReal h)
  apply h (‖y‖ * c) (by nlinarith [norm_nonneg y])
  have : y = ‖y‖ • normalize y := by simp [normalize, smul_smul, mul_inv_cancel₀ hn]
  rw [hy] at this
  exact this.trans (by ext <;> simp)

theorem isNotNonpositiveReal_mul_normalize {g u : ℍ} (hu : u ≠ 0) (h : IsNotNonpositiveReal (g * u)) : IsNotNonpositiveReal (g * normalize u) := by
  intro c hc he
  have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  apply h (‖u‖ * c) (by nlinarith [norm_nonneg u])
  have : g * u = ‖u‖ • (g * normalize u) := by simp [normalize, smul_smul, mul_inv_cancel₀ hn]
  rw [this, he]; ext <;> simp

theorem isNotNonpositiveReal_one_add_of_re_eq_zero {η : ℍ} (h : η.re = 0) : IsNotNonpositiveReal (1 + η) := by
  intro c hc he
  have := congrArg (fun q : ℍ => q.re) he
  simp [h] at this
  linarith

theorem isNotNonpositiveReal_segment_one_of_ne_neg_one {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {q : ℍ} (hq : ‖q‖ = 1) (h : t ≠ 0 → q ≠ -1) :
    IsNotNonpositiveReal ((1 - t) • (1 : ℍ) + t • q) := by
  intro c hc he
  have h0 := congrArg (fun q : ℍ => q.re) he
  have h1 := congrArg (fun q : ℍ => q.imI) he
  have h2 := congrArg (fun q : ℍ => q.imJ) he
  have h3 := congrArg (fun q : ℍ => q.imK) he
  have h0 : 1 - t + t * q.re = c := by simpa using h0
  have h1 : t * q.imI = 0 := by simpa using h1
  have h2 : t * q.imJ = 0 := by simpa using h2
  have h3 : t * q.imK = 0 := by simpa using h3
  by_cases ht : t = 0
  · subst ht; linarith
  have hI : q.imI = 0 := (mul_eq_zero.mp h1).resolve_left ht
  have hJ : q.imJ = 0 := (mul_eq_zero.mp h2).resolve_left ht
  have hK : q.imK = 0 := (mul_eq_zero.mp h3).resolve_left ht
  have hq2 := norm_sq_eq_re_sq_add_im_sq q
  rw [hq, hI, hJ, hK] at hq2
  have hre : (q.re - 1) * (q.re + 1) = 0 := by linear_combination -hq2
  rcases mul_eq_zero.mp hre with hr | hr
  · have : q.re = 1 := by linarith
    rw [this] at h0; linarith
  · apply h ht
    ext <;> simp [hI, hJ, hK] <;> linarith

theorem normalize_add_norm_mul_self (y : ℍ) (h : y + ‖y‖ • (1 : ℍ) ≠ 0) :
    normalize (y + ‖y‖ • (1 : ℍ)) * normalize (y + ‖y‖ • (1 : ℍ)) = normalize y := by
  have hr2 := norm_sq_eq_re_sq_add_im_sq y
  have hr0 := norm_nonneg y
  set r := ‖y‖ with hr
  set z := y + r • (1 : ℍ) with hz
  have hzz : z * z = (2 * (y.re + r)) • y := by
    ext <;> simp [hz] <;> first | ring1 | linear_combination hr2
  have hnz : ‖z‖ ^ 2 = 2 * r * (r + y.re) := by
    rw [norm_sq_eq_re_sq_add_im_sq]; simp [hz]; first | linear_combination hr2 | linear_combination -hr2
  have hz0 : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr h
  have hpos : 2 * r * (r + y.re) ≠ 0 := by rw [← hnz]; positivity
  have hr0' : r ≠ 0 := by intro h0; apply hpos; rw [h0]; ring
  have hre : r + y.re ≠ 0 := by intro h0; apply hpos; rw [h0]; ring
  unfold normalize
  rw [smul_mul_smul_comm, hzz, smul_smul]
  congr 1
  rw [← mul_inv, ← sq, hnz, ← hr]
  field_simp
  ring

end QuaternionUnitSectionSquareRoot
end MonopoleEquations
