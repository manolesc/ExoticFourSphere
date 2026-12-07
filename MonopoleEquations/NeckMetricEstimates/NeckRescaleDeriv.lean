import MonopoleEquations.NeckMetricEstimates.SincLogProfile
open scoped ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace NeckRescaleDerivBounds

variable {G Gi : ℝ → ℝ}

theorem one_le_top_withTop : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top

theorem top_ne_zero_withTop : (∞ : WithTop ℕ∞) ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one one_le_top_withTop)

theorem hasDerivAt_deriv_of_isNeckCoordinate (h : IsNeckCoordinate G Gi) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt G (deriv G y) y :=
  ((h.contDiffOn.contDiffAt (Ioo_mem_nhds hy.1 hy.2)).differentiableAt top_ne_zero_withTop).hasDerivAt

theorem hasDerivAt_inverse_of_isNeckCoordinate (h : IsNeckCoordinate G Gi) (s : ℝ) : HasDerivAt Gi (deriv Gi s) s :=
  ((h.contDiff_inverse.differentiable top_ne_zero_withTop) s).hasDerivAt

theorem deriv_inverse_pos_of_isNeckCoordinate (h : IsNeckCoordinate G Gi) (s : ℝ) : 0 < deriv Gi s := by
  have h1 : HasDerivAt (G ∘ Gi) (deriv G (Gi s) * deriv Gi s) s :=
    (hasDerivAt_deriv_of_isNeckCoordinate h (h.inverse_mem_Ioo s)).comp s (hasDerivAt_inverse_of_isNeckCoordinate h s)
  have h2 : G ∘ Gi = id := funext h.apply_inverse_apply
  rw [h2] at h1
  have h3 := h1.unique (hasDerivAt_id s)
  have h4 := h.deriv_pos _ (h.inverse_mem_Ioo s)
  by_contra hc
  replace hc := not_lt.mp hc
  have : deriv G (Gi s) * deriv Gi s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h4.le hc
  linarith

theorem neckRescale_apply (A A' x : ℝ) : neckRescale G Gi A A' x = A' * Gi (A' / A * G (x / A)) := rfl

theorem div_mem_Ioo_zero_one {A x : ℝ} (hA : 0 < A) (hx : x ∈ Ioo 0 A) : x / A ∈ Ioo (0 : ℝ) 1 :=
  ⟨div_pos hx.1 hA, (div_lt_one hA).2 hx.2⟩

theorem neckRescale_mem_Ioo (h : IsNeckCoordinate G Gi) {A A' x : ℝ} (hA' : 0 < A') :
    neckRescale G Gi A A' x ∈ Ioo 0 A' := by
  rw [neckRescale_apply]
  have := h.inverse_mem_Ioo (A' / A * G (x / A))
  exact ⟨mul_pos hA' this.1, mul_lt_of_lt_one_right hA' this.2⟩

theorem neckRescale_self (h : IsNeckCoordinate G Gi) {A x : ℝ} (hA : 0 < A) (hx : x ∈ Ioo 0 A) :
    neckRescale G Gi A A x = x := by
  rw [neckRescale_apply, div_self hA.ne', one_mul, h.inverse_apply_apply _ (div_mem_Ioo_zero_one hA hx)]
  field_simp

theorem neckRescale_sub (h : IsNeckCoordinate G Gi) {A A' x : ℝ} (hA : 0 < A) :
    neckRescale G Gi A A' (A - x) = A' - neckRescale G Gi A A' x := by
  have e : (A - x) / A = 1 - x / A := by field_simp
  rw [neckRescale_apply, neckRescale_apply, e, h.apply_one_sub, mul_neg, h.inverse_neg]
  ring

theorem neckRescale_neckRescale (h : IsNeckCoordinate G Gi) {A A' A'' x : ℝ} (hA : 0 < A) (hA' : 0 < A') :
    neckRescale G Gi A' A'' (neckRescale G Gi A A' x) = neckRescale G Gi A A'' x := by
  have e1 : A' * Gi (A' / A * G (x / A)) / A' = Gi (A' / A * G (x / A)) := by field_simp
  rw [neckRescale_apply, neckRescale_apply, neckRescale_apply, e1, h.apply_inverse_apply]
  have e2 : A'' / A' * (A' / A * G (x / A)) = A'' / A * G (x / A) := by
    field_simp
  rw [e2]

theorem neckRescale_eq_self_of_le_quarter (h : IsNeckCoordinate G Gi) {A A' x : ℝ} (hA : 0 < A) (hA' : 0 < A') (hx : 0 < x)
    (h1 : x ≤ A / 4) (h2 : x ≤ A' / 4) : neckRescale G Gi A A' x = x := by
  have e1 : G (x / A) = -1 / (x / A) :=
    h.apply_eq_neg_inv_of_le _ (div_pos hx hA) (by rw [div_le_iff₀ hA]; linarith)
  have e2 : A' / A * (-1 / (x / A)) = -(A' / x) := by field_simp
  have e3 : -(A' / x) ≤ -4 := by rw [neg_le_neg_iff, le_div_iff₀ hx]; linarith
  rw [neckRescale_apply, e1, e2, h.inverse_eq_neg_inv_of_le _ e3]
  field_simp

theorem hasDerivAt_neckRescale (h : IsNeckCoordinate G Gi) {A A' x : ℝ} (hA : 0 < A) (hx : x ∈ Ioo 0 A) :
    HasDerivAt (neckRescale G Gi A A')
      (A' * (deriv Gi (A' / A * G (x / A)) * (A' / A * (deriv G (x / A) * (1 / A))))) x := by
  have h1 : HasDerivAt (fun y : ℝ => y / A) (1 / A) x := (hasDerivAt_id' x).div_const A
  have h2 := (hasDerivAt_deriv_of_isNeckCoordinate h (div_mem_Ioo_zero_one hA hx)).comp x h1
  have h3 := (hasDerivAt_inverse_of_isNeckCoordinate h (A' / A * G (x / A))).comp x (h2.const_mul (A' / A))
  exact h3.const_mul A'

theorem deriv_neckRescale (h : IsNeckCoordinate G Gi) {A A' x : ℝ} (hA : 0 < A) (hx : x ∈ Ioo 0 A) :
    deriv (neckRescale G Gi A A') x =
      (A' / A) ^ 2 * deriv Gi (A' / A * G (x / A)) * deriv G (x / A) := by
  rw [(hasDerivAt_neckRescale h hA hx).deriv]
  ring

theorem deriv_neckRescale_pos (h : IsNeckCoordinate G Gi) {A A' x : ℝ} (hA : 0 < A) (hA' : 0 < A')
    (hx : x ∈ Ioo 0 A) : 0 < deriv (neckRescale G Gi A A') x := by
  rw [deriv_neckRescale h hA hx]
  have := deriv_inverse_pos_of_isNeckCoordinate h (A' / A * G (x / A))
  have := h.deriv_pos _ (div_mem_Ioo_zero_one hA hx)
  have : 0 < A' / A := div_pos hA' hA
  positivity

end NeckRescaleDerivBounds
end MonopoleEquations
