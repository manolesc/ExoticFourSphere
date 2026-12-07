import MonopoleEquations.QuotientGluingModel.QuotientModelGluedPairs
open scoped ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.VerticalHoleBasePoint

lemma conj_eq_of_norm_add_one_eq_two {v : ℂ} (hv : ‖v + 1‖ = 2) : conj v = 4 / (v + 1) - 1 := by
  have hne : v + 1 ≠ 0 := by intro h; rw [h] at hv; simp at hv
  have h : (v + 1) * conj (v + 1) = 4 := by
    rw [mul_conj, normSq_eq_norm_sq, hv]; norm_num
  rw [map_add, map_one] at h
  field_simp
  linear_combination h

lemma norm_bounds_of_norm_add_one_eq_two {v : ℂ} (hv : ‖v + 1‖ = 2) :
    ‖v - 1‖ ≤ 4 ∧ ‖v‖ ≤ 3 ∧ ‖v + 3‖ ≤ 4 ∧ ‖v - 3‖ ≤ 6 ∧ 1 ≤ ‖v‖ := by
  have e1 : v - 1 = (v + 1) - 2 := by ring
  have e2 : v = (v + 1) - 1 := by ring
  have e3 : v + 3 = (v + 1) + 2 := by ring
  have e4 : v - 3 = (v + 1) - 4 := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [e1]; refine (norm_sub_le _ _).trans ?_; rw [hv]; norm_num
  · rw [e2]; refine (norm_sub_le _ _).trans ?_; rw [hv]; norm_num
  · rw [e3]; refine (norm_add_le _ _).trans ?_; rw [hv]; norm_num
  · rw [e4]; refine (norm_sub_le _ _).trans ?_; rw [hv]; norm_num
  · have := norm_add_le v 1; rw [hv] at this; simp at this; linarith

lemma sq_norm_sub_one_and_add_three_eq {v : ℂ} (hv : ‖v + 1‖ = 2) :
    ‖v - 1‖ ^ 2 = 4 - 4 * v.re ∧ ‖v + 3‖ ^ 2 = 12 + 4 * v.re := by
  have h := congrArg (· ^ 2) hv
  simp only [← normSq_eq_norm_sq, normSq_apply] at h ⊢
  simp at h ⊢
  constructor <;> nlinarith

lemma ne_one_of_re_le_of_lt_one {v : ℂ} {a : ℝ} (hv : v.re ≤ a) (ha : a < 1) : v ≠ 1 := by
  rintro rfl; simp at hv; linarith

lemma ne_zero_of_norm_add_one_eq_two {v : ℂ} (hv : ‖v + 1‖ = 2) : v ≠ 0 := by
  rintro rfl; norm_num at hv

lemma add_one_ne_zero_of_norm_add_one_eq_two {v : ℂ} (hv : ‖v + 1‖ = 2) : v + 1 ≠ 0 := by
  intro h; rw [h] at hv; simp at hv

lemma log_le_logNorm_of_re_le {v : ℂ} {E : ℝ} (hv : ‖v + 1‖ = 2) (hE : 0 < E) (hE1 : E ≤ 1)
    (hre : v.re ≤ (4 - 3 * E ^ 2) / (4 + E ^ 2)) : Real.log E ≤ logNorm (2 * (v - 1) / (v + 3)) := by
  obtain ⟨h1, h3⟩ := sq_norm_sub_one_and_add_three_eq hv
  by_cases h0 : v + 3 = 0
  · rw [h0, div_zero]; simp only [logNorm, norm_zero, Real.log_zero]
    exact Real.log_nonpos hE.le hE1
  · unfold logNorm
    apply Real.log_le_log hE
    have hp : 0 < ‖v + 3‖ := norm_pos_iff.mpr h0
    rw [norm_div, norm_mul, le_div_iff₀ hp]
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2]
    have hre' : v.re * (4 + E ^ 2) ≤ 4 - 3 * E ^ 2 := by
      rwa [le_div_iff₀ (by positivity)] at hre
    have hsq : (E * ‖v + 3‖) ^ 2 ≤ (2 * ‖v - 1‖) ^ 2 := by
      rw [mul_pow, mul_pow, h1, h3]; nlinarith
    have := norm_nonneg (v - 1)
    nlinarith [sq_nonneg (E * ‖v + 3‖ - 2 * ‖v - 1‖), mul_pos hE hp]

def verticalBasePoint (v : ℂ) : ℂ := (v + 1) / (v - 1)

lemma transition_values_verticalBasePoint {v : ℂ} (hv : ‖v + 1‖ = 2) (hv1 : v ≠ 1) :
    transitionAtZero (verticalBasePoint v) = 2 * (v + 1) / (v - 3) ∧ transitionAtInfinity (verticalBasePoint v) = 2 * (v - 1) / (v + 3) ∧
    localCoordAtOne (verticalBasePoint v) = 2 / v := by
  have hvp := add_one_ne_zero_of_norm_add_one_eq_two hv
  have hvm : v - 1 ≠ 0 := sub_ne_zero.mpr hv1
  have hv0 := ne_zero_of_norm_add_one_eq_two hv
  unfold verticalBasePoint
  refine ⟨?_, ?_, ?_⟩
  · unfold transitionAtZero
    rw [show 2 - (v + 1) / (v - 1) = (v - 3) / (v - 1) by field_simp; ring,
      show 2 * ((v + 1) / (v - 1)) = 2 * (v + 1) / (v - 1) by ring, div_div_div_cancel_right₀ hvm]
  · unfold transitionAtInfinity
    rw [show 2 * ((v + 1) / (v - 1)) - 1 = (v + 3) / (v - 1) by field_simp; ring, div_div_eq_mul_div]
  · unfold localCoordAtOne
    rw [show (v + 1) / (v - 1) - 1 = 2 / (v - 1) by field_simp; ring,
      show (v + 1) / (v - 1) + 1 = 2 * v / (v - 1) by field_simp; ring]
    field_simp

lemma verticalBasePoint_sub_one {v : ℂ} (hv1 : v ≠ 1) : verticalBasePoint v - 1 = 2 / (v - 1) := by
  have hvm : v - 1 ≠ 0 := sub_ne_zero.mpr hv1
  unfold verticalBasePoint; field_simp; ring

lemma verticalBasePoint_ne_zero_and_ne_one {v : ℂ} (hv : ‖v + 1‖ = 2) (hv1 : v ≠ 1) : verticalBasePoint v ≠ 0 ∧ verticalBasePoint v ≠ 1 := by
  have hvp := add_one_ne_zero_of_norm_add_one_eq_two hv
  have hvm : v - 1 ≠ 0 := sub_ne_zero.mpr hv1
  refine ⟨div_ne_zero hvp hvm, fun h => ?_⟩
  have := verticalBasePoint_sub_one hv1; rw [h, sub_self] at this
  exact (div_ne_zero two_ne_zero hvm) this.symm

lemma one_sub_conj_verticalBasePoint {v : ℂ} (hv : ‖v + 1‖ = 2) (hv1 : v ≠ 1) : 1 - conj (verticalBasePoint v) = verticalBasePoint v := by
  have hvp := add_one_ne_zero_of_norm_add_one_eq_two hv
  have hvm : v - 1 ≠ 0 := sub_ne_zero.mpr hv1
  unfold verticalBasePoint
  rw [map_div₀, map_add, map_sub, map_one, conj_eq_of_norm_add_one_eq_two hv]
  have h2 : 4 / (v + 1) - 1 - 1 = 2 * (1 - v) / (v + 1) := by field_simp; ring
  have h1 : 4 / (v + 1) - 1 + 1 = 4 / (v + 1) := by ring
  have hm : 1 - v ≠ 0 := fun h => hvm (by linear_combination -h)
  rw [h1, h2]; field_simp; ring

lemma conj_circle_eq_inv (ϑ : Circle) : conj (ϑ : ℂ) = (ϑ : ℂ)⁻¹ := by
  rw [← Circle.coe_inv_eq_conj, Circle.coe_inv]

def holeBasePointRe (E : ℝ) : ℝ := (4 - 3 * E ^ 2) / (4 + E ^ 2)
def holeBasePoint (E : ℝ) : ℂ := ⟨holeBasePointRe E, 8 * E / (4 + E ^ 2)⟩

lemma holeBasePointRe_lt_one {E : ℝ} (hE : 0 < E) : holeBasePointRe E < 1 := by
  unfold holeBasePointRe; rw [div_lt_one (by positivity)]; nlinarith

lemma norm_holeBasePoint_add_one_and_conj (E : ℝ) : ‖holeBasePoint E + 1‖ = 2 ∧ ‖conj (holeBasePoint E) + 1‖ = 2 := by
  have hp : (0 : ℝ) < 4 + E ^ 2 := by positivity
  have h1 : ‖holeBasePoint E + 1‖ ^ 2 = 2 ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply]
    simp [holeBasePoint, holeBasePointRe]; field_simp; ring
  have h2 : ‖conj (holeBasePoint E) + 1‖ ^ 2 = 2 ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply]
    simp [holeBasePoint, holeBasePointRe]; field_simp; ring
  exact ⟨(sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp h1, (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp h2⟩

lemma two_mul_holeBasePoint_sub_one_div_eq (E : ℝ) : 2 * (holeBasePoint E - 1) / (holeBasePoint E + 3) = I * E := by
  have hp : (0 : ℝ) < 4 + E ^ 2 := by positivity
  have h3 : holeBasePoint E + 3 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp [holeBasePoint, holeBasePointRe] at this
    rw [div_add' _ _ _ hp.ne', div_eq_zero_iff] at this; rcases this with h | h <;> nlinarith
  rw [div_eq_iff h3]
  apply Complex.ext <;> simp [holeBasePoint, holeBasePointRe] <;> field_simp <;> ring

lemma two_mul_conj_holeBasePoint_sub_one_div_eq (E : ℝ) : 2 * (conj (holeBasePoint E) - 1) / (conj (holeBasePoint E) + 3) = -I * E := by
  have h := congrArg conj (two_mul_holeBasePoint_sub_one_div_eq E)
  simp only [map_div₀, map_mul, map_sub, map_add, map_ofNat, map_one, conj_I, conj_ofReal] at h
  rw [h]

end MonopoleEquations.VerticalHoleBasePoint
