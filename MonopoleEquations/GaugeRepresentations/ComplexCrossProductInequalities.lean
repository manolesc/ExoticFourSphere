import MonopoleEquations.GaugeRepresentations.MomentMapPenaltyStatements
import MonopoleEquations.GaugeRepresentations.MomentMapExcessLowerBound
noncomputable section
namespace MonopoleEquations
namespace ComplexCrossProductInequalities
open Complex

def halfNormSqSubIMul (u : Fin 3 → ℂ) : ℝ := ‖u 1 - I * u 2‖ ^ 2 / 2
def halfNormSqAddIMul (u : Fin 3 → ℂ) : ℝ := ‖u 1 + I * u 2‖ ^ 2 / 2
def realCrossStar (u : Fin 3 → ℂ) (m : Fin 3) : ℝ := (I * crossProduct u (star u) m).re

theorem complexNormSq_nonneg (u : Fin 3 → ℂ) : 0 ≤ complexNormSq u := Finset.sum_nonneg fun _ _ => by positivity
theorem complexNormSq_eq_halfNormSqSubIMul_add (u : Fin 3 → ℂ) : complexNormSq u = halfNormSqSubIMul u + ‖u 0‖ ^ 2 + halfNormSqAddIMul u := by
  simp [complexNormSq, halfNormSqSubIMul, halfNormSqAddIMul, Fin.sum_univ_three, Complex.sq_norm, normSq_apply]; ring
theorem realCrossStar_zero (u : Fin 3 → ℂ) : realCrossStar u 0 = halfNormSqSubIMul u - halfNormSqAddIMul u := by
  simp [realCrossStar, halfNormSqSubIMul, halfNormSqAddIMul, cross_apply, Complex.sq_norm, normSq_apply]; ring
theorem complexNormSq_crossProduct (u v : Fin 3 → ℂ) : complexNormSq (crossProduct u v) = complexNormSq u * complexNormSq v - ‖u ⬝ᵥ star v‖ ^ 2 := by
  simp [complexNormSq, cross_apply, dotProduct, Fin.sum_univ_three, Complex.sq_norm, normSq_apply]; ring
theorem complexNormSq_star (u : Fin 3 → ℂ) : complexNormSq (star u) = complexNormSq u := by simp [complexNormSq]
theorem sq_norm_dotProduct_le (u v : Fin 3 → ℂ) : ‖u ⬝ᵥ v‖ ^ 2 ≤ complexNormSq u * complexNormSq v := by
  have h := complexNormSq_crossProduct u (star v)
  rw [star_star, complexNormSq_star] at h
  linarith [complexNormSq_nonneg (crossProduct u (star v))]
theorem sum_realCrossStar_mul_eq (u v : Fin 3 → ℂ) : realCrossStar u 0 * realCrossStar v 0 + realCrossStar u 1 * realCrossStar v 1 + realCrossStar u 2 * realCrossStar v 2 =
    ‖u ⬝ᵥ star v‖ ^ 2 - ‖u ⬝ᵥ v‖ ^ 2 := by
  simp [realCrossStar, cross_apply, dotProduct, Fin.sum_univ_three, Complex.sq_norm, normSq_apply]; ring
theorem sq_norm_dotProduct_star_self (u : Fin 3 → ℂ) : ‖u ⬝ᵥ star u‖ ^ 2 = complexNormSq u ^ 2 := by
  simp [complexNormSq, dotProduct, Fin.sum_univ_three, Complex.sq_norm, normSq_apply]; ring
theorem complexNormSq_smul (c : ℂ) (u : Fin 3 → ℂ) : complexNormSq (c • u) = ‖c‖ ^ 2 * complexNormSq u := by
  simp [complexNormSq, Fin.sum_univ_three]; ring
theorem complexNormSq_mul_sq_norm_dotProduct_self_le (u v : Fin 3 → ℂ) (h : u ⬝ᵥ v = 0) :
    complexNormSq v * ‖u ⬝ᵥ u‖ ^ 2 ≤ complexNormSq u * complexNormSq (crossProduct u v) := by
  have h1 : crossProduct u (crossProduct u v) = (-(u ⬝ᵥ u)) • v + (u ⬝ᵥ v) • u := by
    ext i; fin_cases i <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring
  have h2 := complexNormSq_crossProduct u (crossProduct u v)
  rw [h1, h, zero_smul, add_zero, complexNormSq_smul, norm_neg] at h2
  nlinarith [sq_nonneg ‖u ⬝ᵥ star (crossProduct u v)‖]
theorem complexNormSq_crossProduct_comm (u v : Fin 3 → ℂ) : complexNormSq (crossProduct v u) = complexNormSq (crossProduct u v) := by
  rw [← cross_anticomm, ← neg_one_smul ℂ, complexNormSq_smul]; simp
theorem sq_norm_add_le_two_mul (p q : ℂ) : ‖p + q‖ ^ 2 ≤ 2 * ‖p‖ ^ 2 + 2 * ‖q‖ ^ 2 := by
  simp only [Complex.sq_norm, normSq_apply, add_re, add_im]
  nlinarith [sq_nonneg (p.re - q.re), sq_nonneg (p.im - q.im)]
theorem sq_norm_add_add_le_three_mul (p q r : ℂ) : ‖p + q + r‖ ^ 2 ≤ 3 * (‖p‖ ^ 2 + ‖q‖ ^ 2 + ‖r‖ ^ 2) := by
  simp only [Complex.sq_norm, normSq_apply, add_re, add_im]
  nlinarith [sq_nonneg (p.re - q.re), sq_nonneg (p.im - q.im), sq_nonneg (p.re - r.re),
    sq_nonneg (p.im - r.im), sq_nonneg (q.re - r.re), sq_nonneg (q.im - r.im)]
theorem complexNormSq_add_le (u v : Fin 3 → ℂ) : complexNormSq (u + v) ≤ 2 * complexNormSq u + 2 * complexNormSq v := by
  simp only [complexNormSq, Fin.sum_univ_three, Pi.add_apply]
  linarith [sq_norm_add_le_two_mul (u 0) (v 0), sq_norm_add_le_two_mul (u 1) (v 1), sq_norm_add_le_two_mul (u 2) (v 2)]
theorem halfNormSqSubIMul_nonneg (u : Fin 3 → ℂ) : 0 ≤ halfNormSqSubIMul u := by unfold halfNormSqSubIMul; positivity
theorem halfNormSqAddIMul_nonneg (u : Fin 3 → ℂ) : 0 ≤ halfNormSqAddIMul u := by unfold halfNormSqAddIMul; positivity

def isotropicVector (β : ℂ) : Fin 3 → ℂ := ![0, β, I * β]
theorem complexNormSq_isotropicVector (β : ℂ) : complexNormSq (isotropicVector β) = 2 * ‖β‖ ^ 2 := by
  simp [complexNormSq, isotropicVector, Fin.sum_univ_three]; ring
theorem sq_norm_dotProduct_isotropicVector (u : Fin 3 → ℂ) (β : ℂ) : ‖u ⬝ᵥ isotropicVector β‖ ^ 2 = 2 * ‖β‖ ^ 2 * halfNormSqAddIMul u := by
  have : u ⬝ᵥ isotropicVector β = β * (u 1 + I * u 2) := by
    simp [isotropicVector, dotProduct, Fin.sum_univ_three]; ring
  rw [this, norm_mul, halfNormSqAddIMul]; ring
theorem four_mul_complexNormSq_le (w : Fin 3 → ℂ) (β : ℂ) : 4 * complexNormSq w ≤ 2 * complexNormSq ((2 : ℂ) • w + isotropicVector β) + 4 * ‖β‖ ^ 2 := by
  have h := complexNormSq_add_le ((2 : ℂ) • w + isotropicVector β) (isotropicVector (-β))
  have h1 : (2 : ℂ) • w + isotropicVector β + isotropicVector (-β) = (2 : ℂ) • w := by
    have : isotropicVector β + isotropicVector (-β) = 0 := by ext i; fin_cases i <;> simp [isotropicVector]
    rw [add_assoc, this, add_zero]
  rw [h1, complexNormSq_smul, complexNormSq_isotropicVector, norm_neg] at h
  norm_num at h ⊢
  linarith
theorem sq_norm_zero_mul_le_of_dotProduct_eq_zero (u v : Fin 3 → ℂ) (h : u ⬝ᵥ v = 0) :
    ‖u 0‖ ^ 2 * ‖v 0‖ ^ 2 ≤ 2 * (halfNormSqSubIMul u * halfNormSqAddIMul v + halfNormSqAddIMul u * halfNormSqSubIMul v) := by
  have h1 : (-2) * (u 0 * v 0) = (u 1 - I * u 2) * (v 1 + I * v 2) + (u 1 + I * u 2) * (v 1 - I * v 2) := by
    simp only [dotProduct, Fin.sum_univ_three] at h
    linear_combination (-2) * h + 2 * u 2 * v 2 * I_mul_I
  have h2 := sq_norm_add_le_two_mul ((u 1 - I * u 2) * (v 1 + I * v 2)) ((u 1 + I * u 2) * (v 1 - I * v 2))
  rw [← h1] at h2
  simp only [norm_mul, norm_neg, Complex.norm_ofNat] at h2
  unfold halfNormSqSubIMul halfNormSqAddIMul
  nlinarith
theorem sq_norm_le_three_mul_complexNormSq_add (u v : Fin 3 → ℂ) (β : ℂ) : ‖β‖ ^ 2 ≤ 3 * (complexNormSq ((2 : ℂ) • crossProduct u v + isotropicVector β) / 2 +
    2 * ‖v 0‖ ^ 2 * halfNormSqSubIMul u + 2 * ‖u 0‖ ^ 2 * halfNormSqSubIMul v) := by
  set e := (2 : ℂ) • crossProduct u v + isotropicVector β with he
  have h1 : β = (e 1 - I * e 2) / 2 + (-I) * (v 0 * (u 1 - I * u 2)) + I * (u 0 * (v 1 - I * v 2)) := by
    simp [he, isotropicVector, cross_apply]
    linear_combination (β / 2 - v 0 * u 2 + u 0 * v 2) * I_mul_I
  have h2 := sq_norm_add_add_le_three_mul ((e 1 - I * e 2) / 2) ((-I) * (v 0 * (u 1 - I * u 2))) (I * (u 0 * (v 1 - I * v 2)))
  rw [← h1] at h2
  simp only [norm_mul, norm_neg, norm_div, Complex.norm_ofNat, Complex.norm_I] at h2
  have h4 := complexNormSq_eq_halfNormSqSubIMul_add e
  have h5 := halfNormSqAddIMul_nonneg e
  have h6 := sq_nonneg ‖e 0‖
  unfold halfNormSqSubIMul at *
  nlinarith
end ComplexCrossProductInequalities
open ComplexCrossProductInequalities

theorem rankOneMomentMapExcessCoercive : RankOneMomentMapExcessCoercive := by
  refine ⟨2000000, 1 / 512, 1 / 8, by norm_num, by norm_num, by norm_num, ?_⟩
  intro u v x x' huv hc hx hx' hcx
  have hb : complexNormSq x = ‖x 0‖ ^ 2 := by simp [complexNormSq, hx]
  have hb' : ‖x' 0‖ ^ 2 = ‖x 0‖ ^ 2 := by rw [← hb, hcx]; simp [complexNormSq, hx']
  have hβ : ‖x 0 * x' 0‖ ^ 2 = (‖x 0‖ ^ 2) ^ 2 := by rw [norm_mul, mul_pow, hb']; ring
  have hsy : complexSymmetricMoment x x' = isotropicVector (x 0 * x' 0) := by
    ext i; fin_cases i <;> simp [complexSymmetricMoment, isotropicVector, hx, hx']
  have hS : (complexNormSq u + complexNormSq v + complexNormSq x + complexNormSq x') / 2 = complexNormSq u + ‖x 0‖ ^ 2 := by rw [← hc, ← hcx, hb]; ring
  have hh0 : (realMomentVector x 0 + realMomentVector x' 0) / 2 = ‖x 0‖ ^ 2 := by simp [realMomentVector, hx, hx', hb']
  have hh1 : (realMomentVector x 1 + realMomentVector x' 1) / 2 = 0 := by simp [realMomentVector, hx, hx']
  have hh2 : (realMomentVector x 2 + realMomentVector x' 2) / 2 = 0 := by simp [realMomentVector, hx, hx']
  have hadd : ∀ m, (Complex.I * (crossProduct u (star u) + crossProduct v (star v)) m).re
      = realCrossStar u m + realCrossStar v m := fun m => by simp only [realCrossStar, Pi.add_apply, mul_add, Complex.add_re]
  have hsub : ∀ m, (Complex.I * (crossProduct u (star u) - crossProduct v (star v)) m).re
      = realCrossStar u m - realCrossStar v m := fun m => by simp only [realCrossStar, Pi.sub_apply, mul_sub, Complex.sub_re]
  set e := (2 : ℂ) • crossProduct u v + isotropicVector (x 0 * x' 0) with he
  have hf : rankOneMomentMapExcess 2000000 u v x x' = (halfNormSqSubIMul u - halfNormSqAddIMul u + halfNormSqSubIMul v - halfNormSqAddIMul v + ‖x 0‖ ^ 2) ^ 2 +
      ((realCrossStar u 1 + realCrossStar v 1) ^ 2 + (realCrossStar u 2 + realCrossStar v 2) ^ 2) + (1 + 2000000) * complexNormSq e - (complexNormSq u + ‖x 0‖ ^ 2) ^ 2 := by
    simp only [rankOneMomentMapExcess, vectorEntriesSqSum, Fin.sum_univ_three, hadd, hh0, hh1, hh2, hS, hsy, realCrossStar_zero, he]; ring
  have ht : rankOneQuarticCrossInvariant u v x x' = ‖x 0‖ ^ 2 * ((halfNormSqSubIMul u - halfNormSqAddIMul u - halfNormSqSubIMul v + halfNormSqAddIMul v) / 2) := by
    simp only [rankOneQuarticCrossInvariant, Fin.sum_univ_three, hsub, hh0, hh1, hh2, realCrossStar_zero]; ring
  rw [hf, ht, hS]
  have hvu : v ⬝ᵥ u = 0 := by rw [dotProduct_comm, huv]
  have hue : u ⬝ᵥ e = u ⬝ᵥ isotropicVector (x 0 * x' 0) := by
    rw [he, dotProduct_add, dotProduct_smul, dot_self_cross]; simp
  have hve : v ⬝ᵥ e = v ⬝ᵥ isotropicVector (x 0 * x' 0) := by
    rw [he, dotProduct_add, dotProduct_smul, dot_cross_self]; simp
  refine sq_excess_lowerBound (complexNormSq u) (‖x 0‖ ^ 2) (halfNormSqSubIMul u) (‖u 0‖ ^ 2) (halfNormSqAddIMul u) (halfNormSqSubIMul v) (‖v 0‖ ^ 2) (halfNormSqAddIMul v) (complexNormSq e) _
    (‖u ⬝ᵥ u‖ ^ 2) (‖v ⬝ᵥ v‖ ^ 2) (complexNormSq (crossProduct u v)) (by positivity) (halfNormSqSubIMul_nonneg u) (by positivity)
    (halfNormSqAddIMul_nonneg u) (halfNormSqSubIMul_nonneg v) (by positivity) (halfNormSqAddIMul_nonneg v) (complexNormSq_nonneg e) (by positivity)
    (complexNormSq_eq_halfNormSqSubIMul_add u) (hc.trans (complexNormSq_eq_halfNormSqSubIMul_add v)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have a1 := sum_realCrossStar_mul_eq u u
    have a2 := sum_realCrossStar_mul_eq v v
    have a3 := sum_realCrossStar_mul_eq u v
    have a4 := complexNormSq_crossProduct u v
    rw [sq_norm_dotProduct_star_self] at a1 a2
    rw [huv, norm_zero] at a3
    rw [← hc] at a2 a4
    have a5 : halfNormSqSubIMul u - halfNormSqAddIMul u + halfNormSqSubIMul v - halfNormSqAddIMul v = realCrossStar u 0 + realCrossStar v 0 := by rw [realCrossStar_zero, realCrossStar_zero]; ring
    rw [a5]
    linear_combination a1 + a2 + 2 * a3 + 2 * a4
  · have := complexNormSq_mul_sq_norm_dotProduct_self_le u v huv
    rwa [← hc] at this
  · have := complexNormSq_mul_sq_norm_dotProduct_self_le v u hvu
    rwa [← hc, complexNormSq_crossProduct_comm] at this
  · have := four_mul_complexNormSq_le (crossProduct u v) (x 0 * x' 0)
    rwa [hβ] at this
  · have := sq_norm_dotProduct_le u e
    rwa [hue, sq_norm_dotProduct_isotropicVector, hβ] at this
  · have := sq_norm_dotProduct_le v e
    rwa [hve, sq_norm_dotProduct_isotropicVector, hβ, ← hc] at this
  · have h := sq_norm_zero_mul_le_of_dotProduct_eq_zero u v huv
    have b1 : halfNormSqSubIMul u * halfNormSqAddIMul v ≤ complexNormSq u * halfNormSqAddIMul v := mul_le_mul_of_nonneg_right
      (by linarith [complexNormSq_eq_halfNormSqSubIMul_add u, halfNormSqAddIMul_nonneg u, sq_nonneg ‖u 0‖]) (halfNormSqAddIMul_nonneg v)
    have b2 : halfNormSqSubIMul v * halfNormSqAddIMul u ≤ complexNormSq u * halfNormSqAddIMul u := mul_le_mul_of_nonneg_right
      (by linarith [complexNormSq_eq_halfNormSqSubIMul_add v, halfNormSqAddIMul_nonneg v, sq_nonneg ‖v 0‖]) (halfNormSqAddIMul_nonneg u)
    linarith
  · have := sq_norm_le_three_mul_complexNormSq_add u v (x 0 * x' 0)
    rwa [hβ] at this

instance instFactRankOneMomentMapExcessCoercive : Fact RankOneMomentMapExcessCoercive := ⟨rankOneMomentMapExcessCoercive⟩
end MonopoleEquations
