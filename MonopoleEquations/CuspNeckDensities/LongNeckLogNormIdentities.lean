import MonopoleEquations.CuspNeckDensities.ParametrizedBaseCharts
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.LongNeckCharts
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing


theorem logNorm_mul_exp {ζ : ℂ} (hζ : ζ ≠ 0) (w : ℂ) : logNorm (ζ * exp w) = logNorm ζ + w.re := by
  simp only [logNorm, norm_mul, Complex.norm_exp]
  rw [Real.log_mul (norm_ne_zero_iff.mpr hζ) (Real.exp_pos _).ne', Real.log_exp]

theorem norm_eq_exp_logNorm {ζ : ℂ} (hζ : ζ ≠ 0) : ‖ζ‖ = Real.exp (logNorm ζ) :=
  (Real.exp_log (norm_pos_iff.mpr hζ)).symm

theorem unitVector_neg (z : ℂ) : unitVector (-z) = -unitVector z := by simp [unitVector, neg_div]

theorem unitVector_mul_exp (ζ w : ℂ) : unitVector (ζ * exp w) = unitVector ζ * exp (w.im * I) := by
  simp only [unitVector, norm_mul, Complex.norm_exp, Complex.ofReal_mul, Complex.ofReal_exp]
  have h : exp w = exp (w.re : ℂ) * exp (w.im * I) := by
    rw [← Complex.exp_add, Complex.re_add_im]
  rw [h]
  have h2 : exp (w.re : ℂ) ≠ 0 := Complex.exp_ne_zero _
  by_cases hz : (‖ζ‖ : ℂ) = 0
  · simp [hz]
  · field_simp

theorem unitVector_ofReal_mul_of_pos {a : ℝ} (ha : 0 < a) (z : ℂ) : unitVector ((a : ℂ) * z) = unitVector z := by
  simp only [unitVector, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha, Complex.ofReal_mul]
  have : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  rw [mul_div_mul_left _ _ this]

theorem unitVector_conj (z : ℂ) : unitVector (conj z) = conj (unitVector z) := by
  simp [unitVector, map_div₀]

theorem unitVector_inv (z : ℂ) : unitVector z⁻¹ = conj (unitVector z) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [unitVector]
  have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  simp only [unitVector, norm_inv, Complex.ofReal_inv, map_div₀, Complex.conj_ofReal]
  have h : z * conj z = (‖z‖ : ℂ) ^ 2 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
  field_simp
  rw [← h]

section
variable {η : ℂ} (h : 101 ≤ ‖η‖)
include h

theorem norm_two_mul_sub_one_bounds : 201 ≤ ‖2 * η - 1‖ ∧ ‖2 * η - 1‖ ≤ 2 * ‖η‖ + 1 := by
  have h1 : ‖2 * η‖ = 2 * ‖η‖ := by simp
  have h2 := norm_sub_norm_le (2 * η) 1
  have h3 := norm_sub_le (2 * η) 1
  simp only [norm_one] at h2 h3
  constructor <;> linarith

theorem norm_two_mul_add_one_bounds : 201 ≤ ‖2 * η + 1‖ ∧ ‖2 * η + 1‖ ≤ 2 * ‖η‖ + 1 ∧ 2 * ‖η‖ - 1 ≤ ‖2 * η + 1‖ := by
  have h1 : ‖2 * η‖ = 2 * ‖η‖ := by simp
  have h2 := norm_sub_norm_le (2 * η) (-1)
  have h3 := norm_add_le (2 * η) 1
  simp only [norm_one, norm_neg, sub_neg_eq_add] at h2 h3
  refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem twistCoordinate_ne_zero : 2 * η + 1 ≠ 0 ∧ 2 * η - 1 ≠ 0 ∧ η ≠ 0 ∧ twistCoordinate η ≠ 0 := by
  have a := (norm_two_mul_add_one_bounds h).1
  have b := (norm_two_mul_sub_one_bounds h).1
  have h1 : 2 * η + 1 ≠ 0 := by intro e; rw [e] at a; simp at a; linarith
  have h2 : 2 * η - 1 ≠ 0 := by intro e; rw [e] at b; simp at b; linarith
  have h3 : η ≠ 0 := by intro e; rw [e] at h; simp at h; linarith
  exact ⟨h1, h2, h3, div_ne_zero h2 h1⟩

theorem abs_logNorm_twistCoordinate_le_one : |logNorm (twistCoordinate η)| ≤ 1 := by
  have a := norm_two_mul_add_one_bounds h
  have b := norm_two_mul_sub_one_bounds h
  have b' : 2 * ‖η‖ - 1 ≤ ‖2 * η - 1‖ := by
    have h1 : ‖2 * η‖ = 2 * ‖η‖ := by simp
    have h2 := norm_sub_norm_le (2 * η) 1
    simp only [norm_one] at h2; linarith
  have pa : 0 < ‖2 * η + 1‖ := by linarith [a.1]
  have pb : 0 < ‖2 * η - 1‖ := by linarith [b.1]
  have hv : ‖twistCoordinate η‖ = ‖2 * η - 1‖ / ‖2 * η + 1‖ := by simp [twistCoordinate]
  have pv : 0 < ‖twistCoordinate η‖ := by rw [hv]; positivity
  have u1 : ‖twistCoordinate η‖ ≤ 2 := by rw [hv, div_le_iff₀ pa]; linarith [a.2.2, b.2]
  have u2 : ‖twistCoordinate η‖⁻¹ ≤ 2 := by rw [hv, inv_div, div_le_iff₀ pb]; linarith [a.2.1]
  rw [abs_le, logNorm]
  constructor
  · have := Real.log_le_sub_one_of_pos (inv_pos.mpr pv)
    rw [Real.log_inv] at this; linarith
  · have := Real.log_le_sub_one_of_pos pv; linarith

theorem cutoffOneSub_inv_conj_twistCoordinate : cutoffOneSubAtThreePoints (conj (twistCoordinate η))⁻¹ = -conj η⁻¹ := by
  obtain ⟨h1, h2, h3, h4⟩ := twistCoordinate_ne_zero h
  have c1 : conj (2 * η + 1) ≠ 0 := (map_ne_zero _).mpr h1
  have c2 : conj (2 * η - 1) ≠ 0 := (map_ne_zero _).mpr h2
  have c3 : conj η ≠ 0 := (map_ne_zero _).mpr h3
  have hw : (conj (twistCoordinate η))⁻¹ = conj (2 * η + 1) / conj (2 * η - 1) := by
    simp only [twistCoordinate, map_div₀, inv_div]
  have hn : ‖(conj (twistCoordinate η))⁻¹‖ = ‖2 * η + 1‖ / ‖2 * η - 1‖ := by
    rw [hw, norm_div, Complex.norm_conj, Complex.norm_conj]
  have a := norm_two_mul_add_one_bounds h
  have b := norm_two_mul_sub_one_bounds h
  have b' : 2 * ‖η‖ - 1 ≤ ‖2 * η - 1‖ := by
    have h1 : ‖2 * η‖ = 2 * ‖η‖ := by simp
    have h2 := norm_sub_norm_le (2 * η) 1
    simp only [norm_one] at h2; linarith
  have pb : 0 < ‖2 * η - 1‖ := by linarith [b.1]
  have n1 : ‖(conj (twistCoordinate η))⁻¹‖ ≤ 2 := by rw [hn, div_le_iff₀ pb]; linarith [a.2.1]
  have n2 : 1 / 2 ≤ ‖(conj (twistCoordinate η))⁻¹‖ := by rw [hn, le_div_iff₀ pb]; linarith [a.2.2, b.2]
  have hd : (conj (twistCoordinate η))⁻¹ - 1 = 2 / conj (2 * η - 1) := by
    rw [hw]; field_simp; simp only [map_add, map_sub, map_mul, map_one]; ring
  have n3 : ‖(conj (twistCoordinate η))⁻¹ - 1‖ ≤ 1 / 100 := by
    rw [hd, norm_div, Complex.norm_conj, div_le_iff₀ pb]; simp; linarith [b.1]
  set w := (conj (twistCoordinate η))⁻¹ with hwdef
  have k1 : smoothCutoff (1 / (cutoffRadius ^ 2 * normSq w)) = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    have : normSq w ≤ 4 := by rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg w]
    have p : 0 < normSq w := by rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg w]
    have : 2 ≤ 1 / (cutoffRadius ^ 2 * normSq w) := by
      rw [le_div_iff₀ (by unfold cutoffRadius; positivity)]; unfold cutoffRadius; nlinarith
    linarith
  have k2 : smoothCutoff (normSq w / cutoffRadius ^ 2) = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    have p : 1 / 4 ≤ normSq w := by rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg w]
    have : 2 ≤ normSq w / cutoffRadius ^ 2 := by
      rw [le_div_iff₀ (by unfold cutoffRadius; positivity)]; unfold cutoffRadius; nlinarith
    linarith
  have k3 : smoothCutoff (normSq (w - 1) / cutoffRadius ^ 2) = 1 := by
    apply Real.smoothTransition.one_of_one_le
    have p : normSq (w - 1) ≤ (1 / 100) ^ 2 := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg (w - 1)]
    have : normSq (w - 1) / cutoffRadius ^ 2 ≤ 1 := by
      rw [div_le_iff₀ (by unfold cutoffRadius; positivity)]; unfold cutoffRadius; nlinarith
    linarith
  simp only [cutoffOneSubAtThreePoints, k1, k2, k3]
  rw [hw]
  simp only [map_add, map_sub, map_mul, map_one, map_inv₀, Complex.ofReal_one, sub_zero, one_mul] at c1 c2 ⊢
  have c4 : (conj (2 : ℂ)) = 2 := Complex.conj_ofNat 2
  rw [c4] at c1 c2 ⊢
  field_simp
  ring_nf
  rw [mul_inv_cancel₀ c3]
end

theorem exp_neg_le_of_le {x : ℝ} (hx : 31 ≤ x) : Real.exp (-x) ≤ 1 / 10000 := by
  have h1 : 100 ≤ Real.exp (x / 2) := by
    have := Real.quadratic_le_exp_of_nonneg (x := x / 2) (by linarith)
    nlinarith
  have h2 : Real.exp x = Real.exp (x / 2) * Real.exp (x / 2) := by rw [← Real.exp_add]; ring_nf
  rw [Real.exp_neg, h2, inv_eq_one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  nlinarith

end MonopoleEquations.LongNeckCharts
