import MonopoleEquations.CuspNeckDensities.InitialDensityNeckProfile
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient MonopoleEquations.BubbleGluing MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.PotentialSmoothness
noncomputable section
namespace MonopoleEquations.PeriodicInitialDensity

lemma hasDerivAt_localCoordAtOne_exp {V : ℂ} (h : exp V + 1 ≠ 0) :
    HasDerivAt (fun y => localCoordAtOne (exp y)) (4 / (exp V + 1) ^ 2 * exp V) V :=
  (hasDerivAt_localCoordAtOne h).comp V (Complex.hasDerivAt_exp V)

lemma hasDerivAt_twistCoordOfLog (l : ℝ) {V : ℂ} (h : exp V + 1 ≠ 0) (h1 : 2 * ((Real.exp (2 * l) : ℂ) * localCoordAtOne (exp V)) + 1 ≠ 0) :
    HasDerivAt (twistCoordOfLog l) (4 / (2 * ((Real.exp (2 * l) : ℂ) * localCoordAtOne (exp V)) + 1) ^ 2 *
      ((Real.exp (2 * l) : ℂ) * (4 / (exp V + 1) ^ 2 * exp V))) V :=
  (hasDerivAt_twistCoordinate h1).comp V ((hasDerivAt_localCoordAtOne_exp h).const_mul _)

lemma twistCoordinate_add_one {η : ℂ} (h1 : 2 * η + 1 ≠ 0) : twistCoordinate η + 1 = 4 * η / (2 * η + 1) := by
  simp only [twistCoordinate]; field_simp; ring

lemma abs_logNorm_twistCoordinate_le_one {η : ℂ} (h : 3 ≤ ‖η‖) : |logNorm (twistCoordinate η)| ≤ 1 := by
  have e1 : ‖2 * η + 1‖ ≤ 2 * ‖η‖ + 1 := by
    calc ‖2 * η + 1‖ ≤ ‖2 * η‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ = 2 * ‖η‖ + 1 := by simp
  have e2 : 2 * ‖η‖ - 1 ≤ ‖2 * η + 1‖ := by
    have := norm_sub_le (2 * η + 1) (1 : ℂ)
    rw [show 2 * η + 1 - 1 = 2 * η by ring] at this; simp at this; linarith
  have e3 : ‖2 * η - 1‖ ≤ 2 * ‖η‖ + 1 := by
    calc ‖2 * η - 1‖ ≤ ‖2 * η‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 * ‖η‖ + 1 := by simp
  have e4 : 2 * ‖η‖ - 1 ≤ ‖2 * η - 1‖ := by
    have := norm_add_le (2 * η - 1) (1 : ℂ)
    rw [show 2 * η - 1 + 1 = 2 * η by ring] at this; simp at this; linarith
  have p1 : 0 < ‖2 * η + 1‖ := by linarith
  have p2 : 0 < ‖2 * η - 1‖ := by linarith
  simp only [logNorm, twistCoordinate, norm_div]
  rw [Real.log_div p2.ne' p1.ne', abs_le]
  have l1 : Real.log ‖2 * η - 1‖ - Real.log ‖2 * η + 1‖ ≤ ‖2 * η - 1‖ / ‖2 * η + 1‖ - 1 := by
    rw [← Real.log_div p2.ne' p1.ne']; exact Real.log_le_sub_one_of_pos (div_pos p2 p1)
  have l2 : Real.log ‖2 * η + 1‖ - Real.log ‖2 * η - 1‖ ≤ ‖2 * η + 1‖ / ‖2 * η - 1‖ - 1 := by
    rw [← Real.log_div p1.ne' p2.ne']; exact Real.log_le_sub_one_of_pos (div_pos p1 p2)
  have r1 : ‖2 * η - 1‖ / ‖2 * η + 1‖ ≤ 2 := by rw [div_le_iff₀ p1]; linarith
  have r2 : ‖2 * η + 1‖ / ‖2 * η - 1‖ ≤ 2 := by rw [div_le_iff₀ p2]; linarith
  constructor <;> linarith

lemma logNorm_exp_mul (l : ℝ) {z : ℂ} (hz : z ≠ 0) : logNorm ((Real.exp (2 * l) : ℂ) * z) = 2 * l + logNorm z := by
  rw [logNorm_mul (by exact_mod_cast (Real.exp_pos _).ne') hz, logNorm_ofReal (Real.exp_pos _), Real.log_exp]

lemma basePotential_horizontalDeck_exp_add_re_eq_near_bubble {c : ConstantChoice} (hc : AdmissibleConstants c) (t : ℝ) {V : ℂ} (he : exp V + 1 ≠ 0) (hζ : localCoordAtOne (exp V) ≠ 0)
    (hre : |V.re| ≤ 1) (hL : c.terminalDepth + 1 ≤ -logNorm (localCoordAtOne (exp V))) :
    c.basePotential t .horizontalDeck (exp V) + 2 * V.re = selfInteractionTerm c.lengthOffset t (-logNorm (localCoordAtOne (exp V))) + farInteractionTerm c.lengthOffset t (-logNorm (localCoordAtOne (exp V))) +
      2 * logNorm (deriv (fun y => localCoordAtOne (exp y)) V / localCoordAtOne (exp V)) := by
  have hD : isVertical .horizontalDeck = false := rfl
  have hs3 : 0 < c.terminalDepth := by linarith [hc.twenty_le_initialDepth, hc.initialDepth_add_two_le_terminalDepth]
  have hA : c.lengthOffset ≠ 0 := by linarith [hc.one_le_lengthOffset]
  have hlg : logNorm (exp V) = V.re := logNorm_exp V
  have e2 : c.neighbourDepth .horizontalDeck 2 (exp V) = -logNorm (localCoordAtOne (exp V)) := by rw [neighbourDepth_two_of_not_isVertical hD]; exact smoothRamp_eq_self_of_add_one_le (by linarith [hc.initialDepth_add_two_le_terminalDepth])
  have e0 : c.neighbourDepth .horizontalDeck 0 (exp V) = 0 := by
    rw [neighbourDepth_zero_of_not_isVertical hD, hlg]; exact smoothRamp_of_le (by linarith [hc.twenty_le_initialDepth, (abs_le.1 hre).1])
  have e1 : c.neighbourDepth .horizontalDeck 1 (exp V) = 0 := by
    rw [neighbourDepth_one_of_not_isVertical hD, hlg]; exact smoothRamp_of_le (by linarith [hc.twenty_le_initialDepth, (abs_le.1 hre).2])
  rw [basePotential_eq_of_single_active_end c hs3 hA t .horizontalDeck (exp V) 2 (by rw [e2]; linarith) (by
      intro j' hj'; fin_cases j'
      · exact e0
      · exact e1
      · exact absurd rfl hj'), pantsLogDensity_sub_pantsEndLogDensity_two hD he, e2, (hasDerivAt_localCoordAtOne_exp he).deriv]
  have ha : (4 : ℂ) / (exp V + 1) ^ 2 / localCoordAtOne (exp V) ≠ 0 := div_ne_zero (div_ne_zero (by norm_num) (pow_ne_zero _ he)) hζ
  rw [show (4 : ℂ) / (exp V + 1) ^ 2 * exp V / localCoordAtOne (exp V) = 4 / (exp V + 1) ^ 2 / localCoordAtOne (exp V) * exp V by ring,
    logNorm_mul ha (Complex.exp_ne_zero V), hlg]
  simp [cornerInTriangle]; ring

lemma basePotentialNeck_twistCoordOfLog_eq_neckProfile {c : ConstantChoice} (hc : AdmissibleConstants c) (t t' l : ℝ) {V : ℂ} (he : exp V + 1 ≠ 0) (hζ : localCoordAtOne (exp V) ≠ 0)
    (h1 : 2 * ((Real.exp (2 * l) : ℂ) * localCoordAtOne (exp V)) + 1 ≠ 0)
    (hsm : |logNorm (twistCoordOfLog l V)| ≤ 2) (hM : c.terminalDepth + 1 ≤ 2 * l + logNorm (localCoordAtOne (exp V))) :
    basePotentialNeck c t t' (conj (twistCoordOfLog l V)) + 2 * logNorm (deriv (twistCoordOfLog l) V) =
      selfInteractionTerm c.lengthOffset t' (2 * l + logNorm (localCoordAtOne (exp V))) + farInteractionTerm c.lengthOffset t' (2 * l + logNorm (localCoordAtOne (exp V))) +
      2 * logNorm (deriv (fun y => localCoordAtOne (exp y)) V / localCoordAtOne (exp V)) := by
  rw [(hasDerivAt_twistCoordOfLog l he h1).deriv, (hasDerivAt_localCoordAtOne_exp he).deriv]
  have hv : twistCoordOfLog l V = twistCoordinate ((Real.exp (2 * l) : ℂ) * localCoordAtOne (exp V)) := rfl
  rw [hv] at hsm ⊢
  set E : ℂ := (Real.exp (2 * l) : ℂ) with hEdef
  set z := localCoordAtOne (exp V) with hz
  set η := E * z with hηdef
  have hE : E ≠ 0 := by rw [hEdef]; exact_mod_cast (Real.exp_pos _).ne'
  have hη : η ≠ 0 := mul_ne_zero hE hζ
  have hD : isVertical .horizontalNeg = false := rfl
  have hs3 : 0 < c.terminalDepth := by linarith [hc.twenty_le_initialDepth, hc.initialDepth_add_two_le_terminalDepth]
  have hA : c.lengthOffset ≠ 0 := by linarith [hc.one_le_lengthOffset]
  have hv1 : twistCoordinate η + 1 ≠ 0 := by rw [twistCoordinate_add_one h1]; exact div_ne_zero (mul_ne_zero (by norm_num) hη) h1
  have hv1' : conj (twistCoordinate η) + 1 ≠ 0 := by
    intro h; apply hv1; have := congrArg conj h; simpa using this
  have hXv : localCoordAtOne (twistCoordinate η) = -1 / η := localCoordAtOne_twistCoordinate hη h1
  have hlgz : logNorm η = 2 * l + logNorm z := by rw [hηdef, hEdef]; exact logNorm_exp_mul l hζ
  have hlgX : logNorm (localCoordAtOne (conj (twistCoordinate η))) = -(2 * l + logNorm z) := by
    rw [localCoordAtOne_conj, logNorm_conj, hXv, neg_div, logNorm_neg, one_div, logNorm_inv, hlgz]
  have e2 : c.neighbourDepth .horizontalNeg 2 (conj (twistCoordinate η)) = 2 * l + logNorm z := by
    rw [neighbourDepth_two_of_not_isVertical hD, hlgX, neg_neg]; exact smoothRamp_eq_self_of_add_one_le (by linarith [hc.initialDepth_add_two_le_terminalDepth])
  have e0 : c.neighbourDepth .horizontalNeg 0 (conj (twistCoordinate η)) = 0 := by
    rw [neighbourDepth_zero_of_not_isVertical hD, logNorm_conj]; exact smoothRamp_of_le (by linarith [hc.twenty_le_initialDepth, (abs_le.1 hsm).1])
  have e1 : c.neighbourDepth .horizontalNeg 1 (conj (twistCoordinate η)) = 0 := by
    rw [neighbourDepth_one_of_not_isVertical hD, logNorm_conj]; exact smoothRamp_of_le (by linarith [hc.twenty_le_initialDepth, (abs_le.1 hsm).2])
  unfold basePotentialNeck
  rw [basePotential_eq_of_single_active_end c hs3 hA t .horizontalNeg (conj (twistCoordinate η)) 2 (by rw [e2]; linarith) (by
      intro j' hj'; fin_cases j'
      · exact e0
      · exact e1
      · exact absurd rfl hj'), pantsLogDensity_sub_pantsEndLogDensity_two hD hv1', e2]
  have hc1 : (4 : ℂ) / (conj (twistCoordinate η) + 1) ^ 2 / localCoordAtOne (conj (twistCoordinate η)) = conj (4 / (twistCoordinate η + 1) ^ 2 / localCoordAtOne (twistCoordinate η)) := by
    rw [localCoordAtOne_conj]; simp [map_div₀, map_pow, map_add, map_one, map_ofNat]
  have ha : (4 : ℂ) / (twistCoordinate η + 1) ^ 2 / localCoordAtOne (twistCoordinate η) ≠ 0 := by
    rw [hXv]; exact div_ne_zero (div_ne_zero (by norm_num) (pow_ne_zero _ hv1)) (div_ne_zero (by norm_num) hη)
  have hb : (4 : ℂ) / (2 * η + 1) ^ 2 * (E * (4 / (exp V + 1) ^ 2 * exp V)) ≠ 0 :=
    mul_ne_zero (div_ne_zero (by norm_num) (pow_ne_zero _ h1))
      (mul_ne_zero hE (mul_ne_zero (div_ne_zero (by norm_num) (pow_ne_zero _ he)) (Complex.exp_ne_zero V)))
  have hab : (4 : ℂ) / (twistCoordinate η + 1) ^ 2 / localCoordAtOne (twistCoordinate η) * (4 / (2 * η + 1) ^ 2 * (E * (4 / (exp V + 1) ^ 2 * exp V))) =
      -(4 / (exp V + 1) ^ 2 * exp V / z) := by
    rw [hXv, twistCoordinate_add_one h1, hηdef]
    have hz0 : z ≠ 0 := hζ
    have h1' : 2 * (E * z) + 1 ≠ 0 := h1
    have h1'' : 1 + E * z * 2 ≠ 0 := by rw [show 1 + E * z * 2 = 2 * (E * z) + 1 by ring]; exact h1
    have k : E * z * (1 + E * z * 2)⁻¹ * 2 + (1 + E * z * 2)⁻¹ = 1 := by field_simp; ring
    field_simp; ring_nf; linear_combination (-1 : ℂ) * k
  have key : logNorm ((4 : ℂ) / (conj (twistCoordinate η) + 1) ^ 2 / localCoordAtOne (conj (twistCoordinate η))) +
      logNorm (4 / (2 * η + 1) ^ 2 * (E * (4 / (exp V + 1) ^ 2 * exp V))) = logNorm (4 / (exp V + 1) ^ 2 * exp V / z) := by
    rw [hc1, logNorm_conj, ← logNorm_mul ha hb, hab, logNorm_neg]
  have htri : cornerInTriangle .horizontalNeg 2 = false := rfl
  simp only [htri, Bool.false_eq_true, ↓reduceIte]
  linear_combination 2 * key

end MonopoleEquations.PeriodicInitialDensity
