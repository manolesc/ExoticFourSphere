import MonopoleEquations.QuotientGluingModel.AreaCoordHomeomorph
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.FoldMapLocalBranches

variable (g : GluingData)

def foldPhaseFactor (σ Θ : ℝ) : ℂ := exp (-π * (g.twists.areaTwist (-g.areaCoord σ - g.twists.angularTwist Θ) - g.twists.areaTwist (g.areaCoord σ) : ℝ) * I)

lemma neg_one_zpow_neg (m : ℤ) : (-1 : ℂ) ^ (-m) = (-1) ^ m := by
  rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]

lemma neg_one_zpow_mul_self (m : ℤ) : (-1 : ℂ) ^ m * (-1) ^ m = 1 := by
  rw [← mul_zpow]; norm_num

lemma exp_neg_pi_mul_add_int_mul_I (A : ℝ) (m : ℤ) :
    exp (-π * ((A + m : ℝ) : ℂ) * I) = (-1 : ℂ) ^ m * exp (-π * (A : ℂ) * I) := by
  have : -(π : ℂ) * ((A + m : ℝ) : ℂ) * I = ((-m : ℤ) : ℂ) * (π * I) + -π * A * I := by
    push_cast; ring
  rw [this, exp_add, exp_int_mul, exp_pi_mul_I, neg_one_zpow_neg]

lemma norm_foldPhaseFactor (σ Θ : ℝ) : ‖foldPhaseFactor g σ Θ‖ = 1 := by
  unfold foldPhaseFactor
  rw [show -(π : ℂ) * ((g.twists.areaTwist (-g.areaCoord σ - g.twists.angularTwist Θ) - g.twists.areaTwist (g.areaCoord σ) : ℝ) : ℂ) * I =
    ((-π * (g.twists.areaTwist (-g.areaCoord σ - g.twists.angularTwist Θ) - g.twists.areaTwist (g.areaCoord σ)) : ℝ) : ℂ) * I by push_cast; ring]
  exact norm_exp_ofReal_mul_I _

lemma areaTwist_add_int (x : ℝ) (m : ℤ) : g.twists.areaTwist (x + m) = g.twists.areaTwist x + m := by
  refine Int.induction_on m (by simp) (fun i ih => ?_) (fun i ih => ?_)
  · push_cast at ih ⊢; rw [← add_assoc, g.twists.areaTwist_add_one, ih]; ring
  · push_cast at ih ⊢
    have := g.twists.areaTwist_add_one (x + (-(i : ℝ) - 1))
    rw [show x + (-(i : ℝ) - 1) + 1 = x + -(i : ℝ) by ring, ih] at this
    linarith

lemma angularTwist_add_int_mul_two_pi (θ : ℝ) (n : ℤ) : g.twists.angularTwist (θ + n * (2 * π)) = g.twists.angularTwist θ + n := by
  refine Int.induction_on n (by simp) (fun i ih => ?_) (fun i ih => ?_)
  · push_cast at ih ⊢
    rw [show θ + ((i : ℝ) + 1) * (2 * π) = θ + (i : ℝ) * (2 * π) + 2 * π by ring, g.twists.angularTwist_add_two_pi, ih]; ring
  · push_cast at ih ⊢
    have := g.twists.angularTwist_add_two_pi (θ + (-(i : ℝ) - 1) * (2 * π))
    rw [show θ + (-(i : ℝ) - 1) * (2 * π) + 2 * π = θ + -(i : ℝ) * (2 * π) by ring, ih] at this
    linarith

lemma foldPhaseFactor_div_conj_div_conj_of_areaCoord_eq (σ σ' Θ : ℝ) (j : ℤ) (h : g.areaCoord σ' = -g.areaCoord σ - g.twists.angularTwist Θ + j) (x : ℂ) :
    (-1) ^ j * foldPhaseFactor g σ' Θ / conj ((-1) ^ j * foldPhaseFactor g σ Θ / conj x) = x := by
  have hA : g.twists.areaTwist (-g.areaCoord σ' - g.twists.angularTwist Θ) - g.twists.areaTwist (g.areaCoord σ') =
      -(g.twists.areaTwist (-g.areaCoord σ - g.twists.angularTwist Θ) - g.twists.areaTwist (g.areaCoord σ)) + ((-2 * j : ℤ) : ℝ) := by
    have e1 : -g.areaCoord σ' - g.twists.angularTwist Θ = g.areaCoord σ + ((-j : ℤ) : ℝ) := by rw [h]; push_cast; ring
    have e2 : g.areaCoord σ' = (-g.areaCoord σ - g.twists.angularTwist Θ) + ((j : ℤ) : ℝ) := by rw [h]
    rw [e1, e2, areaTwist_add_int, areaTwist_add_int]; push_cast; ring
  have hE : foldPhaseFactor g σ' Θ = conj (foldPhaseFactor g σ Θ) := by
    unfold foldPhaseFactor
    rw [hA, exp_neg_pi_mul_add_int_mul_I, Even.neg_one_zpow ⟨-j, by ring⟩, one_mul, ← exp_conj]
    congr 1
    push_cast
    simp only [map_mul, map_neg, map_sub, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hne : (-1 : ℂ) ^ j * foldPhaseFactor g σ' Θ ≠ 0 :=
    mul_ne_zero (zpow_ne_zero _ (by norm_num)) (exp_ne_zero _)
  have hc : conj ((-1 : ℂ) ^ j * foldPhaseFactor g σ Θ / conj x) = (-1) ^ j * foldPhaseFactor g σ' Θ / x := by
    rw [map_div₀, map_mul, map_zpow₀, hE, Complex.conj_conj]; simp
  rw [hc, div_div_cancel₀ hne]

lemma norm_neg_one_zpow_mul_foldPhaseFactor_div_conj (j : ℤ) (σ Θ : ℝ) (x : ℂ) : ‖(-1 : ℂ) ^ j * foldPhaseFactor g σ Θ / conj x‖ = ‖x‖⁻¹ := by
  rw [norm_div, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, norm_foldPhaseFactor, Complex.norm_conj]
  simp

lemma logNorm_neg_one_zpow_mul_foldPhaseFactor_div_conj (j : ℤ) (σ Θ : ℝ) (x : ℂ) : logNorm ((-1 : ℂ) ^ j * foldPhaseFactor g σ Θ / conj x) = -logNorm x := by
  unfold logNorm; rw [norm_neg_one_zpow_mul_foldPhaseFactor_div_conj, Real.log_inv]

lemma scaledLogNorm_neg_one_zpow_mul_foldPhaseFactor_div_conj (j : ℤ) (σ Θ : ℝ) (x : ℂ) : g.scaledLogNorm ((-1 : ℂ) ^ j * foldPhaseFactor g σ Θ / conj x) = -g.scaledLogNorm x := by
  unfold GluingData.scaledLogNorm; rw [logNorm_neg_one_zpow_mul_foldPhaseFactor_div_conj]; ring

lemma horizontalDeckFoldRel_symm {p p' : ComplexTwoSpace} (h : g.HorizontalDeckFoldRel p p') : g.HorizontalDeckFoldRel p' p := by
  obtain ⟨s, s', θ, j, h1, h2, h3, h4⟩ := h
  refine ⟨s', s, θ, j, h2, h1, by rw [h3]; ring, ?_⟩
  rw [h4]; exact (foldPhaseFactor_div_conj_div_conj_of_areaCoord_eq g s s' θ j h3 p.1).symm

lemma scaledLogNorm_fst_eq_neg_of_horizontalDeckFoldRel {p p' : ComplexTwoSpace} (h : g.HorizontalDeckFoldRel p p') : g.scaledLogNorm p'.1 = -g.scaledLogNorm p.1 := by
  obtain ⟨s, s', θ, j, -, -, -, h4⟩ := h
  rw [h4]; exact scaledLogNorm_neg_one_zpow_mul_foldPhaseFactor_div_conj g j s θ p.1

lemma foldPhaseFactor_eq_of_areaCoord_eq_add_int (σ σ' Θ : ℝ) (m : ℤ) (h : g.areaCoord σ' = g.areaCoord σ + m) : foldPhaseFactor g σ' Θ = foldPhaseFactor g σ Θ := by
  unfold foldPhaseFactor
  have : g.twists.areaTwist (-g.areaCoord σ' - g.twists.angularTwist Θ) - g.twists.areaTwist (g.areaCoord σ') =
      (g.twists.areaTwist (-g.areaCoord σ - g.twists.angularTwist Θ) - g.twists.areaTwist (g.areaCoord σ)) + ((-2 * m : ℤ) : ℝ) := by
    rw [h, show -(g.areaCoord σ + m) - g.twists.angularTwist Θ = (-g.areaCoord σ - g.twists.angularTwist Θ) + ((-m : ℤ) : ℝ) by push_cast; ring,
      areaTwist_add_int, areaTwist_add_int]
    push_cast; ring
  rw [this, exp_neg_pi_mul_add_int_mul_I, Even.neg_one_zpow ⟨-m, by ring⟩, one_mul]

lemma foldPhaseFactor_of_angularTwist_eq_add_int (σ Θ Θ' : ℝ) (d : ℤ) (h : g.twists.angularTwist Θ' = g.twists.angularTwist Θ + d) :
    foldPhaseFactor g σ Θ' = (-1) ^ d * foldPhaseFactor g σ Θ := by
  unfold foldPhaseFactor
  have : g.twists.areaTwist (-g.areaCoord σ - g.twists.angularTwist Θ') - g.twists.areaTwist (g.areaCoord σ) =
      (g.twists.areaTwist (-g.areaCoord σ - g.twists.angularTwist Θ) - g.twists.areaTwist (g.areaCoord σ)) + ((-d : ℤ) : ℝ) := by
    rw [h, show -g.areaCoord σ - (g.twists.angularTwist Θ + d) = (-g.areaCoord σ - g.twists.angularTwist Θ) + ((-d : ℤ) : ℝ) by push_cast; ring,
      areaTwist_add_int]
    push_cast; ring
  rw [this, exp_neg_pi_mul_add_int_mul_I, neg_one_zpow_neg]

lemma areaCoord_sub_depth (σ : ℝ) : g.areaCoord (σ - g.depth) = g.areaCoord σ + ((-1 : ℤ) : ℝ) := by
  rw [← areaCoord_add_int_mul_depth]; congr 1; push_cast; ring

lemma expNegDepth_mul_exp (a b : ℝ) :
    (g.expNegDepth : ℂ) * exp (a + b * I) = exp (((a - g.depth : ℝ) : ℂ) + b * I) := by
  unfold GluingData.expNegDepth; rw [ofReal_exp, ← exp_add]; congr 1; push_cast; ring

lemma horizontalDeckFoldRel_horizontalDeckPeriodMap_left {p p' : ComplexTwoSpace} (h : g.HorizontalDeckFoldRel p p') : g.HorizontalDeckFoldRel (g.horizontalDeckPeriodMap p) p' := by
  obtain ⟨s, s', θ, j, h1, h2, h3, h4⟩ := h
  have h4' : p'.1 = (-1) ^ j * foldPhaseFactor g s θ / conj p.1 := h4
  refine ⟨s - g.depth, s', θ, j - 1, ?_, h2, ?_, ?_⟩
  · show (g.expNegDepth : ℂ) * p.2 = _
    rw [h1, expNegDepth_mul_exp]
  · rw [areaCoord_sub_depth]; push_cast; linarith
  · show p'.1 = (-1) ^ (j - 1) * foldPhaseFactor g (s - g.depth) θ / conj (-p.1)
    rw [foldPhaseFactor_eq_of_areaCoord_eq_add_int g s (s - g.depth) θ (-1) (areaCoord_sub_depth g s), h4', zpow_sub_one₀ (by norm_num),
      map_neg, inv_neg, inv_one, mul_neg_one, neg_mul, neg_div_neg_eq]

lemma horizontalDeckFoldRel_horizontalDeckPeriodMap_right {p p' : ComplexTwoSpace} (h : g.HorizontalDeckFoldRel p p') : g.HorizontalDeckFoldRel p (g.horizontalDeckPeriodMap p') := by
  obtain ⟨s, s', θ, j, h1, h2, h3, h4⟩ := h
  have h4' : p'.1 = (-1) ^ j * foldPhaseFactor g s θ / conj p.1 := h4
  refine ⟨s, s' - g.depth, θ, j - 1, h1, ?_, ?_, ?_⟩
  · show (g.expNegDepth : ℂ) * p'.2 = _
    rw [h2, expNegDepth_mul_exp]
  · rw [areaCoord_sub_depth, h3]; push_cast; ring
  · show -p'.1 = (-1) ^ (j - 1) * foldPhaseFactor g s θ / conj p.1
    rw [h4', zpow_sub_one₀ (by norm_num), inv_neg, inv_one, mul_neg_one, neg_mul, neg_div]

end MonopoleEquations.FoldMapLocalBranches
