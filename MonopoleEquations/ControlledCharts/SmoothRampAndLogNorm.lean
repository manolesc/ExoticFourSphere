import MonopoleEquations.ControlledCharts.TubeDepthEstimates
open scoped Topology Real ComplexConjugate
open Set Metric Filter FourManifoldQuotient MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.GluingDepthEstimates

lemma smoothStep_eq_zero_of_nonpos {x : ℝ} (h : x ≤ 0) : smoothStep x = 0 := Real.smoothTransition.zero_of_nonpos h
lemma smoothStep_eq_one_of_one_le {x : ℝ} (h : 1 ≤ x) : smoothStep x = 1 := Real.smoothTransition.one_of_one_le h
lemma smoothRamp_eq_zero_of_le {a s : ℝ} (h : s ≤ a) : smoothRamp a s = 0 := by simp [smoothRamp, smoothStep_eq_zero_of_nonpos (by linarith : s - a ≤ 0)]
lemma smoothRamp_eq_self_of_add_one_le {a s : ℝ} (h : a + 1 ≤ s) : smoothRamp a s = s := by simp [smoothRamp, smoothStep_eq_one_of_one_le (by linarith : 1 ≤ s - a)]
lemma smoothRamp_nonneg {a s : ℝ} (ha : 0 ≤ a) : 0 ≤ smoothRamp a s := by
  rcases le_or_gt s a with h | h
  · rw [smoothRamp_eq_zero_of_le h]
  · exact mul_nonneg (by linarith) (Real.smoothTransition.nonneg _)
lemma add_one_le_and_smoothRamp_eq_of_lt {a s : ℝ} (ha : 0 ≤ a) (h : a + 1 < smoothRamp a s) : a + 1 ≤ s ∧ smoothRamp a s = s := by
  rcases le_or_gt (a + 1) s with h1 | h1
  · exact ⟨h1, smoothRamp_eq_self_of_add_one_le h1⟩
  · exfalso
    rcases le_or_gt s a with h2 | h2
    · rw [smoothRamp_eq_zero_of_le h2] at h; linarith
    · have : smoothRamp a s ≤ s := by
        unfold smoothRamp
        calc s * smoothStep (s - a) ≤ s * 1 :=
              mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one _) (by linarith)
          _ = s := mul_one s
      linarith
lemma lt_of_smoothRamp_ne_zero {a s : ℝ} (h : smoothRamp a s ≠ 0) : a < s := by
  by_contra h'
  exact h (smoothRamp_eq_zero_of_le (not_lt.1 h'))

lemma logNorm_mul {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) : logNorm (a * b) = logNorm a + logNorm b := by
  unfold logNorm; rw [norm_mul, Real.log_mul (norm_ne_zero_iff.2 ha) (norm_ne_zero_iff.2 hb)]
lemma logNorm_div {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) : logNorm (a / b) = logNorm a - logNorm b := by
  unfold logNorm; rw [norm_div, Real.log_div (norm_ne_zero_iff.2 ha) (norm_ne_zero_iff.2 hb)]
lemma logNorm_neg (a : ℂ) : logNorm (-a) = logNorm a := by unfold logNorm; rw [norm_neg]
lemma logNorm_conj (a : ℂ) : logNorm (conj a) = logNorm a := by simp [logNorm]
lemma logNorm_pow (a : ℂ) (n : ℕ) : logNorm (a ^ n) = n * logNorm a := by unfold logNorm; rw [norm_pow, Real.log_pow]
lemma logNorm_ofReal_exp (x : ℝ) : logNorm ((Real.exp x : ℝ) : ℂ) = x := by
  unfold logNorm; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos x), Real.log_exp]
lemma logNorm_zero : logNorm 0 = 0 := by simp [logNorm]
lemma logNorm_expNegDepth (g : GluingData) : logNorm (g.expNegDepth : ℂ) = -g.depth := by unfold GluingData.expNegDepth; rw [logNorm_ofReal_exp]
lemma logNorm_expNegTwoThirdsDepth (g : GluingData) : logNorm (g.expNegTwoThirdsDepth : ℂ) = -2 * g.depth / 3 := by unfold GluingData.expNegTwoThirdsDepth; rw [logNorm_ofReal_exp]
lemma expNegDepth_ne_zero (g : GluingData) : (g.expNegDepth : ℂ) ≠ 0 := by unfold GluingData.expNegDepth; exact_mod_cast (Real.exp_pos _).ne'
lemma expNegTwoThirdsDepth_ne_zero (g : GluingData) : (g.expNegTwoThirdsDepth : ℂ) ≠ 0 := by unfold GluingData.expNegTwoThirdsDepth; exact_mod_cast (Real.exp_pos _).ne'

lemma abs_sub_le_of_abs_log_sub_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : |Real.log b - Real.log a| ≤ 1 / 10 ^ 5) :
    |b - a| ≤ 2 * a / 10 ^ 5 := by
  have h1 : |Real.log b - Real.log a| ≤ 1 := le_trans h (by norm_num)
  have h2 := Real.abs_exp_sub_one_le h1
  rw [Real.exp_sub, Real.exp_log ha, Real.exp_log hb] at h2
  have h3 : |b / a - 1| ≤ 2 / 10 ^ 5 := by linarith
  have : b - a = a * (b / a - 1) := by field_simp
  rw [this, abs_mul, abs_of_pos ha]
  calc a * |b / a - 1| ≤ a * (2 / 10 ^ 5) := mul_le_mul_of_nonneg_left h3 ha.le
    _ = 2 * a / 10 ^ 5 := by ring

lemma sum_ite_cornerInTriangle_le (D : TubeFace) (b : Fin 3 → ℝ) (β : ℝ) (h0 : ∀ j, 0 ≤ b j) (hβ : ∀ j, b j ≤ β)
    (h1 : ∀ j j', j ≠ j' → b j ≠ 0 → b j' = 0) : (∑ j, if cornerInTriangle D j then b j else 0) ≤ β := by
  have hle : (∑ j, if cornerInTriangle D j then b j else 0) ≤ ∑ j, b j :=
    Finset.sum_le_sum fun j _ => by split_ifs <;> simp [h0 j]
  have hs : ∑ j, b j ≤ β := by
    rw [Fin.sum_univ_three]
    by_cases e0 : b 0 = 0
    · by_cases e1 : b 1 = 0
      · rw [e0, e1]; linarith [hβ 2]
      · rw [e0, h1 1 2 (by decide) e1]; linarith [hβ 1]
    · rw [h1 0 1 (by decide) e0, h1 0 2 (by decide) e0]; linarith [hβ 0]
  linarith

lemma sub_le_heightOverBoundary_of_abs_sub_le (L : ℝ) (D : TubeFace) {a a0 e : ℝ} {b b0 : Fin 3 → ℝ} (he : 0 ≤ e) (ha : a ≤ a0 + e)
    (hb : ∀ j, |b j - b0 j| ≤ e) : heightOverBoundary L D a0 b0 - 3 * e ≤ heightOverBoundary L D a b := by
  have h0 := abs_le.1 (hb 0); have h1 := abs_le.1 (hb 1); have h2 := abs_le.1 (hb 2)
  cases D <;> simp [heightOverBoundary, cornerInTriangle, faceMultiplicity, isVertical, Fin.sum_univ_three] <;>
    linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]

lemma div_four_le_heightOverBoundary (L : ℝ) (D : TubeFace) {a α β : ℝ} {b : Fin 3 → ℝ} (hα : 0 ≤ α) (hαL : α ≤ L)
    (hβ : β ≤ 2 * L) (hαβ : 2 * α + β ≤ 2 * L) (ha : a ≤ α) (hb0 : ∀ j, 0 ≤ b j) (hbβ : ∀ j, b j ≤ β)
    (hsum : (∑ j, if cornerInTriangle D j then b j else 0) ≤ β) : (2 * L - 2 * α - β) / 4 ≤ heightOverBoundary L D a b := by
  have := hb0 0; have := hb0 1; have := hb0 2; have := hbβ 2
  cases D <;> simp [heightOverBoundary, cornerInTriangle, faceMultiplicity, isVertical, Fin.sum_univ_three] at hsum ⊢ <;> linarith

lemma scaledLogNormRadius_le_iff (g : GluingData) (κ : ComplexTwoSpace) (t : ℝ) : g.scaledLogNormRadius κ ≤ t ↔ |g.scaledLogNorm κ.1| ≤ t ∧ |g.scaledLogNorm κ.2| ≤ t := by
  simp [GluingData.scaledLogNormRadius, Prod.norm_def, Real.norm_eq_abs]
lemma scaledLogNormRadius_lt_iff (g : GluingData) (κ : ComplexTwoSpace) (t : ℝ) : g.scaledLogNormRadius κ < t ↔ |g.scaledLogNorm κ.1| < t ∧ |g.scaledLogNorm κ.2| < t := by
  simp [GluingData.scaledLogNormRadius, Prod.norm_def, Real.norm_eq_abs]
lemma abs_scaledLogNorm_le_iff (g : GluingData) (hL : 0 < g.depth) (z : ℂ) (t : ℝ) : |g.scaledLogNorm z| ≤ t ↔ |logNorm z| ≤ t * (g.depth / 1000) := by
  unfold GluingData.scaledLogNorm GluingData.heightUnit; rw [abs_div, abs_of_pos (show (0:ℝ) < g.depth / 1000 by positivity), div_le_iff₀ (by positivity)]
lemma abs_scaledLogNorm_lt_iff (g : GluingData) (hL : 0 < g.depth) (z : ℂ) (t : ℝ) : |g.scaledLogNorm z| < t ↔ |logNorm z| < t * (g.depth / 1000) := by
  unfold GluingData.scaledLogNorm GluingData.heightUnit; rw [abs_div, abs_of_pos (show (0:ℝ) < g.depth / 1000 by positivity), div_lt_iff₀ (by positivity)]
lemma neg_one_lt_scaledLogNorm_iff (g : GluingData) (hL : 0 < g.depth) (z : ℂ) : -1 < g.scaledLogNorm z ↔ -(g.depth / 1000) < logNorm z := by
  unfold GluingData.scaledLogNorm GluingData.heightUnit; rw [lt_div_iff₀ (by positivity)]; constructor <;> intro h <;> linarith
lemma scaledLogNorm_nonneg_iff (g : GluingData) (hL : 0 < g.depth) (z : ℂ) : 0 ≤ g.scaledLogNorm z ↔ 0 ≤ logNorm z := by
  unfold GluingData.scaledLogNorm GluingData.heightUnit; rw [le_div_iff₀ (by positivity)]; simp

lemma tubeLogWeight_of_isVertical {D : TubeFace} (hV : isVertical D = true) (a : ℝ) (p : ComplexTwoSpace) : tubeLogWeight a D p = 2 * (-logNorm p.1) - smoothRamp a (endDepth D 2 p.2) := by
  simp only [tubeLogWeight, faceMultiplicity, rampedDepthCorrection, hV, if_true]; ring
lemma endDepth_of_isVertical {D : TubeFace} (hV : isVertical D = true) (j : Fin 3) (w : ℂ) : endDepth D j w = -logNorm (endCoordinate D j w) := by
  simp only [endDepth, endCoordinate, hV, if_true]; fin_cases j <;> rfl
lemma ne_zero_and_ne_one_of_mem_tubeDomain {k : Parameters} {D : TubeFace} {p : ComplexTwoSpace} (h : p ∈ tubeDomain k D) : p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 ≠ 1 := by
  cases D <;> simp only [tubeDomain, verticalTubeDomain, horizontalTubeDomain, mem_ofPred_eq] at h <;> exact ⟨h.1, h.2.2.1, h.2.2.2⟩

end MonopoleEquations.GluingDepthEstimates
