import MonopoleEquations.QuotientGluingModel.MeridianCollarMap
open scoped ComplexConjugate Real Topology
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.MeridianConstruction
open MonopoleEquations.BubbleGluing

variable {g : GluingData}

structure MeridianConstructionConditions (g : GluingData) (C : FixedCurveCollar g) (θ₀ r : ℝ) : Prop where
  isAdmissible : g.IsAdmissible
  hundred_le_heightUnit : 100 ≤ g.heightUnit
  expNegDepth_pos : 0 < g.expNegDepth
  cutoffRadius_pos : 0 < g.params.cutoffRadius
  cutoffRadius_lt : g.params.cutoffRadius < 1 / 1000
  collarMap_center_eq_zero : C.collarMap (θ₀, 0) = 0
  radius_pos : 0 < r
  radius_lt_one : r < 1
  norm_collarMap_lt_of_abs_le : ∀ n : ℝ, |n| ≤ r → ‖C.collarMap (θ₀, n)‖ < 1 / 2 ∧ ‖localCoordAtOne (exp (C.collarMap (θ₀, n)))‖ ≤ g.expNegDepth ^ 2 / 100

def meridianTubeCoord (r s : ℝ) : ℂ := -((r : ℂ) * Complex.exp (((-(π * s)) : ℝ) * I))

def coverPointNormalizedCoord (C : FixedCurveCollar g) (θ₀ : ℝ) (z : ℂ) : ComplexTwoSpace :=
  (((Real.exp (C.heightFunction z.im) : ℝ) : ℂ), g.horizontalNegBaseCoord (localCoordAtOne (exp (C.collarMap (θ₀, z.re)))))

variable {C : FixedCurveCollar g} {θ₀ r : ℝ}

lemma logNorm_ofReal_exp (s : ℝ) : logNorm ((Real.exp s : ℝ) : ℂ) = s := by
  unfold logNorm; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos s), Real.log_exp]

lemma abs_re_le_of_norm_le {z : ℂ} (hz : ‖z‖ ≤ r) : |z.re| ≤ r := (Complex.abs_re_le_norm z).trans hz
lemma abs_im_le_of_norm_le {z : ℂ} (hz : ‖z‖ ≤ r) : |z.im| ≤ r := (Complex.abs_im_le_norm z).trans hz

lemma norm_horizontalNegBaseCoord_add_one_le (hy : MeridianConstructionConditions g C θ₀ r) {n : ℝ} (hn : |n| ≤ r) :
    ‖g.horizontalNegBaseCoord (localCoordAtOne (exp (C.collarMap (θ₀, n)))) + 1‖ ≤ 1 / 20 := by
  rw [horizontalNegBaseCoord_eq_bubbleMap]; exact norm_bubbleMap_add_one_le (by have := hy.expNegDepth_pos; positivity) (hy.norm_collarMap_lt_of_abs_le n hn).2

lemma logNorm_localCoordAtOne_horizontalNegBaseCoord_nonneg (hy : MeridianConstructionConditions g C θ₀ r) {n : ℝ} (hn : |n| ≤ r) :
    0 ≤ logNorm (localCoordAtOne (g.horizontalNegBaseCoord (localCoordAtOne (exp (C.collarMap (θ₀, n)))))) := by
  rw [horizontalNegBaseCoord_eq_bubbleMap]; exact logNorm_localCoordAtOne_bubbleMap_nonneg (by have := hy.expNegDepth_pos; positivity) (hy.norm_collarMap_lt_of_abs_le n hn).2

lemma heightUnit_pos (hy : MeridianConstructionConditions g C θ₀ r) : 0 < g.heightUnit := by linarith [hy.hundred_le_heightUnit]

lemma abs_scaledLogNorm_horizontalNegBaseCoord_le (hy : MeridianConstructionConditions g C θ₀ r) {n : ℝ} (hn : |n| ≤ r) :
    |g.scaledLogNorm (g.horizontalNegBaseCoord (localCoordAtOne (exp (C.collarMap (θ₀, n)))))| ≤ 1 / 1000 := by
  have h := (ne_zero_and_re_neg_of_norm_add_one_le (norm_horizontalNegBaseCoord_add_one_le hy hn)).2.2.2.2.1
  have hr := hy.hundred_le_heightUnit
  unfold GluingData.scaledLogNorm; rw [abs_div, abs_of_pos (heightUnit_pos hy), div_le_iff₀ (heightUnit_pos hy)]
  nlinarith

lemma scaledLogNorm_localCoordAtOne_horizontalNegBaseCoord_nonneg (hy : MeridianConstructionConditions g C θ₀ r) {n : ℝ} (hn : |n| ≤ r) :
    0 ≤ g.scaledLogNorm (localCoordAtOne (g.horizontalNegBaseCoord (localCoordAtOne (exp (C.collarMap (θ₀, n)))))) :=
  div_nonneg (logNorm_localCoordAtOne_horizontalNegBaseCoord_nonneg hy hn) (heightUnit_pos hy).le

lemma scaledLogNorm_coverPointNormalizedCoord_fst (z : ℂ) : g.scaledLogNorm (coverPointNormalizedCoord C θ₀ z).1 = C.heightFunction z.im / g.heightUnit := by
  unfold GluingData.scaledLogNorm coverPointNormalizedCoord; rw [logNorm_ofReal_exp]

lemma abs_heightFunction_div_heightUnit_lt_one (hy : MeridianConstructionConditions g C θ₀ r) {z : ℂ} (hz : ‖z‖ ≤ r) : |C.heightFunction z.im / g.heightUnit| < 1 := by
  rw [abs_div, abs_of_pos (heightUnit_pos hy), div_lt_one (heightUnit_pos hy)]
  exact C.abs_height_lt_heightUnit _ (by linarith [abs_im_le_of_norm_le hz, hy.radius_lt_one])

lemma coverPointNormalizedCoord_mem_tubeStrip (hy : MeridianConstructionConditions g C θ₀ r) {z : ℂ} (hz : ‖z‖ ≤ r) : coverPointNormalizedCoord C θ₀ z ∈ g.tubeStrip .horizontalNeg 1 := by
  have km_big : ∀ a b : ℝ, 30 < |a| → 30 < ‖((a, b) : ℝ × ℝ)‖ := fun a b h =>
    lt_of_lt_of_le h (by simpa using norm_fst_le ((a, b) : ℝ × ℝ))
  have hn := abs_re_le_of_norm_le hz
  have nm := ne_zero_and_re_neg_of_norm_add_one_le (norm_horizontalNegBaseCoord_add_one_le hy hn)
  have hw := abs_le.1 (abs_scaledLogNorm_horizontalNegBaseCoord_le hy hn)
  have hx := scaledLogNorm_localCoordAtOne_horizontalNegBaseCoord_nonneg hy hn
  have hH := abs_lt.1 (abs_heightFunction_div_heightUnit_lt_one hy hz)
  refine ⟨by simp [coverPointNormalizedCoord], nm.1, nm.2.1, ?_, ?_, fun j => ?_⟩
  · rw [scaledLogNorm_coverPointNormalizedCoord_fst]; exact hH.1
  · rw [scaledLogNorm_coverPointNormalizedCoord_fst]; exact hH.2
  · rw [scaledLogNorm_coverPointNormalizedCoord_fst]
    fin_cases j <;> refine ⟨?_, ?_⟩ <;> simp [neighborLogRadius, logCellCoords, GluingData.neighborOffset, coverPointNormalizedCoord] <;>
      first
        | linarith
        | (apply km_big; rw [lt_abs]; right; linarith)
        | (apply km_big; rw [lt_abs]; left; linarith)
        | (rw [lt_abs]; right; linarith)
        | (rw [lt_abs]; left; linarith)
        | (left; rw [lt_abs]; right; linarith)
        | (left; rw [lt_abs]; left; linarith)
        | (norm_num; done)

end MonopoleEquations.MeridianConstruction
