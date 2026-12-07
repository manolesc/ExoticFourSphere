import MonopoleEquations.QuotientGluingModel.MeridianTubeCoord
open scoped ComplexConjugate Real Topology
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.MeridianConstruction
open MonopoleEquations.BubbleGluing

variable {g : GluingData} {C : FixedCurveCollar g} {θ₀ r : ℝ}

lemma abs_radius_le (hy : MeridianConstructionConditions g C θ₀ r) : |r| ≤ r := by rw [abs_of_pos hy.radius_pos]

lemma angularTwist_im_collarMap_eq_zero (hy : MeridianConstructionConditions g C θ₀ r) : g.twists.angularTwist (C.collarMap (θ₀, r)).im = 0 := by
  have h := (hy.norm_collarMap_lt_of_abs_le r (abs_radius_le hy)).1
  exact angularTwist_eq_zero_of_abs_le_one g (by linarith [Complex.abs_im_le_norm (C.collarMap (θ₀, r))])

lemma re_collarMap_pos (hy : MeridianConstructionConditions g C θ₀ r) : 0 < (C.collarMap (θ₀, r)).re := by
  have h := C.areaTwist_pos_of_pos θ₀ r hy.radius_pos hy.radius_lt_one
  rw [angularTwist_im_collarMap_eq_zero hy] at h
  have : g.areaCoord 0 < g.areaCoord (C.collarMap (θ₀, r)).re := by rw [areaCoord_zero]; linarith
  exact (strictMono_areaCoord g).lt_iff_lt.1 this

lemma collarMap_neg_eq_neg_conj (hy : MeridianConstructionConditions g C θ₀ r) : C.collarMap (θ₀, -r) = -conj (C.collarMap (θ₀, r)) := by
  have h := C.reflection_map_neg θ₀ r (by rw [abs_of_pos hy.radius_pos]; exact hy.radius_lt_one)
  obtain ⟨h1, h2⟩ := h
  rw [angularTwist_im_collarMap_eq_zero hy, sub_zero, ← g.areaCoord_neg] at h2
  have h3 : (C.collarMap (θ₀, -r)).re = -(C.collarMap (θ₀, r)).re := (strictMono_areaCoord g).injective h2
  apply Complex.ext <;> simp [h1, h3]

lemma coverPointNormalizedCoord_neg_ofReal_snd : (coverPointNormalizedCoord C θ₀ (-(r : ℂ))).2 = g.horizontalNegBaseCoord (localCoordAtOne (exp (C.collarMap (θ₀, -r)))) := by simp [coverPointNormalizedCoord]
lemma coverPointNormalizedCoord_ofReal_snd : (coverPointNormalizedCoord C θ₀ (r : ℂ)).2 = g.horizontalNegBaseCoord (localCoordAtOne (exp (C.collarMap (θ₀, r)))) := by simp [coverPointNormalizedCoord]
lemma coverPointNormalizedCoord_neg_ofReal_fst : (coverPointNormalizedCoord C θ₀ (-(r : ℂ))).1 = 1 := by simp [coverPointNormalizedCoord, heightFunction_zero]
lemma coverPointNormalizedCoord_ofReal_fst : (coverPointNormalizedCoord C θ₀ (r : ℂ)).1 = 1 := by simp [coverPointNormalizedCoord, heightFunction_zero]

lemma coverPointNormalizedCoord_neg_snd_eq_inv_conj (hy : MeridianConstructionConditions g C θ₀ r) : (coverPointNormalizedCoord C θ₀ (-(r : ℂ))).2 = (conj (coverPointNormalizedCoord C θ₀ (r : ℂ)).2)⁻¹ := by
  rw [coverPointNormalizedCoord_neg_ofReal_snd, coverPointNormalizedCoord_ofReal_snd, collarMap_neg_eq_neg_conj hy, Complex.exp_neg, Complex.exp_conj,
    localCoordAtOne_inv_conj _ (Complex.exp_ne_zero _), horizontalNegBaseCoord_eq_bubbleMap, horizontalNegBaseCoord_eq_bubbleMap, bubbleMap_neg_conj]

lemma one_lt_norm_coverPointNormalizedCoord_neg_snd (hy : MeridianConstructionConditions g C θ₀ r) : 1 < ‖(coverPointNormalizedCoord C θ₀ (-(r : ℂ))).2‖ := by
  rw [coverPointNormalizedCoord_neg_ofReal_snd, horizontalNegBaseCoord_eq_bubbleMap]
  have hs := (hy.norm_collarMap_lt_of_abs_le (-r) (by rw [abs_neg]; exact abs_radius_le hy)).2
  refine one_lt_norm_bubbleMap (by have := hy.expNegDepth_pos; positivity) hs (re_localCoordAtOne_neg_of_norm_lt_one _ ?_)
  rw [Complex.norm_exp, collarMap_neg_eq_neg_conj hy]
  simp only [Complex.neg_re, Complex.conj_re]
  rw [Real.exp_lt_one_iff]; linarith [re_collarMap_pos hy]

lemma horizontalNegFoldingMap_coverPointNormalizedCoord_neg (hy : MeridianConstructionConditions g C θ₀ r) : horizontalNegFoldingMap (coverPointNormalizedCoord C θ₀ (-(r : ℂ))) = coverPointNormalizedCoord C θ₀ (r : ℂ) := by
  unfold horizontalNegFoldingMap
  refine Prod.ext ?_ ?_
  · simp only [coverPointNormalizedCoord_neg_ofReal_fst, coverPointNormalizedCoord_ofReal_fst, map_one, inv_one]
  · simp only [coverPointNormalizedCoord_neg_snd_eq_inv_conj hy, map_inv₀, Complex.conj_conj, inv_inv]

end MonopoleEquations.MeridianConstruction
