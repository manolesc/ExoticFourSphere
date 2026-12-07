import FourManifoldQuotient.CellHolonomy.FaceFourFiveTubeLoops

open Set unitInterval

namespace FourManifoldQuotient

namespace FaceFourFiveTube

variable {G : Type} [Group G]

theorem toFun_loopAroundNegOne_of_isPantsTable {K : Holonomy ↥(pantsTube verticalTubeRadius) G} {α β μ : G} (hK : IsPantsTable K α β μ) : K.toFun loopAroundNegOne = α := by
  unfold loopAroundNegOne
  rw [K.map_trans, K.map_trans, K.map_trans,
    toFun_segmentPath_eq_one_of_im_nonneg hK (⟨0, 3/10⟩ : ℂ) (⟨-2, 0⟩ : ℂ) _ (memTube_zA _) (memTube_zB _) memTube_segment_zA_zB
      (fun t h0 h1 => by rw [im_add_mul_sub]; linarith),
    toFun_segmentPath_of_im_nonpos hK (⟨-2, 0⟩ : ℂ) (⟨0, -3/10⟩ : ℂ) _ (memTube_zB _) (memTube_zE _) memTube_segment_zB_zE
      (fun t h0 h1 => by rw [im_add_mul_sub]; linarith),
    toFun_segmentPath_of_im_nonpos hK (⟨0, -3/10⟩ : ℂ) (⟨0, 0⟩ : ℂ) _ (memTube_zE _) (memTube_zO _) memTube_segment_zE_zO
      (fun t h0 h1 => by rw [im_add_mul_sub]; linarith),
    toFun_segmentPath_eq_one_of_im_nonneg hK (⟨0, 0⟩ : ℂ) (⟨0, 3/10⟩ : ℂ) _ (memTube_zO _) (memTube_zA _) memTube_segment_zO_zA
      (fun t h0 h1 => by rw [im_add_mul_sub]; linarith)]
  norm_num [lowerIntervalCorrection]

theorem toFun_loopAroundOne_of_isPantsTable {K : Holonomy ↥(pantsTube verticalTubeRadius) G} {α β μ : G} (hK : IsPantsTable K α β μ) : K.toFun loopAroundOne = β := by
  unfold loopAroundOne
  rw [K.map_trans, K.map_trans, K.map_trans,
    toFun_segmentPath_eq_one_of_im_nonneg hK (⟨0, 3/10⟩ : ℂ) (⟨0, 0⟩ : ℂ) _ (memTube_zA _) (memTube_zO _) memTube_segment_zA_zO
      (fun t h0 h1 => by rw [im_add_mul_sub]; linarith),
    toFun_segmentPath_of_im_nonpos hK (⟨0, 0⟩ : ℂ) (⟨0, -3/10⟩ : ℂ) _ (memTube_zO _) (memTube_zE _) memTube_segment_zO_zE
      (fun t h0 h1 => by rw [im_add_mul_sub]; linarith),
    toFun_segmentPath_of_im_nonpos hK (⟨0, -3/10⟩ : ℂ) (⟨2, 0⟩ : ℂ) _ (memTube_zE _) (memTube_zR _) memTube_segment_zE_zR
      (fun t h0 h1 => by rw [im_add_mul_sub]; linarith),
    toFun_segmentPath_eq_one_of_im_nonneg hK (⟨2, 0⟩ : ℂ) (⟨0, 3/10⟩ : ℂ) _ (memTube_zR _) (memTube_zA _) memTube_segment_zR_zA
      (fun t h0 h1 => by rw [im_add_mul_sub]; linarith)]
  norm_num [lowerIntervalCorrection]

theorem toFun_angleLoop_eq_of_isPantsTable {K : Holonomy ↥(pantsTube verticalTubeRadius) G} {α β μ : G} (hK : IsPantsTable K α β μ) : K.toFun angleLoop = μ := by
  unfold angleLoop
  have hp := Real.pi_pos
  rw [K.map_trans, K.toFun_cast, toFun_anglePath_of_im_nonneg hK (⟨0, 3/10⟩ : ℂ) _ _ memTube_zA (by norm_num),
    toFun_anglePath_of_im_nonneg hK (⟨0, 3/10⟩ : ℂ) _ _ memTube_zA (by norm_num),
    show 3 * Real.pi / 2 / (2 * Real.pi) = (3/4 : ℝ) by rw [div_eq_iff (by positivity)]; ring,
    show Real.pi / 2 / (2 * Real.pi) = (1/4 : ℝ) by rw [div_eq_iff (by positivity)]; ring,
    show -(Real.pi / 2) / (2 * Real.pi) = (-1/4 : ℝ) by rw [div_eq_iff (by positivity)]; ring]
  have f1 : ⌊(3/4 : ℝ)⌋ = 0 := by rw [Int.floor_eq_iff]; norm_num
  have f2 : ⌊(1/4 : ℝ)⌋ = 0 := by rw [Int.floor_eq_iff]; norm_num
  have f3 : ⌊(-1/4 : ℝ)⌋ = -1 := by rw [Int.floor_eq_iff]; norm_num
  rw [f1, f2, f3]
  simp

theorem tubeToComplement_basePoint_mem_imaginaryDirectionTube : tubeToComplement basePoint ∈ imaginaryDirectionTube 0 :=
  tubeToComplement_mk_mem_imaginaryDirectionTube_of_signs 0 1 1 (-1) 1 (-1) rfl (memTube_zA _) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

theorem tubeToComplement_lowerPoint_mem_imaginaryDirectionTube : tubeToComplement (mk (⟨0, -3/10⟩ : ℂ) (Real.pi / 2) (memTube_zE _)) ∈ imaginaryDirectionTube 5 :=
  tubeToComplement_mk_mem_imaginaryDirectionTube_of_signs 5 1 (-1) (-1) (-1) (-1) rfl (memTube_zE _) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem sin_three_pi_div_two : Real.sin (3 * Real.pi / 2) = -1 := by
  rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_two]

theorem tubeToComplement_upperPoint_opposite_angle_mem : tubeToComplement (mk (⟨0, 3/10⟩ : ℂ) (3 * Real.pi / 2) (memTube_zA _)) ∈ imaginaryDirectionTube 2 :=
  tubeToComplement_mk_mem_imaginaryDirectionTube_of_signs 2 (-1) 1 1 1 1 rfl (memTube_zA _) (by rw [sin_three_pi_div_two]; norm_num) (by norm_num) (by rw [sin_three_pi_div_two]; norm_num)
    (by norm_num) (by rw [sin_three_pi_div_two]; norm_num)

theorem segmentPath_upper_negTwo_mem_chamberSlitSet : ∀ t, tubeToComplement (segmentPath (⟨0, 3/10⟩ : ℂ) (⟨-2, 0⟩ : ℂ) _ (memTube_zA _) (memTube_zB _) memTube_segment_zA_zB t) ∈ chamberSlitSet 5 :=
  fun t => by
  rw [segmentPath_apply]
  exact tubeToComplement_add_mul_sub_mem_chamberSlitSet 5 1 (-1) (-1) (-1) (-1) rfl (by decide) 0 (3/10) (-2) 0 (t : ℝ) _
    (by linarith [t.2.1, t.2.2]) (fun hy => by push_cast; linarith [t.2.1, t.2.2])
    (fun hy => by push_cast; linarith [t.2.1, t.2.2])

theorem segmentPath_negTwo_lower_mem_chamberSlitSet : ∀ t, tubeToComplement (segmentPath (⟨-2, 0⟩ : ℂ) (⟨0, -3/10⟩ : ℂ) _ (memTube_zB _) (memTube_zE _) memTube_segment_zB_zE t) ∈ chamberSlitSet 5 :=
  fun t => by
  rw [segmentPath_apply]
  exact tubeToComplement_add_mul_sub_mem_chamberSlitSet 5 1 (-1) (-1) (-1) (-1) rfl (by decide) (-2) 0 0 (-3/10) (t : ℝ) _
    (by linarith [t.2.1, t.2.2]) (fun hy => by push_cast; linarith [t.2.1, t.2.2])
    (fun hy => by push_cast; linarith [t.2.1, t.2.2])

theorem segmentPath_lower_zero_mem_chamberSlitSet : ∀ t, tubeToComplement (segmentPath (⟨0, -3/10⟩ : ℂ) (⟨0, 0⟩ : ℂ) _ (memTube_zE _) (memTube_zO _) memTube_segment_zE_zO t) ∈ chamberSlitSet 2 :=
  fun t => by
  rw [segmentPath_apply]
  exact tubeToComplement_add_mul_sub_mem_chamberSlitSet 2 1 1 1 (-1) (-1) rfl (by decide) 0 (-3/10) 0 0 (t : ℝ) _
    (by linarith [t.2.1, t.2.2]) (fun hy => by push_cast; linarith [t.2.1, t.2.2])
    (fun hy => by push_cast; linarith [t.2.1, t.2.2])

theorem segmentPath_zero_upper_mem_chamberSlitSet : ∀ t, tubeToComplement (segmentPath (⟨0, 0⟩ : ℂ) (⟨0, 3/10⟩ : ℂ) _ (memTube_zO _) (memTube_zA _) memTube_segment_zO_zA t) ∈ chamberSlitSet 2 :=
  fun t => by
  rw [segmentPath_apply]
  exact tubeToComplement_add_mul_sub_mem_chamberSlitSet 2 1 1 1 (-1) (-1) rfl (by decide) 0 0 0 (3/10) (t : ℝ) _
    (by linarith [t.2.1, t.2.2]) (fun hy => by push_cast; linarith [t.2.1, t.2.2])
    (fun hy => by push_cast; linarith [t.2.1, t.2.2])

theorem segmentPath_upper_zero_mem_chamberSlitSet : ∀ t, tubeToComplement (segmentPath (⟨0, 3/10⟩ : ℂ) (⟨0, 0⟩ : ℂ) _ (memTube_zA _) (memTube_zO _) memTube_segment_zA_zO t) ∈ chamberSlitSet 2 :=
  fun t => by
  rw [segmentPath_apply]
  exact tubeToComplement_add_mul_sub_mem_chamberSlitSet 2 1 1 1 (-1) (-1) rfl (by decide) 0 (3/10) 0 0 (t : ℝ) _
    (by linarith [t.2.1, t.2.2]) (fun hy => by push_cast; linarith [t.2.1, t.2.2])
    (fun hy => by push_cast; linarith [t.2.1, t.2.2])

theorem segmentPath_zero_lower_mem_chamberSlitSet : ∀ t, tubeToComplement (segmentPath (⟨0, 0⟩ : ℂ) (⟨0, -3/10⟩ : ℂ) _ (memTube_zO _) (memTube_zE _) memTube_segment_zO_zE t) ∈ chamberSlitSet 2 :=
  fun t => by
  rw [segmentPath_apply]
  exact tubeToComplement_add_mul_sub_mem_chamberSlitSet 2 1 1 1 (-1) (-1) rfl (by decide) 0 0 0 (-3/10) (t : ℝ) _
    (by linarith [t.2.1, t.2.2]) (fun hy => by push_cast; linarith [t.2.1, t.2.2])
    (fun hy => by push_cast; linarith [t.2.1, t.2.2])

theorem segmentPath_lower_two_mem_chamberSlitSet : ∀ t, tubeToComplement (segmentPath (⟨0, -3/10⟩ : ℂ) (⟨2, 0⟩ : ℂ) _ (memTube_zE _) (memTube_zR _) memTube_segment_zE_zR t) ∈ chamberSlitSet 0 :=
  fun t => by
  rw [segmentPath_apply]
  exact tubeToComplement_add_mul_sub_mem_chamberSlitSet 0 1 1 1 1 1 rfl (by decide) 0 (-3/10) 2 0 (t : ℝ) _
    (by linarith [t.2.1, t.2.2]) (fun hy => by push_cast; linarith [t.2.1, t.2.2])
    (fun hy => by push_cast; linarith [t.2.1, t.2.2])

theorem segmentPath_two_upper_mem_chamberSlitSet : ∀ t, tubeToComplement (segmentPath (⟨2, 0⟩ : ℂ) (⟨0, 3/10⟩ : ℂ) _ (memTube_zR _) (memTube_zA _) memTube_segment_zR_zA t) ∈ chamberSlitSet 0 :=
  fun t => by
  rw [segmentPath_apply]
  exact tubeToComplement_add_mul_sub_mem_chamberSlitSet 0 1 1 1 1 1 rfl (by decide) 2 0 0 (3/10) (t : ℝ) _
    (by linarith [t.2.1, t.2.2]) (fun hy => by push_cast; linarith [t.2.1, t.2.2])
    (fun hy => by push_cast; linarith [t.2.1, t.2.2])

theorem tubeToComplement_upper_mem_of_cos_nonpos (θ : ℝ) (hc : Real.cos θ ≤ 0) : tubeToComplement (mk (⟨0, 3/10⟩ : ℂ) θ (memTube_zA θ)) ∈ chamberSlitSet 6 := by
  have hsc := Real.sin_sq_add_cos_sq θ
  apply tubeToComplement_mk_mem_chamberSlitSet_of_signs 6 (-1) 1 1 1 1 rfl (by decide) (memTube_zA θ)
  · refine pos_or_ne_zero_of_eq_zero_imp_pos _ _ (fun hy => ?_)
    have hs : Real.sin θ = 0 := by linarith
    rw [hs] at hsc; norm_num; nlinarith
  · left; norm_num
  · left; norm_num; nlinarith
  · right; norm_num
  · refine pos_or_ne_zero_of_eq_zero_imp_pos _ _ (fun hy => ?_)
    have hs : Real.sin θ = 3/200 := by norm_num at hy; linarith
    rw [hs] at hsc; norm_num; nlinarith

theorem tubeToComplement_upper_mem_of_cos_nonneg (θ : ℝ) (hc : 0 ≤ Real.cos θ) : tubeToComplement (mk (⟨0, 3/10⟩ : ℂ) θ (memTube_zA θ)) ∈ chamberSlitSet 3 := by
  have hsc := Real.sin_sq_add_cos_sq θ
  apply tubeToComplement_mk_mem_chamberSlitSet_of_signs 3 1 1 (-1) 1 (-1) rfl (by decide) (memTube_zA θ)
  · refine pos_or_ne_zero_of_eq_zero_imp_pos _ _ (fun hy => ?_)
    have hs : Real.sin θ = 0 := by linarith
    rw [hs] at hsc; norm_num; nlinarith
  · left; norm_num
  · refine pos_or_ne_zero_of_eq_zero_imp_pos _ _ (fun hy => ?_)
    have hs : Real.sin θ = 3/200 := by norm_num at hy; linarith
    rw [hs] at hsc; norm_num; nlinarith
  · right; norm_num
  · left; norm_num; nlinarith

theorem anglePath_upper_cos_nonpos_mem_chamberSlitSet : ∀ t, tubeToComplement (anglePath (⟨0, 3/10⟩ : ℂ) (Real.pi / 2) (3 * Real.pi / 2) memTube_zA t) ∈ chamberSlitSet 6 :=
  fun t => by
  rw [anglePath_apply]
  apply tubeToComplement_upper_mem_of_cos_nonpos
  have := Real.pi_pos; have := t.2.1; have := t.2.2
  exact Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith) (by nlinarith)

theorem anglePath_upper_cos_nonneg_mem_chamberSlitSet : ∀ t, tubeToComplement (((anglePath (⟨0, 3/10⟩ : ℂ) (-(Real.pi / 2)) (Real.pi / 2) memTube_zA).cast
    mk_zA_three_pi_div_two rfl) t) ∈ chamberSlitSet 3 :=
  fun t => by
  show tubeToComplement (anglePath (⟨0, 3/10⟩ : ℂ) (-(Real.pi / 2)) (Real.pi / 2) memTube_zA t) ∈ chamberSlitSet 3
  rw [anglePath_apply]
  apply tubeToComplement_upper_mem_of_cos_nonneg
  have := Real.pi_pos; have := t.2.1; have := t.2.2
  exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by nlinarith) (by nlinarith)

theorem evalWord_inv_mul_mul_inv_mul_of_normalForm_eq {v : FiveTuple G} (h : v.SatisfiesPureMappingClassRelations) (a b c d e : List ℤ)
    (hn : normalForm (wordInv a ++ b ++ (wordInv c ++ d)) = normalForm e) :
    (v.evalWord a)⁻¹ * v.evalWord b * ((v.evalWord c)⁻¹ * v.evalWord d) = v.evalWord e := by
  rw [← h.evalWord_eq_of_normalForm_eq hn]; simp [mul_assoc]

set_option maxRecDepth 100000 in
theorem toFun_loopAroundNegOne_of_isStandardGauge {H : Holonomy ↥arrangementComplement G} {v : FiveTuple G} (hS : IsStandardGauge H v) :
    (H.comap tubeToComplement).toFun loopAroundNegOne = v.evalWord [-1, -5, -4, -3, -2] := by
  unfold loopAroundNegOne
  rw [(H.comap tubeToComplement).map_trans, comap_toFun_eq_evalWord hS 5 0 5 _ tubeToComplement_basePoint_mem_imaginaryDirectionTube tubeToComplement_lowerPoint_mem_imaginaryDirectionTube (tubeToComplement_trans_mem _ _ _ segmentPath_upper_negTwo_mem_chamberSlitSet segmentPath_negTwo_lower_mem_chamberSlitSet),
    comap_toFun_eq_evalWord hS 2 5 0 _ tubeToComplement_lowerPoint_mem_imaginaryDirectionTube tubeToComplement_basePoint_mem_imaginaryDirectionTube (tubeToComplement_trans_mem _ _ _ segmentPath_lower_zero_mem_chamberSlitSet segmentPath_zero_upper_mem_chamberSlitSet)]
  exact evalWord_inv_mul_mul_inv_mul_of_normalForm_eq hS.satisfiesPureMappingClassRelations _ _ _ _ _ (by decide)

set_option maxRecDepth 100000 in
theorem toFun_loopAroundOne_of_isStandardGauge {H : Holonomy ↥arrangementComplement G} {v : FiveTuple G} (hS : IsStandardGauge H v) :
    (H.comap tubeToComplement).toFun loopAroundOne = v.evalWord [2] := by
  unfold loopAroundOne
  rw [(H.comap tubeToComplement).map_trans, comap_toFun_eq_evalWord hS 2 0 5 _ tubeToComplement_basePoint_mem_imaginaryDirectionTube tubeToComplement_lowerPoint_mem_imaginaryDirectionTube (tubeToComplement_trans_mem _ _ _ segmentPath_upper_zero_mem_chamberSlitSet segmentPath_zero_lower_mem_chamberSlitSet),
    comap_toFun_eq_evalWord hS 0 5 0 _ tubeToComplement_lowerPoint_mem_imaginaryDirectionTube tubeToComplement_basePoint_mem_imaginaryDirectionTube (tubeToComplement_trans_mem _ _ _ segmentPath_lower_two_mem_chamberSlitSet segmentPath_two_upper_mem_chamberSlitSet)]
  exact evalWord_inv_mul_mul_inv_mul_of_normalForm_eq hS.satisfiesPureMappingClassRelations _ _ _ _ _ (by decide)

set_option maxRecDepth 100000 in
theorem toFun_angleLoop_of_isStandardGauge {H : Holonomy ↥arrangementComplement G} {v : FiveTuple G} (hS : IsStandardGauge H v) :
    (H.comap tubeToComplement).toFun angleLoop = v.evalWord [3, 4, 5] := by
  unfold angleLoop
  rw [(H.comap tubeToComplement).map_trans, comap_toFun_eq_evalWord hS 6 0 2 _ tubeToComplement_basePoint_mem_imaginaryDirectionTube tubeToComplement_upperPoint_opposite_angle_mem anglePath_upper_cos_nonpos_mem_chamberSlitSet, comap_toFun_eq_evalWord hS 3 2 0 _ tubeToComplement_upperPoint_opposite_angle_mem tubeToComplement_basePoint_mem_imaginaryDirectionTube anglePath_upper_cos_nonneg_mem_chamberSlitSet]
  exact evalWord_inv_mul_mul_inv_mul_of_normalForm_eq hS.satisfiesPureMappingClassRelations _ _ _ _ _ (by decide)

end FaceFourFiveTube

open FaceFourFiveTube in
theorem pantsTableFaceFourFive_of_hasPantsTableGauge [Fact HasPantsTableGauge] : PantsTableFaceFourFive := by
  refine ⟨tubeToComplement, fun p => rfl, ?_⟩
  intro G _ H v hS
  have hρc : ContinuousOn verticalTubeRadius {w | w ≠ 1 ∧ w ≠ -1} := by
    apply Continuous.continuousOn
    exact continuous_const.div (continuous_norm.add continuous_const) (fun w => by positivity)
  have hρp : ∀ w : ℂ, w ≠ 1 → w ≠ -1 → 0 < verticalTubeRadius w := fun w _ _ => by unfold verticalTubeRadius; positivity
  obtain ⟨g, α, β, μ, hg0, htab, hgS⟩ :=
    (Fact.out : HasPantsTableGauge) verticalTubeRadius hρc hρp G (H.comap tubeToComplement) basePoint
  have hgA : ∀ p, g p ∈ v.vertexSubgroup := hgS v.vertexSubgroup (fun p q γ => hS.toFun_mem_vertexSubgroup _)
  have hg : ∀ γ : Path basePoint basePoint, ((H.comap tubeToComplement).gaugeTransform g).toFun γ = (H.comap tubeToComplement).toFun γ := by
    intro γ; show g basePoint * _ * (g basePoint)⁻¹ = _; rw [hg0]; simp
  have eα : α = v.evalWord [-1, -5, -4, -3, -2] := by rw [← toFun_loopAroundNegOne_of_isPantsTable htab, hg, toFun_loopAroundNegOne_of_isStandardGauge hS]
  have eβ : β = v.evalWord [2] := by rw [← toFun_loopAroundOne_of_isPantsTable htab, hg, toFun_loopAroundOne_of_isStandardGauge hS]
  have eμ : μ = v.evalWord [3, 4, 5] := by rw [← toFun_angleLoop_eq_of_isPantsTable htab, hg, toFun_angleLoop_of_isStandardGauge hS]
  subst eα eβ eμ
  exact ⟨g, hgA, htab⟩

instance instFactPantsTableFaceFourFive [Fact HasPantsTableGauge] : Fact PantsTableFaceFourFive := ⟨pantsTableFaceFourFive_of_hasPantsTableGauge⟩

end FourManifoldQuotient
