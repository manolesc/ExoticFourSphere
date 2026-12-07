import FourManifoldQuotient.CellHolonomy.FaceThreeFiveTubeSegmentMembership
import FourManifoldQuotient.CellHolonomy.WordNormalForm

open Set unitInterval Complex

namespace FourManifoldQuotient

namespace FaceThreeFiveTube

section
variable {G : Type} [Group G] {α β : G}

theorem lowerIntervalCorrection_of_im_neg (a b : ℝ) (hb : b < 0) : lowerIntervalCorrection α β (ofReIm a b) = 1 := by
  unfold lowerIntervalCorrection; rw [if_pos (by simpa using hb)]
theorem lowerIntervalCorrection_of_lt_neg_one (a : ℝ) (ha : a < -1) : lowerIntervalCorrection α β (ofReIm a 0) = α⁻¹ := by
  unfold lowerIntervalCorrection; rw [if_neg (by simp), if_pos (by simpa using ha)]
theorem lowerIntervalCorrection_of_mem_Ico (a : ℝ) (h1 : -1 ≤ a) (h2 : a < 1) : lowerIntervalCorrection α β (ofReIm a 0) = 1 := by
  unfold lowerIntervalCorrection; rw [if_neg (by simp), if_neg (by simpa using h1), if_pos (by simpa using h2)]
theorem lowerIntervalCorrection_of_one_le (a : ℝ) (h : 1 ≤ a) : lowerIntervalCorrection α β (ofReIm a 0) = β := by
  unfold lowerIntervalCorrection; rw [if_neg (by simp), if_neg (by simp; linarith), if_neg (by simpa using h)]
end

theorem floor_div_two_pi_eq (x : ℝ) (q : ℝ) (n : ℤ) (hx : x = q * (2 * Real.pi)) (hq : (n : ℝ) ≤ q ∧ q < n + 1) :
    ⌊x / (2 * Real.pi)⌋ = n := by
  rw [hx, mul_div_assoc, div_self (by positivity), mul_one, Int.floor_eq_iff]; exact hq

section
variable {G : Type} [Group G] {H : Holonomy ↥arrangementComplement G} {v : FiveTuple G} (hv : IsStandardGauge H v)
  {g₀ : ↥(pantsTube verticalTubeRadius) → G} {α β μ : G} (hg₀ : g₀ basePoint = 1) (htab : IsPantsTable ((H.comap tubeToComplement).gaugeTransform g₀) α β μ)
include hv hg₀ htab

theorem alpha_eq_evalWord_mul :
    α = ((v.evalWord (chamberDirectionWord 3 1))⁻¹ * v.evalWord (chamberDirectionWord 3 0)) * ((v.evalWord (chamberDirectionWord 1 0))⁻¹ * v.evalWord (chamberDirectionWord 1 1)) := by
  have e1 : ((H.comap tubeToComplement).gaugeTransform g₀).toFun segmentBaseToNegThree = 1 := toFun_segmentPath_of_im_nonneg htab _ _ _ _ _ (by norm_num) (by norm_num)
  have e2 : ((H.comap tubeToComplement).gaugeTransform g₀).toFun segmentNegThreeToBelow =
      (lowerIntervalCorrection α β (ofReIm (-3) 0))⁻¹ * lowerIntervalCorrection α β (ofReIm (-3) (-3 / 10)) :=
    toFun_segmentPath_of_im_nonpos htab _ _ _ _ _ (by norm_num) (by norm_num)
  have e3 : ((H.comap tubeToComplement).gaugeTransform g₀).toFun segmentNegThreeBelowToOrigin = (lowerIntervalCorrection α β (ofReIm (-3) (-3 / 10)))⁻¹ * lowerIntervalCorrection α β (ofReIm 0 0) :=
    toFun_segmentPath_of_im_nonpos htab _ _ _ _ _ (by norm_num) (by norm_num)
  have e4 : ((H.comap tubeToComplement).gaugeTransform g₀).toFun segmentOriginToBase = 1 := toFun_segmentPath_of_im_nonneg htab _ _ _ _ _ (by norm_num) (by norm_num)
  rw [lowerIntervalCorrection_of_lt_neg_one _ (by norm_num), lowerIntervalCorrection_of_im_neg _ _ (by norm_num)] at e2
  rw [lowerIntervalCorrection_of_im_neg _ _ (by norm_num), lowerIntervalCorrection_of_mem_Ico _ (by norm_num) (by norm_num)] at e3
  have t1 : (H.comap tubeToComplement).toFun segmentBaseToNegThree * (H.comap tubeToComplement).toFun segmentNegThreeToBelow = (v.evalWord (chamberDirectionWord 3 1))⁻¹ * v.evalWord (chamberDirectionWord 3 0) := by
    rw [← Holonomy.map_trans]
    exact hv.toFun_eq_of_mem_chamberSlitSet 3 1 0 ((segmentBaseToNegThree.trans segmentNegThreeToBelow).map tubeToComplement.continuous) (tubeToComplement_base_mem_imaginaryDirectionTube _) (tubeToComplement_negThreeBelow_mem_imaginaryDirectionTube _)
      (path_trans_mem_of_forall_mem segmentBaseToNegThree segmentNegThreeToBelow (tubeToComplement ⁻¹' chamberSlitSet 3) tubeToComplement_segmentBaseToNegThree_mem tubeToComplement_segmentNegThreeToBelow_mem)
  have t2 : (H.comap tubeToComplement).toFun segmentNegThreeBelowToOrigin * (H.comap tubeToComplement).toFun segmentOriginToBase = (v.evalWord (chamberDirectionWord 1 0))⁻¹ * v.evalWord (chamberDirectionWord 1 1) := by
    rw [← Holonomy.map_trans]
    exact hv.toFun_eq_of_mem_chamberSlitSet 1 0 1 ((segmentNegThreeBelowToOrigin.trans segmentOriginToBase).map tubeToComplement.continuous) (tubeToComplement_negThreeBelow_mem_imaginaryDirectionTube _) (tubeToComplement_base_mem_imaginaryDirectionTube _)
      (path_trans_mem_of_forall_mem segmentNegThreeBelowToOrigin segmentOriginToBase (tubeToComplement ⁻¹' chamberSlitSet 1) tubeToComplement_segmentNegThreeBelowToOrigin_mem tubeToComplement_segmentOriginToBase_mem)
  have := prod_four_eq_of_cyclic_conj _ _ _ _ _ _ _ _ _ _ _ _ hg₀ e1 e2 e3 e4
  rw [t1, t2] at this
  simpa using this

theorem beta_eq_evalWord_mul :
    β = ((v.evalWord (chamberDirectionWord 1 1))⁻¹ * v.evalWord (chamberDirectionWord 1 0)) * ((v.evalWord (chamberDirectionWord 0 0))⁻¹ * v.evalWord (chamberDirectionWord 0 1)) := by
  have e1 : ((H.comap tubeToComplement).gaugeTransform g₀).toFun segmentBaseToOrigin = 1 := toFun_segmentPath_of_im_nonneg htab _ _ _ _ _ (by norm_num) (by norm_num)
  have e2 : ((H.comap tubeToComplement).gaugeTransform g₀).toFun segmentOriginToThreeBelow = (lowerIntervalCorrection α β (ofReIm 0 0))⁻¹ * lowerIntervalCorrection α β (ofReIm 3 (-3 / 10)) :=
    toFun_segmentPath_of_im_nonpos htab _ _ _ _ _ (by norm_num) (by norm_num)
  have e3 : ((H.comap tubeToComplement).gaugeTransform g₀).toFun segmentThreeBelowToThree = (lowerIntervalCorrection α β (ofReIm 3 (-3 / 10)))⁻¹ * lowerIntervalCorrection α β (ofReIm 3 0) :=
    toFun_segmentPath_of_im_nonpos htab _ _ _ _ _ (by norm_num) (by norm_num)
  have e4 : ((H.comap tubeToComplement).gaugeTransform g₀).toFun segmentThreeToBase = 1 := toFun_segmentPath_of_im_nonneg htab _ _ _ _ _ (by norm_num) (by norm_num)
  rw [lowerIntervalCorrection_of_mem_Ico _ (by norm_num) (by norm_num), lowerIntervalCorrection_of_im_neg _ _ (by norm_num)] at e2
  rw [lowerIntervalCorrection_of_im_neg _ _ (by norm_num), lowerIntervalCorrection_of_one_le _ (by norm_num)] at e3
  have t1 : (H.comap tubeToComplement).toFun segmentBaseToOrigin * (H.comap tubeToComplement).toFun segmentOriginToThreeBelow = (v.evalWord (chamberDirectionWord 1 1))⁻¹ * v.evalWord (chamberDirectionWord 1 0) := by
    rw [← Holonomy.map_trans]
    exact hv.toFun_eq_of_mem_chamberSlitSet 1 1 0 ((segmentBaseToOrigin.trans segmentOriginToThreeBelow).map tubeToComplement.continuous) (tubeToComplement_base_mem_imaginaryDirectionTube _) (tubeToComplement_threeBelow_mem_imaginaryDirectionTube _)
      (path_trans_mem_of_forall_mem segmentBaseToOrigin segmentOriginToThreeBelow (tubeToComplement ⁻¹' chamberSlitSet 1) tubeToComplement_segmentBaseToOrigin_mem tubeToComplement_segmentOriginToThreeBelow_mem)
  have t2 : (H.comap tubeToComplement).toFun segmentThreeBelowToThree * (H.comap tubeToComplement).toFun segmentThreeToBase = (v.evalWord (chamberDirectionWord 0 0))⁻¹ * v.evalWord (chamberDirectionWord 0 1) := by
    rw [← Holonomy.map_trans]
    exact hv.toFun_eq_of_mem_chamberSlitSet 0 0 1 ((segmentThreeBelowToThree.trans segmentThreeToBase).map tubeToComplement.continuous) (tubeToComplement_threeBelow_mem_imaginaryDirectionTube _) (tubeToComplement_base_mem_imaginaryDirectionTube _)
      (path_trans_mem_of_forall_mem segmentThreeBelowToThree segmentThreeToBase (tubeToComplement ⁻¹' chamberSlitSet 0) tubeToComplement_segmentThreeBelowToThree_mem tubeToComplement_segmentThreeToBase_mem)
  have := prod_four_eq_of_cyclic_conj _ _ _ _ _ _ _ _ _ _ _ _ hg₀ e1 e2 e3 e4
  rw [t1, t2] at this
  simpa using this

theorem mu_eq_evalWord_mul :
    μ = ((v.evalWord (chamberDirectionWord 9 1))⁻¹ * v.evalWord (chamberDirectionWord 9 3)) * ((v.evalWord (chamberDirectionWord 0 3))⁻¹ * v.evalWord (chamberDirectionWord 0 1)) := by
  have e1 : ((H.comap tubeToComplement).gaugeTransform g₀).toFun angleArcHalfPiToThreeHalfPi = μ ^ (⌊(Real.pi / 2 + Real.pi) / (2 * Real.pi)⌋ -
      ⌊(Real.pi / 2) / (2 * Real.pi)⌋) := toFun_angleArcPath_of_im_nonneg htab _ _ _ _ _ _ (by norm_num)
  have e2 : ((H.comap tubeToComplement).gaugeTransform g₀).toFun angleArcThreeHalfPiToFiveHalfPi = μ ^ (⌊(Real.pi / 2 + 2 * Real.pi) / (2 * Real.pi)⌋ -
      ⌊(Real.pi / 2 + Real.pi) / (2 * Real.pi)⌋) := toFun_angleArcPath_of_im_nonneg htab _ _ _ _ _ _ (by norm_num)
  rw [floor_div_two_pi_eq _ (3 / 4) 0 (by ring) (by norm_num), floor_div_two_pi_eq _ (1 / 4) 0 (by ring) (by norm_num)] at e1
  rw [floor_div_two_pi_eq _ (5 / 4) 1 (by ring) (by norm_num), floor_div_two_pi_eq _ (3 / 4) 0 (by ring) (by norm_num)] at e2
  have t1 : (H.comap tubeToComplement).toFun angleArcHalfPiToThreeHalfPi = (v.evalWord (chamberDirectionWord 9 1))⁻¹ * v.evalWord (chamberDirectionWord 9 3) :=
    hv.toFun_eq_of_mem_chamberSlitSet 9 1 3 (angleArcHalfPiToThreeHalfPi.map tubeToComplement.continuous) (tubeToComplement_base_mem_imaginaryDirectionTube _) tubeToComplement_base_threeHalfPi_mem_imaginaryDirectionTube tubeToComplement_angleArcHalfPiToThreeHalfPi_mem
  have t2 : (H.comap tubeToComplement).toFun angleArcThreeHalfPiToFiveHalfPi = (v.evalWord (chamberDirectionWord 0 3))⁻¹ * v.evalWord (chamberDirectionWord 0 1) :=
    hv.toFun_eq_of_mem_chamberSlitSet 0 3 1 (angleArcThreeHalfPiToFiveHalfPi.map tubeToComplement.continuous) tubeToComplement_base_threeHalfPi_mem_imaginaryDirectionTube (tubeToComplement_base_mem_imaginaryDirectionTube _) tubeToComplement_angleArcThreeHalfPiToFiveHalfPi_mem
  have := prod_two_eq_of_cyclic_conj _ _ _ _ _ _ hg₀ e1 e2
  rw [t1, t2] at this
  simpa using this

end

end FaceThreeFiveTube

open FaceThreeFiveTube in
set_option maxRecDepth 100000 in
theorem pantsTableFaceThreeFive_of_hasPantsTableGauge [Fact HasPantsTableGauge] : PantsTableFaceThreeFive := by
  have hρc : ContinuousOn verticalTubeRadius {w | w ≠ 1 ∧ w ≠ -1} := by
    unfold verticalTubeRadius; exact (continuous_const.div (by fun_prop) (fun w => by positivity)).continuousOn
  have hρp : ∀ w : ℂ, w ≠ 1 → w ≠ -1 → 0 < verticalTubeRadius w := fun w _ _ => by unfold verticalTubeRadius; positivity
  refine ⟨tubeToComplement, fun p => rfl, ?_⟩
  intro G _ H v hv
  obtain ⟨g₀, α, β, μ, hg₀, htab, hS⟩ := (Fact.out : HasPantsTableGauge) verticalTubeRadius hρc hρp G (H.comap tubeToComplement) basePoint
  have hA : ∀ p, g₀ p ∈ v.vertexSubgroup := hS v.vertexSubgroup (fun _ _ γ => hv.toFun_mem_vertexSubgroup _)
  have ha : v.first ∈ v.vertexSubgroup := by simpa using v.letterValue_mem_vertexSubgroup 1
  refine ⟨fun p => v.first * g₀ p, fun p => v.vertexSubgroup.mul_mem ha (hA p), ?_⟩
  have hc := isPantsTable_conj ((H.comap tubeToComplement).gaugeTransform g₀) ((H.comap tubeToComplement).gaugeTransform fun p => v.first * g₀ p) v.first α β μ
    (fun γ => by simp only [Holonomy.gaugeTransform]; group) htab
  have wα : v.evalWord [4, 5, 2] = v.first * α * v.first⁻¹ := by
    rw [alpha_eq_evalWord_mul hv hg₀ htab, hv.satisfiesPureMappingClassRelations.evalWord_eq_of_normalForm_eq (w' := [1] ++ wordInv (chamberDirectionWord 3 1) ++ chamberDirectionWord 3 0 ++
      wordInv (chamberDirectionWord 1 0) ++ chamberDirectionWord 1 1 ++ [-1]) (by decide)]
    simp only [FiveTuple.evalWord_append, FiveTuple.evalWord_wordInv, FiveTuple.evalWord_cons, FiveTuple.evalWord_nil, FiveTuple.letterValue_one,
      FiveTuple.letterValue_neg_one, mul_one]
    group
  have wβ : v.evalWord [-2, -5, -4, 5, -1] = v.first * β * v.first⁻¹ := by
    rw [beta_eq_evalWord_mul hv hg₀ htab, hv.satisfiesPureMappingClassRelations.evalWord_eq_of_normalForm_eq (w' := [1] ++ wordInv (chamberDirectionWord 1 1) ++ chamberDirectionWord 1 0 ++
      wordInv (chamberDirectionWord 0 0) ++ chamberDirectionWord 0 1 ++ [-1]) (by decide)]
    simp only [FiveTuple.evalWord_append, FiveTuple.evalWord_wordInv, FiveTuple.evalWord_cons, FiveTuple.evalWord_nil, FiveTuple.letterValue_one,
      FiveTuple.letterValue_neg_one, mul_one]
    group
  have wμ : v.evalWord [-5] = v.first * μ * v.first⁻¹ := by
    rw [mu_eq_evalWord_mul hv hg₀ htab, hv.satisfiesPureMappingClassRelations.evalWord_eq_of_normalForm_eq (w' := [1] ++ wordInv (chamberDirectionWord 9 1) ++ chamberDirectionWord 9 3 ++
      wordInv (chamberDirectionWord 0 3) ++ chamberDirectionWord 0 1 ++ [-1]) (by decide)]
    simp only [FiveTuple.evalWord_append, FiveTuple.evalWord_wordInv, FiveTuple.evalWord_cons, FiveTuple.evalWord_nil, FiveTuple.letterValue_one,
      FiveTuple.letterValue_neg_one, mul_one]
    group
  rw [wα, wβ, wμ]
  exact hc

instance instFactPantsTableFaceThreeFive [Fact HasPantsTableGauge] : Fact PantsTableFaceThreeFive := ⟨pantsTableFaceThreeFive_of_hasPantsTableGauge⟩

end FourManifoldQuotient
