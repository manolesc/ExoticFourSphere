import FourManifoldQuotient.CellHolonomy.FaceGaugeJumps

open Set unitInterval FaceGroupPresentation

namespace FourManifoldQuotient
namespace TubePathHolonomy

theorem mul_mul_inv_eq_of_eq_inv_mul_mul {G : Type} [Group G] {J x y : G} (h : x = J⁻¹ * y * J) : J * x * J⁻¹ = y := by
  rw [h]; group

theorem eq_conj_of_eq_inv_mul_of_one_eq {G : Type} [Group G] {J0 J2 J3 Jm α β : G} (e2 : J2 = J0) (e3 : J2 = J3)
    (e4 : α = J0⁻¹ * Jm) (e5 : 1 = Jm⁻¹ * β * J3) : β = J2 * α * J2⁻¹ := by
  calc β = Jm * (Jm⁻¹ * β * J3) * J3⁻¹ := by group
    _ = Jm * J3⁻¹ := by rw [← e5]; group
    _ = J0 * (J0⁻¹ * Jm) * J3⁻¹ := by group
    _ = J2 * α * J2⁻¹ := by rw [← e4, ← e2, ← e3]

theorem eq_conj_inv_mul_inv_of_inv_eq {G : Type} [Group G] {J0 J2 Jm3 Jm α1 β1 α4 : G} (e2 : J2 = J0) (e1 : J2 = Jm3)
    (e4 : α1 = J0⁻¹ * Jm) (e6 : β1⁻¹ = Jm3⁻¹ * α4 * Jm) : α4 = J2 * (β1⁻¹ * α1⁻¹) * J2⁻¹ := by
  have em : Jm = J2 * α1 := by rw [e4, e2]; group
  calc α4 = Jm3 * (Jm3⁻¹ * α4 * Jm) * Jm⁻¹ := by group
    _ = Jm3 * β1⁻¹ * Jm⁻¹ := by rw [← e6]
    _ = J2 * (β1⁻¹ * α1⁻¹) * J2⁻¹ := by rw [em, ← e1]; group

theorem isAdmissibleBasePath_segmentPath_twoI_negThree : IsAdmissibleBasePath (segmentPath (2 * Complex.I) (-3)) := isAdmissibleBasePath_segmentPath_of_bounds fun s h0 h1 => by
  norm_num; refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
theorem isAdmissibleBasePath_segmentPath_twoI_zero : IsAdmissibleBasePath (segmentPath (2 * Complex.I) 0) := isAdmissibleBasePath_segmentPath_of_bounds fun s h0 h1 => by
  norm_num; refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
theorem isAdmissibleBasePath_segmentPath_twoI_three : IsAdmissibleBasePath (segmentPath (2 * Complex.I) 3) := isAdmissibleBasePath_segmentPath_of_bounds fun s h0 h1 => by
  norm_num; refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
theorem isAdmissibleBasePath_segmentPath_zero_negTwoI : IsAdmissibleBasePath (segmentPath 0 (-2 * Complex.I)) := isAdmissibleBasePath_segmentPath_of_bounds fun s h0 h1 => by
  norm_num; refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
theorem isAdmissibleBasePath_segmentPath_negTwoI_three : IsAdmissibleBasePath (segmentPath (-2 * Complex.I) 3) := isAdmissibleBasePath_segmentPath_of_bounds fun s h0 h1 => by
  norm_num; refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
theorem isAdmissibleBasePath_segmentPath_negThree_negTwoI : IsAdmissibleBasePath (segmentPath (-3) (-2 * Complex.I)) := isAdmissibleBasePath_segmentPath_of_bounds fun s h0 h1 => by
  norm_num; refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
theorem isAdmissibleBasePath_segmentPath_twoI_twoI : IsAdmissibleBasePath (segmentPath (2 * Complex.I) (2 * Complex.I)) := isAdmissibleBasePath_segmentPath_of_bounds fun s h0 h1 => by
  norm_num

theorem im_nonneg_segmentPath_twoI_negThree (t : I) : 0 ≤ (segmentPath (2 * Complex.I) (-3) t).im := by
  rw [segmentPath_im]; norm_num; nlinarith [t.2.1, t.2.2]
theorem im_nonneg_segmentPath_twoI_zero (t : I) : 0 ≤ (segmentPath (2 * Complex.I) 0 t).im := by
  rw [segmentPath_im]; norm_num; nlinarith [t.2.1, t.2.2]
theorem im_nonneg_segmentPath_twoI_three (t : I) : 0 ≤ (segmentPath (2 * Complex.I) 3 t).im := by
  rw [segmentPath_im]; norm_num; nlinarith [t.2.1, t.2.2]
theorem im_nonpos_segmentPath_zero_negTwoI (t : I) : (segmentPath 0 (-2 * Complex.I) t).im ≤ 0 := by
  rw [segmentPath_im]; norm_num; nlinarith [t.2.1, t.2.2]
theorem im_nonpos_segmentPath_negTwoI_three (t : I) : (segmentPath (-2 * Complex.I) 3 t).im ≤ 0 := by
  rw [segmentPath_im]; norm_num; nlinarith [t.2.1, t.2.2]
theorem im_nonpos_segmentPath_negThree_negTwoI (t : I) : (segmentPath (-3) (-2 * Complex.I) t).im ≤ 0 := by
  rw [segmentPath_im]; norm_num; nlinarith [t.2.1, t.2.2]
theorem im_nonneg_segmentPath_twoI_twoI (t : I) : 0 ≤ (segmentPath (2 * Complex.I) (2 * Complex.I) t).im := by
  rw [segmentPath_im]; norm_num

theorem im_neg_two_mul_I_neg : (-2 * Complex.I).im < 0 := by norm_num

end TubePathHolonomy

open TubePathHolonomy

theorem jumpRelationsFourFive_of_pantsTables [Fact PantsTableFaceOneFive] [Fact PantsTableFaceFourFive] [Fact HolonomyAdmitsStandardGauge] : JumpRelationsFourFive := by
  intro X _ _ c S G _ D
  obtain ⟨⟨fj, hfj⟩, -, -⟩ := (Fact.out : HolonomyAdmitsStandardGauge)
  have hH : IsStandardGauge (D.holonomy.comap fj) D.tuple := D.isStandardHolonomy.isStandardGauge_comap fj hfj
  obtain ⟨f4, hf4, h4⟩ := (Fact.out : PantsTableFaceFourFive)
  obtain ⟨g₄, hg₄, P4⟩ := h4 G (D.holonomy.comap fj) D.tuple hH
  obtain ⟨f1, hf1, h1⟩ := (Fact.out : PantsTableFaceOneFive)
  obtain ⟨g1, hg1, P1⟩ := h1 G (D.holonomy.comap fj) D.tuple hH
  have k := holonomy_tubePath_subThreeDivAddOneComp_eq S D fj f4 f1 g₄ g1 hfj hf4 hf1
  let J : ℂ → G := fun w => jumpInFaceGauges S D fj f4 f1 g₄ g1 (mk S.margin w 1) (mk S.margin (subThreeDivAddOne w) 1)
  have upE : ∀ w0 w1, ∀ hs : IsAdmissibleBasePath (segmentPath w0 w1), (∀ t, 0 ≤ (segmentPath w0 w1 t).im) → J w0 = J w1 := by
    intro w0 w1 hs him
    have e := k (segmentPath w0 w1) zeroAngle hs
    rw [holonomy_tubePath_of_im_nonneg S.margin_pos S.margin_lt P1 (subThreeDivAddOneComp (segmentPath w0 w1) (fun t => (hs t).2.1.2.1)) zeroAngle
      (fun t => (hs t).2.2) (fun t => im_subThreeDivAddOne_nonneg (him t)),
      holonomy_tubePath_of_im_nonneg S.margin_pos S.margin_lt P4 (segmentPath w0 w1) zeroAngle (fun t => (hs t).2.1) him] at e
    simp only [segmentPath_zero, segmentPath_one, exp_zeroAngle, angleTurns_zeroAngle, zpow_zero, mul_one] at e
    exact inv_mul_eq_one.mp e.symm
  have lowE : ∀ w0 w1, ∀ hs : IsAdmissibleBasePath (segmentPath w0 w1), (∀ t, (segmentPath w0 w1 t).im ≤ 0) →
      (lowerIntervalCorrection (D.tuple.evalWord [2]) (D.tuple.evalWord [-2, 3, -1, -4, -3]) (subThreeDivAddOne w0))⁻¹ *
        lowerIntervalCorrection (D.tuple.evalWord [2]) (D.tuple.evalWord [-2, 3, -1, -4, -3]) (subThreeDivAddOne w1) =
      (J w0)⁻¹ * ((lowerIntervalCorrection (D.tuple.evalWord [-1, -5, -4, -3, -2]) (D.tuple.evalWord [2]) w0)⁻¹ *
        lowerIntervalCorrection (D.tuple.evalWord [-1, -5, -4, -3, -2]) (D.tuple.evalWord [2]) w1) * J w1 := by
    intro w0 w1 hs him
    have e := k (segmentPath w0 w1) zeroAngle hs
    rw [holonomy_tubePath_of_im_nonpos S.margin_pos S.margin_lt P1 (subThreeDivAddOneComp (segmentPath w0 w1) (fun t => (hs t).2.1.2.1)) zeroAngle
      (fun t => (hs t).2.2) (fun t => im_subThreeDivAddOne_nonpos (him t)),
      holonomy_tubePath_of_im_nonpos S.margin_pos S.margin_lt P4 (segmentPath w0 w1) zeroAngle (fun t => (hs t).2.1) him] at e
    simp only [subThreeDivAddOneComp_apply, segmentPath_zero, segmentPath_one, exp_zeroAngle, angleTurns_zeroAngle, zpow_zero, mul_one] at e
    exact e
  have eL := k (segmentPath (2 * Complex.I) (2 * Complex.I)) fullTurnAngle isAdmissibleBasePath_segmentPath_twoI_twoI
  rw [holonomy_tubePath_of_im_nonneg S.margin_pos S.margin_lt P1 (subThreeDivAddOneComp (segmentPath (2 * Complex.I) (2 * Complex.I))
      (fun t => (isAdmissibleBasePath_segmentPath_twoI_twoI t).2.1.2.1)) fullTurnAngle (fun t => (isAdmissibleBasePath_segmentPath_twoI_twoI t).2.2) (fun t => im_subThreeDivAddOne_nonneg (im_nonneg_segmentPath_twoI_twoI t)),
    holonomy_tubePath_of_im_nonneg S.margin_pos S.margin_lt P4 (segmentPath (2 * Complex.I) (2 * Complex.I)) fullTurnAngle
      (fun t => (isAdmissibleBasePath_segmentPath_twoI_twoI t).2.1) im_nonneg_segmentPath_twoI_twoI] at eL
  simp only [segmentPath_zero, segmentPath_one, exp_fullTurnAngle_zero, exp_fullTurnAngle_one, angleTurns_fullTurnAngle, zpow_one] at eL
  have E1 := upE _ _ isAdmissibleBasePath_segmentPath_twoI_negThree im_nonneg_segmentPath_twoI_negThree
  have E2 := upE _ _ isAdmissibleBasePath_segmentPath_twoI_zero im_nonneg_segmentPath_twoI_zero
  have E3 := upE _ _ isAdmissibleBasePath_segmentPath_twoI_three im_nonneg_segmentPath_twoI_three
  have E4 := lowE _ _ isAdmissibleBasePath_segmentPath_zero_negTwoI im_nonpos_segmentPath_zero_negTwoI
  rw [subThreeDivAddOne_zero, lowerIntervalCorrection_neg_three, lowerIntervalCorrection_of_im_neg _ _ im_subThreeDivAddOne_neg_two_mul_I_neg, lowerIntervalCorrection_zero, lowerIntervalCorrection_of_im_neg _ _ im_neg_two_mul_I_neg] at E4
  simp only [inv_inv, mul_one, inv_one] at E4
  have E5 := lowE _ _ isAdmissibleBasePath_segmentPath_negTwoI_three im_nonpos_segmentPath_negTwoI_three
  rw [subThreeDivAddOne_three, lowerIntervalCorrection_of_im_neg _ _ im_subThreeDivAddOne_neg_two_mul_I_neg, lowerIntervalCorrection_zero, lowerIntervalCorrection_of_im_neg _ _ im_neg_two_mul_I_neg, lowerIntervalCorrection_three] at E5
  simp only [inv_one, one_mul, mul_one] at E5
  have E6 := lowE _ _ isAdmissibleBasePath_segmentPath_negThree_negTwoI im_nonpos_segmentPath_negThree_negTwoI
  rw [subThreeDivAddOne_neg_three, lowerIntervalCorrection_three, lowerIntervalCorrection_of_im_neg _ _ im_subThreeDivAddOne_neg_two_mul_I_neg, lowerIntervalCorrection_neg_three, lowerIntervalCorrection_of_im_neg _ _ im_neg_two_mul_I_neg] at E6
  simp only [inv_inv, mul_one] at E6
  have ev2 : D.tuple.evalWord [2] = D.tuple.second := by simp [FiveTuple.evalWord]
  have ev3 : D.tuple.evalWord [3] = D.tuple.third := by simp [FiveTuple.evalWord]
  have ev345 : D.tuple.evalWord [3, 4, 5] = (twistFourFive D.tuple.third D.tuple.fourth D.tuple.fifth)⁻¹ := by
    simp [FiveTuple.evalWord, twistFourFive, mul_assoc]
  have hb1 : (D.tuple.evalWord [-2, 3, -1, -4, -3])⁻¹ * (D.tuple.evalWord [2])⁻¹ =
      twistThreeFour D.tuple.first D.tuple.third D.tuple.fourth * D.tuple.third⁻¹ := by
    simp [FiveTuple.evalWord, twistThreeFour, mul_assoc]
  have ha4 : D.tuple.evalWord [-1, -5, -4, -3, -2] = twistOneThreeInFaceFourFive D.tuple.first D.tuple.second D.tuple.third D.tuple.fourth D.tuple.fifth := by
    simp [FiveTuple.evalWord, twistOneThreeInFaceFourFive, twistFourFive]; group
  have g0 := isAdmissibleBasePath_segmentPath_twoI_negThree 0
  rw [segmentPath_zero] at g0
  obtain ⟨z0, ha, hb, -⟩ := S.faceGluingFourFive_has_middle (2 * Complex.I) g0.1 1
  have hq := mem_pantsTube_of_isRegularBasePoint S.margin_pos S.margin_lt g0.2.1 1
  have hq' := mem_pantsTube_of_isRegularBasePoint S.margin_pos S.margin_lt g0.2.2 1
  have pa : tubeAtInfinitySub S.margin (2 * Complex.I) 1 = (fj (f4 (mk S.margin (2 * Complex.I) 1))).1 := by
    rw [hfj, hf4, mk_val hq]; rfl
  have pb : tubeNearZeroOne S.margin (subThreeDivAddOne (2 * Complex.I)) 1 = (fj (f1 (mk S.margin (subThreeDivAddOne (2 * Complex.I)) 1))).1 := by
    rw [hfj, hf1, mk_val hq']; rfl
  refine ⟨(J (2 * Complex.I))⁻¹, jumpsInDoubleCoset_of_jump_eq_mul S D S.faceGluingFourFive _ z0 (g₄ (mk S.margin (2 * Complex.I) 1))⁻¹
    (g1 (mk S.margin (subThreeDivAddOne (2 * Complex.I)) 1)) (D.tuple.vertexSubgroup.inv_mem (hg₄ _)) (hg1 _) ?_, ?_, ?_, ?_⟩
  · rw [ha, hb, pa, pb, inv_inv]
    simp only [J, jumpInFaceGauges]
    group
  · rw [inv_inv]
    rw [ev3, ev345] at eL
    exact mul_mul_inv_eq_of_eq_inv_mul_mul eL
  · rw [inv_inv]
    have := eq_conj_of_eq_inv_mul_of_one_eq E2 E3 E4 E5
    rw [ev2] at this
    exact this.symm
  · rw [inv_inv]
    have := eq_conj_inv_mul_inv_of_inv_eq E2 E1 E4 E6
    rw [hb1, ha4] at this
    exact this.symm

instance instFactRelationOfFaceTablesOfHolonomy [Fact PantsTableFaceOneFive] [Fact PantsTableFaceFourFive] [Fact HolonomyAdmitsStandardGauge] :
    Fact JumpRelationsFourFive := ⟨jumpRelationsFourFive_of_pantsTables⟩

end FourManifoldQuotient
