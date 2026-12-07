import FourManifoldQuotient.CellHolonomy.FaceTwoFourTubeLoopPaths

open Set unitInterval Complex

noncomputable section

namespace FourManifoldQuotient
namespace FaceTwoFourTube

variable {G : Type} [Group G]

theorem toFun_liftPath_eq_one_of_im_nonneg {K : Holonomy ↥(pantsTube horizontalTubeRadius) G} {α β μ : G} (hP : IsPantsTable K α β μ) {a b : ℂ} (c : Path a b)
    (hc : ∀ t, IsFarFromPlusMinusOne (c t)) (him : ∀ t, 0 ≤ (c t).im) : K.toFun (liftPath baseAngle c hc) = 1 := by
  have := hP.holonomy_eq_of_upperHalfPlane (liftPath baseAngle c hc) (ContinuousMap.const I (Real.pi / 2)) (fun t => rfl)
    (fun t => him t)
  rw [this]
  simp [angleTurns]

theorem toFun_liftPath_of_im_nonpos {K : Holonomy ↥(pantsTube horizontalTubeRadius) G} {α β μ : G} (hP : IsPantsTable K α β μ) {a b : ℂ} (c : Path a b)
    (hc : ∀ t, IsFarFromPlusMinusOne (c t)) (him : ∀ t, (c t).im ≤ 0) :
    K.toFun (liftPath baseAngle c hc) = (lowerIntervalCorrection α β a)⁻¹ * lowerIntervalCorrection α β b := by
  have := hP.holonomy_eq_of_lowerHalfPlane (liftPath baseAngle c hc) (ContinuousMap.const I (Real.pi / 2)) (fun t => rfl)
    (fun t => him t)
  rw [this]
  simp only [angleTurns, ContinuousMap.const_apply, sub_self, zpow_zero, mul_one]
  rfl

theorem lowerIntervalCorrection_eq_ite (α β : G) (x y : ℝ) :
    lowerIntervalCorrection α β ((x : ℂ) + (y : ℂ) * Complex.I) =
      if y < 0 then 1 else if x < -1 then α⁻¹ else if x < 1 then 1 else β := by
  simp [lowerIntervalCorrection]

theorem toFun_liftPath_baseAngle_of_im_nonpos {K : Holonomy ↥(pantsTube horizontalTubeRadius) G} {α β μ : G} (hP : IsPantsTable K α β μ) {a b : ℂ} (c : Path a b)
    (hc : ∀ t, IsFarFromPlusMinusOne (c t)) (him : ∀ t, (c t).im ≤ 0) {r : G}
    (hr : (lowerIntervalCorrection α β a)⁻¹ * lowerIntervalCorrection α β b = r) : K.toFun (liftPath baseAngle c hc) = r :=
  (toFun_liftPath_of_im_nonpos hP c hc him).trans hr

def arcAngleLift (θa θb : ℝ) : C(I, ℝ) := ⟨fun t => θa + (t : ℝ) * (θb - θa), by fun_prop⟩

theorem angleTurns_arcAngleLift (θa θb : ℝ) :
    angleTurns (arcAngleLift θa θb) = ⌊θb / (2 * Real.pi)⌋ - ⌊θa / (2 * Real.pi)⌋ := by
  simp [angleTurns, arcAngleLift]

theorem toFun_angleArc {K : Holonomy ↥(pantsTube horizontalTubeRadius) G} {α β μ : G} (hP : IsPantsTable K α β μ) (θa θb : ℝ) :
    K.toFun (angleArc θa θb) = μ ^ angleTurns (arcAngleLift θa θb) :=
  hP.holonomy_eq_of_upperHalfPlane (angleArc θa θb) (arcAngleLift θa θb) (fun t => rfl)
    (fun t => by show 0 ≤ baseCenter.im; simp [baseCenter]; norm_num)

theorem floor_pi_div_two_div_two_pi : ⌊Real.pi / 2 / (2 * Real.pi)⌋ = 0 := by
  rw [show Real.pi / 2 / (2 * Real.pi) = 1 / 4 by field_simp; ring]
  exact Int.floor_eq_iff.2 ⟨by norm_num, by norm_num⟩

theorem floor_three_pi_div_two_div_two_pi : ⌊3 * Real.pi / 2 / (2 * Real.pi)⌋ = 0 := by
  rw [show 3 * Real.pi / 2 / (2 * Real.pi) = 3 / 4 by field_simp; ring]
  exact Int.floor_eq_iff.2 ⟨by norm_num, by norm_num⟩

theorem floor_five_pi_div_two_div_two_pi : ⌊5 * Real.pi / 2 / (2 * Real.pi)⌋ = 1 := by
  rw [show 5 * Real.pi / 2 / (2 * Real.pi) = 5 / 4 by field_simp; ring]
  exact Int.floor_eq_iff.2 ⟨by norm_num, by norm_num⟩

set_option maxRecDepth 100000 in
theorem normalForm_neg_five_append_wordInv : normalForm ([-5] ++ wordInv [2, 4, 1, 3]) = normalForm [-1, -2, -5, -4, -3] := by decide

set_option maxRecDepth 100000 in
theorem normalForm_two_four_one_three : normalForm [2, 4, 1, 3] = normalForm [2, 1, 3, 4] := by decide

theorem continuousOn_horizontalTubeRadius : ContinuousOn horizontalTubeRadius {w | w ≠ 1 ∧ w ≠ -1} := by
  have : Continuous horizontalTubeRadius := by unfold horizontalTubeRadius; fun_prop
  exact this.continuousOn

theorem horizontalTubeRadius_pos : ∀ w : ℂ, w ≠ 1 → w ≠ -1 → 0 < horizontalTubeRadius w := by
  intro w h1 h2
  simp only [horizontalTubeRadius, lt_min_iff]
  refine ⟨one_pos, norm_pos_iff.2 (sub_ne_zero.2 h1), norm_pos_iff.2 ?_⟩
  intro h; apply h2; exact eq_neg_of_add_eq_zero_left h

end FaceTwoFourTube

open FaceTwoFourTube in
theorem pantsTableFaceTwoFour [Fact HasPantsTableGauge] : PantsTableFaceTwoFour := by
  refine ⟨continuousFaceMap, fun p => rfl, ?_⟩
  intro G _ H v hv
  obtain ⟨g, α, β, μ, hg1, hP, hgS⟩ :=
    (Fact.out : HasPantsTableGauge) horizontalTubeRadius continuousOn_horizontalTubeRadius horizontalTubeRadius_pos G (H.comap continuousFaceMap) basePoint
  have hgA : ∀ p, g p ∈ v.vertexSubgroup := hgS v.vertexSubgroup (fun p q γ => hv.toFun_mem_vertexSubgroup _)
  refine ⟨g, hgA, ?_⟩
  have tV : (H.comap continuousFaceMap).toFun verticalPath = v.evalWord [2, 4, 1, 3] := by
    refine (hv.toFun_eq_of_mem_chamberSlitSet 7 1 3 (verticalPath.map continuousFaceMap.continuous) faceMap_basePoint_mem_imaginaryDirectionTube faceMap_loopBreakPoint_mem_imaginaryDirectionTube faceMap_verticalPath_mem_chamberSlitSet).trans ?_
    rw [show chamberDirectionWord 7 1 = [] from rfl, show chamberDirectionWord 7 3 = [2, 4, 1, 3] from rfl]; simp
  have tA : (H.comap continuousFaceMap).toFun pathAroundMinusOne = v.evalWord [-5] := by
    refine (hv.toFun_eq_of_mem_chamberSlitSet 9 1 3 (pathAroundMinusOne.map continuousFaceMap.continuous) faceMap_basePoint_mem_imaginaryDirectionTube faceMap_loopBreakPoint_mem_imaginaryDirectionTube faceMap_pathAroundMinusOne_mem_chamberSlitSet).trans ?_
    rw [show chamberDirectionWord 9 1 = [] from rfl, show chamberDirectionWord 9 3 = [-5] from rfl]; simp
  have tB : (H.comap continuousFaceMap).toFun pathAroundPlusOne = 1 := by
    refine (hv.toFun_eq_of_mem_chamberSlitSet 0 3 1 (pathAroundPlusOne.map continuousFaceMap.continuous) faceMap_loopBreakPoint_mem_imaginaryDirectionTube faceMap_basePoint_mem_imaginaryDirectionTube faceMap_pathAroundPlusOne_mem_chamberSlitSet).trans ?_
    rw [show chamberDirectionWord 0 3 = [] from rfl, show chamberDirectionWord 0 1 = [] from rfl]; simp
  have tM1 : (H.comap continuousFaceMap).toFun angleArcToBreakPoint = v.evalWord [-1, -4, -2] := by
    refine (hv.toFun_eq_of_mem_chamberSlitSet 1 1 0 (angleArcToBreakPoint.map continuousFaceMap.continuous) faceMap_basePoint_mem_imaginaryDirectionTube faceMap_angleLoopBreakPoint_mem_imaginaryDirectionTube faceMap_angleArcToBreakPoint_mem_chamberSlitSet).trans ?_
    rw [show chamberDirectionWord 1 1 = [] from rfl, show chamberDirectionWord 1 0 = [-1, -4, -2] from rfl]; simp
  have hendVD : continuousFaceMap (tubePoint baseCenter (Circle.exp (5 * Real.pi / 2)) isFarFromPlusMinusOne_baseCenter) ∈ imaginaryDirectionTube 1 := by
    rw [tubePoint_exp_five_pi_div_two_eq_basePoint]; exact faceMap_basePoint_mem_imaginaryDirectionTube
  have tμ : (H.comap continuousFaceMap).toFun arcThreeHalfPiToFiveHalfPi = 1 := by
    refine (hv.toFun_eq_of_mem_chamberSlitSet 0 0 1 (arcThreeHalfPiToFiveHalfPi.map continuousFaceMap.continuous) faceMap_angleLoopBreakPoint_mem_imaginaryDirectionTube hendVD faceMap_arcThreeHalfPiToFiveHalfPi_mem_chamberSlitSet).trans ?_
    rw [show chamberDirectionWord 0 0 = [] from rfl, show chamberDirectionWord 0 1 = [] from rfl]; simp
  have a1 : ((H.comap continuousFaceMap).gaugeTransform g).toFun topSegmentLeft = 1 :=
    toFun_liftPath_eq_one_of_im_nonneg hP _ _ (fun t => by rw [horizontalSegment_im]; norm_num)
  have a2 : ((H.comap continuousFaceMap).gaugeTransform g).toFun leftSegmentUpper = 1 :=
    toFun_liftPath_eq_one_of_im_nonneg hP _ _ (fun t => by rw [verticalSegment_im]; nlinarith [t.2.1, t.2.2])
  have a3 : ((H.comap continuousFaceMap).gaugeTransform g).toFun leftSegmentLower = α :=
    toFun_liftPath_baseAngle_of_im_nonpos hP _ _ (fun t => by rw [verticalSegment_im]; nlinarith [t.2.1, t.2.2])
      (by rw [lowerIntervalCorrection_eq_ite, lowerIntervalCorrection_eq_ite]; norm_num)
  have a4 : ((H.comap continuousFaceMap).gaugeTransform g).toFun bottomSegmentLeft = 1 :=
    toFun_liftPath_baseAngle_of_im_nonpos hP _ _ (fun t => by rw [horizontalSegment_im]; norm_num) (by rw [lowerIntervalCorrection_eq_ite, lowerIntervalCorrection_eq_ite]; norm_num)
  have hupper : ((H.comap continuousFaceMap).gaugeTransform g).toFun centerSegmentUpper = 1 :=
    toFun_liftPath_eq_one_of_im_nonneg hP _ _ (fun t => by rw [verticalSegment_im]; nlinarith [t.2.1, t.2.2])
  have hlower : ((H.comap continuousFaceMap).gaugeTransform g).toFun centerSegmentLower = 1 :=
    toFun_liftPath_baseAngle_of_im_nonpos hP _ _ (fun t => by rw [verticalSegment_im]; nlinarith [t.2.1, t.2.2])
      (by rw [lowerIntervalCorrection_eq_ite, lowerIntervalCorrection_eq_ite]; norm_num)
  have b1 : ((H.comap continuousFaceMap).gaugeTransform g).toFun bottomSegmentRight = 1 :=
    toFun_liftPath_baseAngle_of_im_nonpos hP _ _ (fun t => by rw [horizontalSegment_im]; norm_num) (by rw [lowerIntervalCorrection_eq_ite, lowerIntervalCorrection_eq_ite]; norm_num)
  have b2 : ((H.comap continuousFaceMap).gaugeTransform g).toFun rightSegmentLower = β :=
    toFun_liftPath_baseAngle_of_im_nonpos hP _ _ (fun t => by rw [verticalSegment_im]; nlinarith [t.2.1, t.2.2])
      (by rw [lowerIntervalCorrection_eq_ite, lowerIntervalCorrection_eq_ite]; norm_num)
  have b3 : ((H.comap continuousFaceMap).gaugeTransform g).toFun rightSegmentUpper = 1 :=
    toFun_liftPath_eq_one_of_im_nonneg hP _ _ (fun t => by rw [verticalSegment_im]; nlinarith [t.2.1, t.2.2])
  have b4 : ((H.comap continuousFaceMap).gaugeTransform g).toFun topSegmentRight = 1 :=
    toFun_liftPath_eq_one_of_im_nonneg hP _ _ (fun t => by rw [horizontalSegment_im]; norm_num)
  have gV : ((H.comap continuousFaceMap).gaugeTransform g).toFun verticalPath = 1 := by
    have h : ((H.comap continuousFaceMap).gaugeTransform g).toFun (centerSegmentUpper.trans centerSegmentLower) = 1 := by
      rw [Holonomy.map_trans, hupper, hlower, one_mul]
    exact h
  have gA : ((H.comap continuousFaceMap).gaugeTransform g).toFun pathAroundMinusOne = α := by
    have h : ((H.comap continuousFaceMap).gaugeTransform g).toFun (topSegmentLeft.trans (leftSegmentUpper.trans (leftSegmentLower.trans bottomSegmentLeft))) = α := by
      rw [Holonomy.map_trans, Holonomy.map_trans, Holonomy.map_trans, a1, a2, a3, a4]
      group
    exact h
  have gB : ((H.comap continuousFaceMap).gaugeTransform g).toFun pathAroundPlusOne = β := by
    have h : ((H.comap continuousFaceMap).gaugeTransform g).toFun (bottomSegmentRight.trans (rightSegmentLower.trans (rightSegmentUpper.trans topSegmentRight))) = β := by
      rw [Holonomy.map_trans, Holonomy.map_trans, Holonomy.map_trans, b1, b2, b3, b4]
      group
    exact h
  have gM1 : ((H.comap continuousFaceMap).gaugeTransform g).toFun angleArcToBreakPoint = 1 := by
    refine (toFun_angleArc hP (Real.pi / 2) (3 * Real.pi / 2)).trans ?_
    rw [angleTurns_arcAngleLift, floor_pi_div_two_div_two_pi, floor_three_pi_div_two_div_two_pi]
    simp
  have gμ : ((H.comap continuousFaceMap).gaugeTransform g).toFun arcThreeHalfPiToFiveHalfPi = μ := by
    refine (toFun_angleArc hP (3 * Real.pi / 2) (5 * Real.pi / 2)).trans ?_
    rw [angleTurns_arcAngleLift, floor_three_pi_div_two_div_two_pi, floor_five_pi_div_two_div_two_pi]
    simp
  have hq : g loopBreakPoint = v.evalWord [2, 4, 1, 3] := by
    have u : g basePoint * (H.comap continuousFaceMap).toFun verticalPath * (g loopBreakPoint)⁻¹ = 1 := gV
    rw [hg1, tV, one_mul, mul_inv_eq_one] at u
    exact u.symm
  have hm : g angleLoopBreakPoint = v.evalWord [-1, -4, -2] := by
    have u : g basePoint * (H.comap continuousFaceMap).toFun angleArcToBreakPoint * (g angleLoopBreakPoint)⁻¹ = 1 := gM1
    rw [hg1, tM1, one_mul, mul_inv_eq_one] at u
    exact u.symm
  have eα : α = v.evalWord [-1, -2, -5, -4, -3] := by
    have u : g basePoint * (H.comap continuousFaceMap).toFun pathAroundMinusOne * (g loopBreakPoint)⁻¹ = α := gA
    rw [hg1, tA, hq, one_mul] at u
    rw [← u, ← hv.satisfiesPureMappingClassRelations.evalWord_eq_of_normalForm_eq normalForm_neg_five_append_wordInv, FiveTuple.evalWord_append, FiveTuple.evalWord_wordInv]
  have eβ : β = v.evalWord [2, 1, 3, 4] := by
    have u : g loopBreakPoint * (H.comap continuousFaceMap).toFun pathAroundPlusOne * (g basePoint)⁻¹ = β := gB
    rw [hg1, tB, hq, mul_one, inv_one, mul_one] at u
    rw [← u]
    exact hv.satisfiesPureMappingClassRelations.evalWord_eq_of_normalForm_eq normalForm_two_four_one_three
  have eμ : μ = v.evalWord [-1, -4, -2] := by
    have hend : g (tubePoint baseCenter (Circle.exp (5 * Real.pi / 2)) isFarFromPlusMinusOne_baseCenter) = 1 := by rw [tubePoint_exp_five_pi_div_two_eq_basePoint]; exact hg1
    have u : g angleLoopBreakPoint * (H.comap continuousFaceMap).toFun arcThreeHalfPiToFiveHalfPi * (g (tubePoint baseCenter (Circle.exp (5 * Real.pi / 2)) isFarFromPlusMinusOne_baseCenter))⁻¹ = μ :=
      gμ
    rw [hend, tμ, hm, mul_one, inv_one, mul_one] at u
    exact u.symm
  subst eα eβ eμ
  exact hP

instance instFactPantsTableFaceTwoFour [Fact HasPantsTableGauge] : Fact PantsTableFaceTwoFour := ⟨pantsTableFaceTwoFour⟩

end FourManifoldQuotient

end
