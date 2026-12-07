import FourManifoldQuotient.CellHolonomy.FaceTwoFiveTubeArcMembership

open Set Complex Real

namespace FourManifoldQuotient
namespace FaceTwoFiveTube

variable {G : Type} [Group G]

noncomputable def pathZeroToNegTwoUpper : Path pointZeroAngleHalfPi pointNegTwoAngleHalfPi :=
  tubePath (fun t => -2 * t) (fun t => t * (1 - t)) (fun _ => π / 2) (by fun_prop) (by fun_prop)
    (by fun_prop) tubePoint_upper_arc_to_neg_two_mem_pantsTube pointZeroAngleHalfPi pointNegTwoAngleHalfPi (by simp [tubePoint, pointZeroAngleHalfPi]) (by simp [tubePoint, pointNegTwoAngleHalfPi])

noncomputable def pathNegTwoToZeroLower : Path pointNegTwoAngleHalfPi pointZeroAngleHalfPi :=
  tubePath (fun t => -2 + 2 * t) (fun t => -(t * (1 - t))) (fun _ => π / 2) (by fun_prop) (by fun_prop)
    (by fun_prop) tubePoint_lower_arc_from_neg_two_mem_pantsTube pointNegTwoAngleHalfPi pointZeroAngleHalfPi (by simp [tubePoint, pointNegTwoAngleHalfPi]) (by simp [tubePoint, pointZeroAngleHalfPi])

noncomputable def pathZeroToTwoLower : Path pointZeroAngleHalfPi pointTwoAngleHalfPi :=
  tubePath (fun t => 2 * t) (fun t => -(t * (1 - t))) (fun _ => π / 2) (by fun_prop) (by fun_prop)
    (by fun_prop) tubePoint_zeroToTwoLower_mem_pantsTube pointZeroAngleHalfPi pointTwoAngleHalfPi (by simp [tubePoint, pointZeroAngleHalfPi]) (by simp [tubePoint, pointTwoAngleHalfPi])

noncomputable def pathTwoToZeroUpper : Path pointTwoAngleHalfPi pointZeroAngleHalfPi :=
  tubePath (fun t => 2 - 2 * t) (fun t => t * (1 - t)) (fun _ => π / 2) (by fun_prop) (by fun_prop)
    (by fun_prop) tubePoint_twoToZeroUpper_mem_pantsTube pointTwoAngleHalfPi pointZeroAngleHalfPi (by simp [tubePoint, pointTwoAngleHalfPi]) (by simp [tubePoint, pointZeroAngleHalfPi])

noncomputable def angleHalfPiToThreeHalfPi : Path pointZeroAngleHalfPi pointZeroAngleThreeHalfPi :=
  tubePath (fun _ => 0) (fun _ => 0) (fun t => π / 2 + π * t) (by fun_prop) (by fun_prop)
    (by fun_prop) tubePoint_angleFromHalfPi_mem_pantsTube pointZeroAngleHalfPi pointZeroAngleThreeHalfPi (by simp [tubePoint, pointZeroAngleHalfPi])
    (by simp only [tubePoint, pointZeroAngleThreeHalfPi]; congr 3; ring)

noncomputable def angleThreeHalfPiToFiveHalfPi : Path pointZeroAngleThreeHalfPi pointZeroAngleHalfPi :=
  tubePath (fun _ => 0) (fun _ => 0) (fun t => π / 2 + π * (t + 1)) (by fun_prop) (by fun_prop)
    (by fun_prop) tubePoint_angleFromThreeHalfPi_mem_pantsTube pointZeroAngleThreeHalfPi pointZeroAngleHalfPi (by simp only [tubePoint, pointZeroAngleThreeHalfPi]; congr 3; ring)
    (by simp only [tubePoint, pointZeroAngleHalfPi]; rw [show π / 2 + π * (1 + 1) = π / 2 + 2 * π by ring,
      Circle.exp_add_two_pi])

section
variable {H : Holonomy ↥arrangementComplement G} {v : FiveTuple G} (hH : IsStandardGauge H v)
include hH

theorem comap_toFun_pathZeroToNegTwoUpper : (H.comap continuousFaceMap).toFun pathZeroToNegTwoUpper = (v.evalWord (chamberDirectionWord 5 0))⁻¹ * v.evalWord (chamberDirectionWord 5 5) :=
  toFun_comap_tubePath_of_isStandardGauge hH 5 0 5 _ _ _ _ _ _ tubePoint_upper_arc_to_neg_two_mem_pantsTube _ _ _ _ faceMap_upper_arc_to_neg_two_mem_chamberSlitSet faceMap_pointZeroAngleHalfPi_mem_imaginaryDirectionTube faceMap_pointNegTwoAngleHalfPi_mem_imaginaryDirectionTube
theorem comap_toFun_pathNegTwoToZeroLower : (H.comap continuousFaceMap).toFun pathNegTwoToZeroLower = (v.evalWord (chamberDirectionWord 2 5))⁻¹ * v.evalWord (chamberDirectionWord 2 0) :=
  toFun_comap_tubePath_of_isStandardGauge hH 2 5 0 _ _ _ _ _ _ tubePoint_lower_arc_from_neg_two_mem_pantsTube _ _ _ _ continuousFaceMap_negTwoToZeroLower_mem_chamberSlitSet faceMap_pointNegTwoAngleHalfPi_mem_imaginaryDirectionTube faceMap_pointZeroAngleHalfPi_mem_imaginaryDirectionTube
theorem comap_toFun_pathZeroToTwoLower : (H.comap continuousFaceMap).toFun pathZeroToTwoLower = (v.evalWord (chamberDirectionWord 1 0))⁻¹ * v.evalWord (chamberDirectionWord 1 1) :=
  toFun_comap_tubePath_of_isStandardGauge hH 1 0 1 _ _ _ _ _ _ tubePoint_zeroToTwoLower_mem_pantsTube _ _ _ _ continuousFaceMap_zeroToTwoLower_mem_chamberSlitSet faceMap_pointZeroAngleHalfPi_mem_imaginaryDirectionTube faceMap_pointTwoAngleHalfPi_mem_imaginaryDirectionTube
theorem comap_toFun_pathTwoToZeroUpper : (H.comap continuousFaceMap).toFun pathTwoToZeroUpper = (v.evalWord (chamberDirectionWord 3 1))⁻¹ * v.evalWord (chamberDirectionWord 3 0) :=
  toFun_comap_tubePath_of_isStandardGauge hH 3 1 0 _ _ _ _ _ _ tubePoint_twoToZeroUpper_mem_pantsTube _ _ _ _ continuousFaceMap_twoToZeroUpper_mem_chamberSlitSet faceMap_pointTwoAngleHalfPi_mem_imaginaryDirectionTube faceMap_pointZeroAngleHalfPi_mem_imaginaryDirectionTube
theorem comap_toFun_angleHalfPiToThreeHalfPi : (H.comap continuousFaceMap).toFun angleHalfPiToThreeHalfPi = (v.evalWord (chamberDirectionWord 10 0))⁻¹ * v.evalWord (chamberDirectionWord 10 3) :=
  toFun_comap_tubePath_of_isStandardGauge hH 10 0 3 _ _ _ _ _ _ tubePoint_angleFromHalfPi_mem_pantsTube _ _ _ _ continuousFaceMap_angleFromHalfPi_mem_chamberSlitSet faceMap_pointZeroAngleHalfPi_mem_imaginaryDirectionTube faceMap_pointZeroAngleThreeHalfPi_mem_imaginaryDirectionTube
theorem comap_toFun_angleThreeHalfPiToFiveHalfPi : (H.comap continuousFaceMap).toFun angleThreeHalfPiToFiveHalfPi = (v.evalWord (chamberDirectionWord 4 3))⁻¹ * v.evalWord (chamberDirectionWord 4 0) :=
  toFun_comap_tubePath_of_isStandardGauge hH 4 3 0 _ _ _ _ _ _ tubePoint_angleFromThreeHalfPi_mem_pantsTube _ _ _ _ continuousFaceMap_angleFromThreeHalfPi_mem_chamberSlitSet faceMap_pointZeroAngleThreeHalfPi_mem_imaginaryDirectionTube faceMap_pointZeroAngleHalfPi_mem_imaginaryDirectionTube
end

theorem angleTurns_angleLift_halfPiToThreeHalfPi : angleTurns (angleLift (fun t => π / 2 + π * t) (by fun_prop)) = 0 := by
  simp only [angleTurns, angleLift, ContinuousMap.coe_mk, Set.Icc.coe_one, Set.Icc.coe_zero]
  rw [show (π / 2 + π * 1) / (2 * π) = 3 / 4 by field_simp; ring,
    show (π / 2 + π * 0) / (2 * π) = 1 / 4 by field_simp; ring]
  norm_num

theorem angleTurns_angleLift_threeHalfPiToFiveHalfPi : angleTurns (angleLift (fun t => π / 2 + π * (t + 1)) (by fun_prop)) = 1 := by
  simp only [angleTurns, angleLift, ContinuousMap.coe_mk, Set.Icc.coe_one, Set.Icc.coe_zero]
  rw [show (π / 2 + π * (1 + 1)) / (2 * π) = 5 / 4 by field_simp; ring,
    show (π / 2 + π * (0 + 1)) / (2 * π) = 3 / 4 by field_simp; ring]
  norm_num

section
variable {K : Holonomy ↥(pantsTube verticalTubeRadius) G} {α β μ : G} (hK : IsPantsTable K α β μ)
include hK

theorem toFun_pathZeroToNegTwoUpper_eq_one : K.toFun pathZeroToNegTwoUpper = 1 := by
  rw [pathZeroToNegTwoUpper, toFun_tubePath_of_forall_nonneg hK, angleTurns_angleLift_const, zpow_zero]
  intro t; try dsimp only
  nlinarith [t.2.1, t.2.2]
theorem toFun_pathNegTwoToZeroLower : K.toFun pathNegTwoToZeroLower = α := by
  rw [pathNegTwoToZeroLower, toFun_tubePath_of_forall_nonpos hK, angleTurns_angleLift_const, zpow_zero]
  · norm_num [lowerIntervalCorrection, pointZeroAngleHalfPi, pointNegTwoAngleHalfPi, tubePoint]
  · intro t; try dsimp only
    nlinarith [t.2.1, t.2.2]
theorem toFun_pathZeroToTwoLower : K.toFun pathZeroToTwoLower = β := by
  rw [pathZeroToTwoLower, toFun_tubePath_of_forall_nonpos hK, angleTurns_angleLift_const, zpow_zero]
  · norm_num [lowerIntervalCorrection, pointZeroAngleHalfPi, pointTwoAngleHalfPi, tubePoint]
  · intro t; try dsimp only
    nlinarith [t.2.1, t.2.2]
theorem toFun_pathTwoToZeroUpper_eq_one : K.toFun pathTwoToZeroUpper = 1 := by
  rw [pathTwoToZeroUpper, toFun_tubePath_of_forall_nonneg hK, angleTurns_angleLift_const, zpow_zero]
  intro t; try dsimp only
  nlinarith [t.2.1, t.2.2]
theorem toFun_angleHalfPiToThreeHalfPi_eq_one : K.toFun angleHalfPiToThreeHalfPi = 1 := by
  rw [angleHalfPiToThreeHalfPi, toFun_tubePath_of_forall_nonneg hK, angleTurns_angleLift_halfPiToThreeHalfPi, zpow_zero]
  intro t; exact le_rfl
theorem toFun_angleThreeHalfPiToFiveHalfPi : K.toFun angleThreeHalfPiToFiveHalfPi = μ := by
  rw [angleThreeHalfPiToFiveHalfPi, toFun_tubePath_of_forall_nonneg hK, angleTurns_angleLift_threeHalfPiToFiveHalfPi, zpow_one]
  intro t; exact le_rfl
end

end FaceTwoFiveTube
end FourManifoldQuotient
