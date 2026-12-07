import FourManifoldQuotient.CellHolonomy.HolonomyAlongPolarPaths

open Set unitInterval

namespace FourManifoldQuotient
namespace PolarSegmentPaths

variable (Z : SmallPointFamily) {G : Type} [Group G] {K : Holonomy ↥(pantsTube horizontalTubeRadius) G} {α β μ : G}

theorem zpow_mul_mul_zpow_eq_mul_zpow_add (c : G) (hc : Commute μ c) (k l : ℤ) : μ ^ k * (c * μ ^ l) = c * μ ^ (k + l) := by
  rw [← mul_assoc, (hc.zpow_left k).eq, mul_assoc, ← zpow_add]

theorem holonomy_fiberLoop_posPoint (hK : IsPantsTable K α β μ) : K.toFun (fiberLoop.map Z.tubeMapOfPosPoint.continuous) = μ := by
  rw [holonomy_fiberLoop_tubeMapOfPosPoint Z hK, floorDivTwoPi_sub_eq_of_eq_add_mul_two_pi _ _ 1 (by push_cast; ring), zpow_one]

theorem holonomy_fiberLoop_negPoint (hK : IsPantsTable K α β μ) : K.toFun (fiberLoop.map Z.tubeMapOfNegPoint.continuous) = μ := by
  rw [holonomy_fiberLoop_tubeMapOfNegPoint Z hK, inv_mul_cancel, one_mul, floorDivTwoPi_sub_eq_of_eq_add_mul_two_pi _ _ 1 (by push_cast; ring), zpow_one]

theorem holonomy_diagonalLoop_posPoint (hK : IsPantsTable K α β μ) : K.toFun (diagonalLoop.map Z.tubeMapOfPosPoint.continuous) = α * μ := by
  unfold diagonalLoop
  rw [Path.map_trans, K.map_trans, holonomy_diagonalPathToFiberPoint_tubeMapOfPosPoint Z hK, holonomy_diagonalPathFromFiberPoint_tubeMapOfPosPoint Z hK, lowerIntervalCorrection_sub_one_innerPointAnglePi, lowerIntervalCorrection_sub_one_innerPointFiberAnglePi, inv_inv, mul_one, mul_assoc,
    ← zpow_add]
  conv_rhs => rw [← zpow_one μ]
  congr 2
  linarith [floorDivTwoPi_sub_eq_of_eq_add_mul_two_pi (0 + Z.argPosPointDivCircle innerPointAnglePi) (2 * Real.pi + Z.argPosPointDivCircle innerPointAnglePi) 1 (by push_cast; ring)]

theorem holonomy_diagonalLoop_negPoint (hK : IsPantsTable K α β μ) : K.toFun (diagonalLoop.map Z.tubeMapOfNegPoint.continuous) = α * β := by
  unfold diagonalLoop
  rw [Path.map_trans, K.map_trans, holonomy_diagonalPathToFiberPoint_tubeMapOfNegPoint Z hK, holonomy_diagonalPathFromFiberPoint_tubeMapOfNegPoint Z hK, lowerIntervalCorrection_negInvConj_innerPointFiberAnglePi, lowerIntervalCorrection_negInvConj_innerPointAnglePi, inv_inv,
    zpow_mul_mul_zpow_eq_mul_zpow_add (α * β) (hK.commute_angleLoop_loopMinusOne.mul_right hK.commute_angleLoop_loopOne)]
  conv_rhs => rw [← mul_one (α * β), ← zpow_zero μ]
  congr 2
  linarith [floorDivTwoPi_sub_eq_of_eq_add_mul_two_pi (Real.pi + 0 - -Real.pi + Z.negPointArg innerPointAnglePi) (Real.pi + 2 * Real.pi - Real.pi + Z.negPointArg innerPointAnglePi) 0
    (by push_cast; ring)]

theorem holonomy_outerDetourLoop_posPoint (hK : IsPantsTable K α β μ) : K.toFun (outerDetourLoop.map Z.tubeMapOfPosPoint.continuous) = β⁻¹ * α⁻¹ * μ ^ (-2 : ℤ) := by
  unfold outerDetourLoop
  simp only [Path.map_trans, K.map_trans]
  rw [holonomy_innerArcPathToHalfPi_tubeMapOfPosPoint Z hK, holonomy_radialPathOutAtHalfPi_tubeMapOfPosPoint Z hK, holonomy_outerArcPathToZero_posPoint Z hK, holonomy_outerArcPathToNegHalfPi_posPoint Z hK, holonomy_radialPathInAtNegHalfPi_posPoint Z hK, holonomy_twistedInnerArcPathToNegPi_posPoint Z hK, lowerIntervalCorrection_sub_one_pointRadiusThree, lowerIntervalCorrection_sub_one_pointRadiusThreeNegHalfPi, lowerIntervalCorrection_sub_one_pointRadiusThirdNegHalfPi,
    lowerIntervalCorrection_sub_one_innerPointAnglePi]
  simp only [inv_one, mul_one, one_mul]
  rw [zpow_mul_mul_zpow_eq_mul_zpow_add α⁻¹ hK.commute_angleLoop_loopMinusOne.inv_right, mul_assoc β⁻¹, zpow_mul_mul_zpow_eq_mul_zpow_add α⁻¹ hK.commute_angleLoop_loopMinusOne.inv_right, ← mul_assoc β⁻¹]
  have hc : Commute μ (β⁻¹ * α⁻¹) := hK.commute_angleLoop_loopOne.inv_right.mul_right hK.commute_angleLoop_loopMinusOne.inv_right
  rw [zpow_mul_mul_zpow_eq_mul_zpow_add _ hc, zpow_mul_mul_zpow_eq_mul_zpow_add _ hc, zpow_mul_mul_zpow_eq_mul_zpow_add _ hc]
  congr 2
  linarith [floorDivTwoPi_sub_eq_of_eq_add_mul_two_pi (0 + Z.argPosPointDivCircle innerPointAnglePi) (-(4 * Real.pi) + Z.argPosPointDivCircle innerPointAnglePi) (-2) (by push_cast; ring)]

theorem holonomy_outerDetourLoop_negPoint (hK : IsPantsTable K α β μ) : K.toFun (outerDetourLoop.map Z.tubeMapOfNegPoint.continuous) = β⁻¹ * μ ^ (-1 : ℤ) := by
  unfold outerDetourLoop
  simp only [Path.map_trans, K.map_trans]
  rw [holonomy_innerArcPathToHalfPi_tubeMapOfNegPoint Z hK, holonomy_radialPathOutAtHalfPi_negPoint Z hK, holonomy_outerArcPathToZero_negPoint Z hK, holonomy_outerArcPathToNegHalfPi_negPoint Z hK, holonomy_radialPathInAtNegHalfPi_negPoint Z hK, holonomy_twistedInnerArcPathToNegPi_negPoint Z hK, lowerIntervalCorrection_negInvConj_innerPointAnglePi, lowerIntervalCorrection_negInvConj_innerPointAngleHalfPi, lowerIntervalCorrection_negInvConj_outerPointAngleHalfPi,
    lowerIntervalCorrection_negInvConj_pointRadiusThree]
  simp only [inv_one, mul_one, one_mul, mul_assoc, ← zpow_add]
  congr 2
  linarith [floorDivTwoPi_sub_eq_of_eq_add_mul_two_pi (Real.pi + 0 - Real.pi + Z.negPointArg innerPointAnglePi) (Real.pi + -(4 * Real.pi) - -Real.pi + Z.negPointArg innerPointAnglePi)
    (-1) (by push_cast; ring)]

end PolarSegmentPaths
end FourManifoldQuotient
