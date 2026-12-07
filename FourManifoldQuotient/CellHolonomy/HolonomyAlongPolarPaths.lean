import FourManifoldQuotient.CellHolonomy.PolarSegmentLoops

open Set unitInterval

namespace FourManifoldQuotient
namespace PolarSegmentPaths

variable (Z : SmallPointFamily) {G : Type} [Group G] {K : Holonomy ↥(pantsTube horizontalTubeRadius) G} {α β μ : G}

theorem holonomy_fiberLoop_tubeMapOfPosPoint (hK : IsPantsTable K α β μ) : K.toFun (fiberLoop.map Z.tubeMapOfPosPoint.continuous) =
    μ ^ (floorDivTwoPi (2 * Real.pi + Z.argPosPointDivCircle innerPointAnglePi) - floorDivTwoPi (0 + Z.argPosPointDivCircle innerPointAnglePi)) :=
  holonomy_tubeMapOfPosPoint_of_sin_nonneg Z hK fiberLoopSegment fiberLoopSegment_isAdmissible innerPointAnglePi innerPointAnglePi _ _ (sin_linearInterp_nonneg _ _ (by simp only [fiberLoopSegment] <;> linarith [Real.pi_pos]) (by simp only [fiberLoopSegment] <;> linarith [Real.pi_pos]) (by simp only [fiberLoopSegment] <;> linarith [Real.pi_pos]) (by simp only [fiberLoopSegment] <;> linarith [Real.pi_pos]))

theorem holonomy_fiberLoop_tubeMapOfNegPoint (hK : IsPantsTable K α β μ) : K.toFun (fiberLoop.map Z.tubeMapOfNegPoint.continuous) =
    (lowerIntervalCorrection α β (2 * negInvConj innerPointAnglePi.1.1 + 1))⁻¹ * lowerIntervalCorrection α β (2 * negInvConj innerPointAnglePi.1.1 + 1) * μ ^ (floorDivTwoPi (Real.pi + 2 * Real.pi - Real.pi + Z.negPointArg innerPointAnglePi) - floorDivTwoPi (Real.pi + 0 - Real.pi + Z.negPointArg innerPointAnglePi)) :=
  holonomy_tubeMapOfNegPoint_of_sin_nonneg Z hK fiberLoopSegment fiberLoopSegment_isAdmissible innerPointAnglePi innerPointAnglePi _ _ (sin_linearInterp_nonneg _ _ (by simp only [fiberLoopSegment] <;> linarith [Real.pi_pos]) (by simp only [fiberLoopSegment] <;> linarith [Real.pi_pos]) (by simp only [fiberLoopSegment] <;> linarith [Real.pi_pos]) (by simp only [fiberLoopSegment] <;> linarith [Real.pi_pos]))

theorem holonomy_diagonalPathToFiberPoint_tubeMapOfPosPoint (hK : IsPantsTable K α β μ) : K.toFun (diagonalPathToFiberPoint.map Z.tubeMapOfPosPoint.continuous) =
    (lowerIntervalCorrection α β (2 * innerPointAnglePi.1.1 - 1))⁻¹ * lowerIntervalCorrection α β (2 * innerPointFiberAnglePi.1.1 - 1) * μ ^ (floorDivTwoPi (Real.pi + Z.argPosPointDivCircle innerPointFiberAnglePi) - floorDivTwoPi (0 + Z.argPosPointDivCircle innerPointAnglePi)) :=
  holonomy_tubeMapOfPosPoint_of_sin_nonpos Z hK diagonalSegmentNegAngle diagonalSegmentNegAngle_isAdmissible innerPointAnglePi innerPointFiberAnglePi _ _ (sin_linearInterp_nonpos _ _ (by simp only [diagonalSegmentNegAngle] <;> linarith [Real.pi_pos]) (by simp only [diagonalSegmentNegAngle] <;> linarith [Real.pi_pos]) (by simp only [diagonalSegmentNegAngle] <;> linarith [Real.pi_pos]) (by simp only [diagonalSegmentNegAngle] <;> linarith [Real.pi_pos]))

theorem holonomy_diagonalPathToFiberPoint_tubeMapOfNegPoint (hK : IsPantsTable K α β μ) : K.toFun (diagonalPathToFiberPoint.map Z.tubeMapOfNegPoint.continuous) =
    μ ^ (floorDivTwoPi (Real.pi + Real.pi - 0 + Z.negPointArg innerPointFiberAnglePi) - floorDivTwoPi (Real.pi + 0 - -Real.pi + Z.negPointArg innerPointAnglePi)) :=
  holonomy_tubeMapOfNegPoint_of_sin_nonpos Z hK diagonalSegmentNegAngle diagonalSegmentNegAngle_isAdmissible innerPointAnglePi innerPointFiberAnglePi _ _ (sin_linearInterp_nonpos _ _ (by simp only [diagonalSegmentNegAngle] <;> linarith [Real.pi_pos]) (by simp only [diagonalSegmentNegAngle] <;> linarith [Real.pi_pos]) (by simp only [diagonalSegmentNegAngle] <;> linarith [Real.pi_pos]) (by simp only [diagonalSegmentNegAngle] <;> linarith [Real.pi_pos]))

theorem holonomy_diagonalPathFromFiberPoint_tubeMapOfPosPoint (hK : IsPantsTable K α β μ) : K.toFun (diagonalPathFromFiberPoint.map Z.tubeMapOfPosPoint.continuous) =
    μ ^ (floorDivTwoPi (2 * Real.pi + Z.argPosPointDivCircle innerPointAnglePi) - floorDivTwoPi (Real.pi + Z.argPosPointDivCircle innerPointFiberAnglePi)) :=
  holonomy_tubeMapOfPosPoint_of_sin_nonneg Z hK diagonalSegmentPosAngle diagonalSegmentPosAngle_isAdmissible innerPointFiberAnglePi innerPointAnglePi _ _ (sin_linearInterp_nonneg _ _ (by simp only [diagonalSegmentPosAngle] <;> linarith [Real.pi_pos]) (by simp only [diagonalSegmentPosAngle] <;> linarith [Real.pi_pos]) (by simp only [diagonalSegmentPosAngle] <;> linarith [Real.pi_pos]) (by simp only [diagonalSegmentPosAngle] <;> linarith [Real.pi_pos]))

theorem holonomy_diagonalPathFromFiberPoint_tubeMapOfNegPoint (hK : IsPantsTable K α β μ) : K.toFun (diagonalPathFromFiberPoint.map Z.tubeMapOfNegPoint.continuous) =
    (lowerIntervalCorrection α β (2 * negInvConj innerPointFiberAnglePi.1.1 + 1))⁻¹ * lowerIntervalCorrection α β (2 * negInvConj innerPointAnglePi.1.1 + 1) * μ ^ (floorDivTwoPi (Real.pi + 2 * Real.pi - Real.pi + Z.negPointArg innerPointAnglePi) - floorDivTwoPi (Real.pi + Real.pi - 0 + Z.negPointArg innerPointFiberAnglePi)) :=
  holonomy_tubeMapOfNegPoint_of_sin_nonneg Z hK diagonalSegmentPosAngle diagonalSegmentPosAngle_isAdmissible innerPointFiberAnglePi innerPointAnglePi _ _ (sin_linearInterp_nonneg _ _ (by simp only [diagonalSegmentPosAngle] <;> linarith [Real.pi_pos]) (by simp only [diagonalSegmentPosAngle] <;> linarith [Real.pi_pos]) (by simp only [diagonalSegmentPosAngle] <;> linarith [Real.pi_pos]) (by simp only [diagonalSegmentPosAngle] <;> linarith [Real.pi_pos]))

theorem holonomy_innerArcPathToHalfPi_tubeMapOfPosPoint (hK : IsPantsTable K α β μ) : K.toFun (innerArcPathToHalfPi.map Z.tubeMapOfPosPoint.continuous) =
    μ ^ (floorDivTwoPi (0 + Z.argPosPointDivCircle innerPointAngleHalfPi) - floorDivTwoPi (0 + Z.argPosPointDivCircle innerPointAnglePi)) :=
  holonomy_tubeMapOfPosPoint_of_sin_nonneg Z hK innerArcSegmentToHalfPi innerArcSegmentToHalfPi_isAdmissible innerPointAnglePi innerPointAngleHalfPi _ _ (sin_linearInterp_nonneg _ _ (by simp only [innerArcSegmentToHalfPi] <;> linarith [Real.pi_pos]) (by simp only [innerArcSegmentToHalfPi] <;> linarith [Real.pi_pos]) (by simp only [innerArcSegmentToHalfPi] <;> linarith [Real.pi_pos]) (by simp only [innerArcSegmentToHalfPi] <;> linarith [Real.pi_pos]))

theorem holonomy_innerArcPathToHalfPi_tubeMapOfNegPoint (hK : IsPantsTable K α β μ) : K.toFun (innerArcPathToHalfPi.map Z.tubeMapOfNegPoint.continuous) =
    (lowerIntervalCorrection α β (2 * negInvConj innerPointAnglePi.1.1 + 1))⁻¹ * lowerIntervalCorrection α β (2 * negInvConj innerPointAngleHalfPi.1.1 + 1) * μ ^ (floorDivTwoPi (Real.pi + 0 - Real.pi / 2 + Z.negPointArg innerPointAngleHalfPi) - floorDivTwoPi (Real.pi + 0 - Real.pi + Z.negPointArg innerPointAnglePi)) :=
  holonomy_tubeMapOfNegPoint_of_sin_nonneg Z hK innerArcSegmentToHalfPi innerArcSegmentToHalfPi_isAdmissible innerPointAnglePi innerPointAngleHalfPi _ _ (sin_linearInterp_nonneg _ _ (by simp only [innerArcSegmentToHalfPi] <;> linarith [Real.pi_pos]) (by simp only [innerArcSegmentToHalfPi] <;> linarith [Real.pi_pos]) (by simp only [innerArcSegmentToHalfPi] <;> linarith [Real.pi_pos]) (by simp only [innerArcSegmentToHalfPi] <;> linarith [Real.pi_pos]))

theorem holonomy_radialPathOutAtHalfPi_tubeMapOfPosPoint (hK : IsPantsTable K α β μ) : K.toFun (radialPathOutAtHalfPi.map Z.tubeMapOfPosPoint.continuous) =
    μ ^ (floorDivTwoPi (0 + Z.argPosPointDivCircle outerPointAngleHalfPi) - floorDivTwoPi (0 + Z.argPosPointDivCircle innerPointAngleHalfPi)) :=
  holonomy_tubeMapOfPosPoint_of_sin_nonneg Z hK radialSegmentOutAtHalfPi radialSegmentOutAtHalfPi_isAdmissible innerPointAngleHalfPi outerPointAngleHalfPi _ _ (sin_linearInterp_nonneg _ _ (by simp only [radialSegmentOutAtHalfPi] <;> linarith [Real.pi_pos]) (by simp only [radialSegmentOutAtHalfPi] <;> linarith [Real.pi_pos]) (by simp only [radialSegmentOutAtHalfPi] <;> linarith [Real.pi_pos]) (by simp only [radialSegmentOutAtHalfPi] <;> linarith [Real.pi_pos]))

theorem holonomy_radialPathOutAtHalfPi_negPoint (hK : IsPantsTable K α β μ) : K.toFun (radialPathOutAtHalfPi.map Z.tubeMapOfNegPoint.continuous) =
    (lowerIntervalCorrection α β (2 * negInvConj innerPointAngleHalfPi.1.1 + 1))⁻¹ * lowerIntervalCorrection α β (2 * negInvConj outerPointAngleHalfPi.1.1 + 1) * μ ^ (floorDivTwoPi (Real.pi + 0 - Real.pi / 2 + Z.negPointArg outerPointAngleHalfPi) - floorDivTwoPi (Real.pi + 0 - Real.pi / 2 + Z.negPointArg innerPointAngleHalfPi)) :=
  holonomy_tubeMapOfNegPoint_of_sin_nonneg Z hK radialSegmentOutAtHalfPi radialSegmentOutAtHalfPi_isAdmissible innerPointAngleHalfPi outerPointAngleHalfPi _ _ (sin_linearInterp_nonneg _ _ (by simp only [radialSegmentOutAtHalfPi] <;> linarith [Real.pi_pos]) (by simp only [radialSegmentOutAtHalfPi] <;> linarith [Real.pi_pos]) (by simp only [radialSegmentOutAtHalfPi] <;> linarith [Real.pi_pos]) (by simp only [radialSegmentOutAtHalfPi] <;> linarith [Real.pi_pos]))

theorem holonomy_outerArcPathToZero_posPoint (hK : IsPantsTable K α β μ) : K.toFun (outerArcPathToZero.map Z.tubeMapOfPosPoint.continuous) =
    μ ^ (floorDivTwoPi (0 + Z.argPosPointDivCircle pointRadiusThree) - floorDivTwoPi (0 + Z.argPosPointDivCircle outerPointAngleHalfPi)) :=
  holonomy_tubeMapOfPosPoint_of_sin_nonneg Z hK outerArcSegmentToZero outerArcSegmentToZero_isAdmissible outerPointAngleHalfPi pointRadiusThree _ _ (sin_linearInterp_nonneg _ _ (by simp only [outerArcSegmentToZero] <;> linarith [Real.pi_pos]) (by simp only [outerArcSegmentToZero] <;> linarith [Real.pi_pos]) (by simp only [outerArcSegmentToZero] <;> linarith [Real.pi_pos]) (by simp only [outerArcSegmentToZero] <;> linarith [Real.pi_pos]))

theorem holonomy_outerArcPathToZero_negPoint (hK : IsPantsTable K α β μ) : K.toFun (outerArcPathToZero.map Z.tubeMapOfNegPoint.continuous) =
    (lowerIntervalCorrection α β (2 * negInvConj outerPointAngleHalfPi.1.1 + 1))⁻¹ * lowerIntervalCorrection α β (2 * negInvConj pointRadiusThree.1.1 + 1) * μ ^ (floorDivTwoPi (Real.pi + 0 - 0 + Z.negPointArg pointRadiusThree) - floorDivTwoPi (Real.pi + 0 - Real.pi / 2 + Z.negPointArg outerPointAngleHalfPi)) :=
  holonomy_tubeMapOfNegPoint_of_sin_nonneg Z hK outerArcSegmentToZero outerArcSegmentToZero_isAdmissible outerPointAngleHalfPi pointRadiusThree _ _ (sin_linearInterp_nonneg _ _ (by simp only [outerArcSegmentToZero] <;> linarith [Real.pi_pos]) (by simp only [outerArcSegmentToZero] <;> linarith [Real.pi_pos]) (by simp only [outerArcSegmentToZero] <;> linarith [Real.pi_pos]) (by simp only [outerArcSegmentToZero] <;> linarith [Real.pi_pos]))

theorem holonomy_outerArcPathToNegHalfPi_posPoint (hK : IsPantsTable K α β μ) : K.toFun (outerArcPathToNegHalfPi.map Z.tubeMapOfPosPoint.continuous) =
    (lowerIntervalCorrection α β (2 * pointRadiusThree.1.1 - 1))⁻¹ * lowerIntervalCorrection α β (2 * pointRadiusThreeNegHalfPi.1.1 - 1) * μ ^ (floorDivTwoPi (0 + Z.argPosPointDivCircle pointRadiusThreeNegHalfPi) - floorDivTwoPi (0 + Z.argPosPointDivCircle pointRadiusThree)) :=
  holonomy_tubeMapOfPosPoint_of_sin_nonpos Z hK outerArcSegmentToNegHalfPi outerArcSegmentToNegHalfPi_isAdmissible pointRadiusThree pointRadiusThreeNegHalfPi _ _ (sin_linearInterp_nonpos _ _ (by simp only [outerArcSegmentToNegHalfPi] <;> linarith [Real.pi_pos]) (by simp only [outerArcSegmentToNegHalfPi] <;> linarith [Real.pi_pos]) (by simp only [outerArcSegmentToNegHalfPi] <;> linarith [Real.pi_pos]) (by simp only [outerArcSegmentToNegHalfPi] <;> linarith [Real.pi_pos]))

theorem holonomy_outerArcPathToNegHalfPi_negPoint (hK : IsPantsTable K α β μ) : K.toFun (outerArcPathToNegHalfPi.map Z.tubeMapOfNegPoint.continuous) =
    μ ^ (floorDivTwoPi (Real.pi + 0 - -(Real.pi / 2) + Z.negPointArg pointRadiusThreeNegHalfPi) - floorDivTwoPi (Real.pi + 0 - 0 + Z.negPointArg pointRadiusThree)) :=
  holonomy_tubeMapOfNegPoint_of_sin_nonpos Z hK outerArcSegmentToNegHalfPi outerArcSegmentToNegHalfPi_isAdmissible pointRadiusThree pointRadiusThreeNegHalfPi _ _ (sin_linearInterp_nonpos _ _ (by simp only [outerArcSegmentToNegHalfPi] <;> linarith [Real.pi_pos]) (by simp only [outerArcSegmentToNegHalfPi] <;> linarith [Real.pi_pos]) (by simp only [outerArcSegmentToNegHalfPi] <;> linarith [Real.pi_pos]) (by simp only [outerArcSegmentToNegHalfPi] <;> linarith [Real.pi_pos]))

theorem holonomy_radialPathInAtNegHalfPi_posPoint (hK : IsPantsTable K α β μ) : K.toFun (radialPathInAtNegHalfPi.map Z.tubeMapOfPosPoint.continuous) =
    (lowerIntervalCorrection α β (2 * pointRadiusThreeNegHalfPi.1.1 - 1))⁻¹ * lowerIntervalCorrection α β (2 * pointRadiusThirdNegHalfPi.1.1 - 1) * μ ^ (floorDivTwoPi (0 + Z.argPosPointDivCircle pointRadiusThirdNegHalfPi) - floorDivTwoPi (0 + Z.argPosPointDivCircle pointRadiusThreeNegHalfPi)) :=
  holonomy_tubeMapOfPosPoint_of_sin_nonpos Z hK radialSegmentInAtNegHalfPi radialSegmentInAtNegHalfPi_isAdmissible pointRadiusThreeNegHalfPi pointRadiusThirdNegHalfPi _ _ (sin_linearInterp_nonpos _ _ (by simp only [radialSegmentInAtNegHalfPi] <;> linarith [Real.pi_pos]) (by simp only [radialSegmentInAtNegHalfPi] <;> linarith [Real.pi_pos]) (by simp only [radialSegmentInAtNegHalfPi] <;> linarith [Real.pi_pos]) (by simp only [radialSegmentInAtNegHalfPi] <;> linarith [Real.pi_pos]))

theorem holonomy_radialPathInAtNegHalfPi_negPoint (hK : IsPantsTable K α β μ) : K.toFun (radialPathInAtNegHalfPi.map Z.tubeMapOfNegPoint.continuous) =
    μ ^ (floorDivTwoPi (Real.pi + 0 - -(Real.pi / 2) + Z.negPointArg pointRadiusThirdNegHalfPi) - floorDivTwoPi (Real.pi + 0 - -(Real.pi / 2) + Z.negPointArg pointRadiusThreeNegHalfPi)) :=
  holonomy_tubeMapOfNegPoint_of_sin_nonpos Z hK radialSegmentInAtNegHalfPi radialSegmentInAtNegHalfPi_isAdmissible pointRadiusThreeNegHalfPi pointRadiusThirdNegHalfPi _ _ (sin_linearInterp_nonpos _ _ (by simp only [radialSegmentInAtNegHalfPi] <;> linarith [Real.pi_pos]) (by simp only [radialSegmentInAtNegHalfPi] <;> linarith [Real.pi_pos]) (by simp only [radialSegmentInAtNegHalfPi] <;> linarith [Real.pi_pos]) (by simp only [radialSegmentInAtNegHalfPi] <;> linarith [Real.pi_pos]))

theorem holonomy_twistedInnerArcPathToNegPi_posPoint (hK : IsPantsTable K α β μ) : K.toFun (twistedInnerArcPathToNegPi.map Z.tubeMapOfPosPoint.continuous) =
    (lowerIntervalCorrection α β (2 * pointRadiusThirdNegHalfPi.1.1 - 1))⁻¹ * lowerIntervalCorrection α β (2 * innerPointAnglePi.1.1 - 1) * μ ^ (floorDivTwoPi (-(4 * Real.pi) + Z.argPosPointDivCircle innerPointAnglePi) - floorDivTwoPi (0 + Z.argPosPointDivCircle pointRadiusThirdNegHalfPi)) :=
  holonomy_tubeMapOfPosPoint_of_sin_nonpos Z hK twistedInnerArcSegmentToNegPi twistedInnerArcSegmentToNegPi_isAdmissible pointRadiusThirdNegHalfPi innerPointAnglePi _ _ (sin_linearInterp_nonpos _ _ (by simp only [twistedInnerArcSegmentToNegPi] <;> linarith [Real.pi_pos]) (by simp only [twistedInnerArcSegmentToNegPi] <;> linarith [Real.pi_pos]) (by simp only [twistedInnerArcSegmentToNegPi] <;> linarith [Real.pi_pos]) (by simp only [twistedInnerArcSegmentToNegPi] <;> linarith [Real.pi_pos]))

theorem holonomy_twistedInnerArcPathToNegPi_negPoint (hK : IsPantsTable K α β μ) : K.toFun (twistedInnerArcPathToNegPi.map Z.tubeMapOfNegPoint.continuous) =
    μ ^ (floorDivTwoPi (Real.pi + -(4 * Real.pi) - -Real.pi + Z.negPointArg innerPointAnglePi) - floorDivTwoPi (Real.pi + 0 - -(Real.pi / 2) + Z.negPointArg pointRadiusThirdNegHalfPi)) :=
  holonomy_tubeMapOfNegPoint_of_sin_nonpos Z hK twistedInnerArcSegmentToNegPi twistedInnerArcSegmentToNegPi_isAdmissible pointRadiusThirdNegHalfPi innerPointAnglePi _ _ (sin_linearInterp_nonpos _ _ (by simp only [twistedInnerArcSegmentToNegPi] <;> linarith [Real.pi_pos]) (by simp only [twistedInnerArcSegmentToNegPi] <;> linarith [Real.pi_pos]) (by simp only [twistedInnerArcSegmentToNegPi] <;> linarith [Real.pi_pos]) (by simp only [twistedInnerArcSegmentToNegPi] <;> linarith [Real.pi_pos]))

end PolarSegmentPaths
end FourManifoldQuotient
