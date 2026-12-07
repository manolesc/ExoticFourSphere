import FourManifoldQuotient.CellHolonomy.LowerIntervalCorrectionValues

open Set unitInterval

namespace FourManifoldQuotient
namespace PolarSegmentPaths

theorem sin_linearInterp_nonneg (φ0 φ1 : ℝ) (h0 : 0 ≤ φ0) (h0' : φ0 ≤ Real.pi) (h1 : 0 ≤ φ1) (h1' : φ1 ≤ Real.pi) :
    ∀ t : I, 0 ≤ Real.sin (linearInterp φ0 φ1 t) := fun t =>
  let h := le_linearInterp_and_linearInterp_le 0 Real.pi φ0 φ1 t h0 h0' h1 h1'
  Real.sin_nonneg_of_nonneg_of_le_pi h.1 h.2

theorem sin_linearInterp_nonpos (φ0 φ1 : ℝ) (h0 : -Real.pi ≤ φ0) (h0' : φ0 ≤ 0) (h1 : -Real.pi ≤ φ1) (h1' : φ1 ≤ 0) :
    ∀ t : I, Real.sin (linearInterp φ0 φ1 t) ≤ 0 := fun t =>
  let h := le_linearInterp_and_linearInterp_le (-Real.pi) 0 φ0 φ1 t h0 h0' h1 h1'
  Real.sin_nonpos_of_nonpos_of_neg_pi_le h.2 h.1

theorem floorDivTwoPi_sub_eq_of_eq_add_mul_two_pi (x y : ℝ) (m : ℤ) (h : y = x + m * (2 * Real.pi)) : floorDivTwoPi y - floorDivTwoPi x = m := by
  rw [h, floorDivTwoPi_add_int_mul]; ring

noncomputable def fiberLoopSegment : PolarSegment := ⟨1 / 3, 1 / 3, Real.pi, Real.pi, 0, 2 * Real.pi⟩
theorem fiberLoopSegment_isAdmissible : fiberLoopSegment.IsAdmissible := Or.inl ⟨rfl, Or.inl rfl⟩
noncomputable def fiberLoop : Path innerPointAnglePi innerPointAnglePi := fiberLoopSegment.toPath fiberLoopSegment_isAdmissible innerPointAnglePi innerPointAnglePi fiberLoopSegment.pointAt_zero
  (fiberLoopSegment.pointAt_one.trans (polarPoint_add_int_mul_two_pi _ _ _ _ _ 0 1 (by simp [fiberLoopSegment]) (by simp [fiberLoopSegment])))

noncomputable def diagonalSegmentNegAngle : PolarSegment := ⟨1 / 3, 1 / 3, -Real.pi, 0, 0, Real.pi⟩
noncomputable def diagonalSegmentPosAngle : PolarSegment := ⟨1 / 3, 1 / 3, 0, Real.pi, Real.pi, 2 * Real.pi⟩
theorem diagonalSegmentNegAngle_isAdmissible : diagonalSegmentNegAngle.IsAdmissible := Or.inl ⟨rfl, Or.inl rfl⟩
theorem diagonalSegmentPosAngle_isAdmissible : diagonalSegmentPosAngle.IsAdmissible := Or.inl ⟨rfl, Or.inl rfl⟩
noncomputable def diagonalPathToFiberPoint : Path innerPointAnglePi innerPointFiberAnglePi := diagonalSegmentNegAngle.toPath diagonalSegmentNegAngle_isAdmissible innerPointAnglePi innerPointFiberAnglePi
  (diagonalSegmentNegAngle.pointAt_zero.trans (polarPoint_add_int_mul_two_pi _ _ _ _ _ (-1) 0 (by simp [diagonalSegmentNegAngle]; ring) (by simp [diagonalSegmentNegAngle]))) diagonalSegmentNegAngle.pointAt_one
noncomputable def diagonalPathFromFiberPoint : Path innerPointFiberAnglePi innerPointAnglePi := diagonalSegmentPosAngle.toPath diagonalSegmentPosAngle_isAdmissible innerPointFiberAnglePi innerPointAnglePi diagonalSegmentPosAngle.pointAt_zero
  (diagonalSegmentPosAngle.pointAt_one.trans (polarPoint_add_int_mul_two_pi _ _ _ _ _ 0 1 (by simp [diagonalSegmentPosAngle]) (by simp [diagonalSegmentPosAngle])))
noncomputable def diagonalLoop : Path innerPointAnglePi innerPointAnglePi := diagonalPathToFiberPoint.trans diagonalPathFromFiberPoint

noncomputable def innerArcSegmentToHalfPi : PolarSegment := ⟨1 / 3, 1 / 3, Real.pi, Real.pi / 2, 0, 0⟩
noncomputable def radialSegmentOutAtHalfPi : PolarSegment := ⟨1 / 3, 3, Real.pi / 2, Real.pi / 2, 0, 0⟩
noncomputable def outerArcSegmentToZero : PolarSegment := ⟨3, 3, Real.pi / 2, 0, 0, 0⟩
noncomputable def outerArcSegmentToNegHalfPi : PolarSegment := ⟨3, 3, 0, -(Real.pi / 2), 0, 0⟩
noncomputable def radialSegmentInAtNegHalfPi : PolarSegment := ⟨3, 1 / 3, -(Real.pi / 2), -(Real.pi / 2), 0, 0⟩
noncomputable def twistedInnerArcSegmentToNegPi : PolarSegment := ⟨1 / 3, 1 / 3, -(Real.pi / 2), -Real.pi, 0, -(4 * Real.pi)⟩
theorem innerArcSegmentToHalfPi_isAdmissible : innerArcSegmentToHalfPi.IsAdmissible := Or.inl ⟨rfl, Or.inl rfl⟩
theorem radialSegmentOutAtHalfPi_isAdmissible : radialSegmentOutAtHalfPi.IsAdmissible := Or.inr ⟨rfl, Real.cos_pi_div_two, by norm_num [radialSegmentOutAtHalfPi]⟩
theorem outerArcSegmentToZero_isAdmissible : outerArcSegmentToZero.IsAdmissible := Or.inl ⟨rfl, Or.inr rfl⟩
theorem outerArcSegmentToNegHalfPi_isAdmissible : outerArcSegmentToNegHalfPi.IsAdmissible := Or.inl ⟨rfl, Or.inr rfl⟩
theorem radialSegmentInAtNegHalfPi_isAdmissible : radialSegmentInAtNegHalfPi.IsAdmissible := Or.inr ⟨rfl, by simp [radialSegmentInAtNegHalfPi], by norm_num [radialSegmentInAtNegHalfPi]⟩
theorem twistedInnerArcSegmentToNegPi_isAdmissible : twistedInnerArcSegmentToNegPi.IsAdmissible := Or.inl ⟨rfl, Or.inl rfl⟩
noncomputable def innerArcPathToHalfPi : Path innerPointAnglePi innerPointAngleHalfPi := innerArcSegmentToHalfPi.toPath innerArcSegmentToHalfPi_isAdmissible innerPointAnglePi innerPointAngleHalfPi innerArcSegmentToHalfPi.pointAt_zero innerArcSegmentToHalfPi.pointAt_one
noncomputable def radialPathOutAtHalfPi : Path innerPointAngleHalfPi outerPointAngleHalfPi := radialSegmentOutAtHalfPi.toPath radialSegmentOutAtHalfPi_isAdmissible innerPointAngleHalfPi outerPointAngleHalfPi radialSegmentOutAtHalfPi.pointAt_zero radialSegmentOutAtHalfPi.pointAt_one
noncomputable def outerArcPathToZero : Path outerPointAngleHalfPi pointRadiusThree := outerArcSegmentToZero.toPath outerArcSegmentToZero_isAdmissible outerPointAngleHalfPi pointRadiusThree outerArcSegmentToZero.pointAt_zero outerArcSegmentToZero.pointAt_one
noncomputable def outerArcPathToNegHalfPi : Path pointRadiusThree pointRadiusThreeNegHalfPi := outerArcSegmentToNegHalfPi.toPath outerArcSegmentToNegHalfPi_isAdmissible pointRadiusThree pointRadiusThreeNegHalfPi outerArcSegmentToNegHalfPi.pointAt_zero outerArcSegmentToNegHalfPi.pointAt_one
noncomputable def radialPathInAtNegHalfPi : Path pointRadiusThreeNegHalfPi pointRadiusThirdNegHalfPi := radialSegmentInAtNegHalfPi.toPath radialSegmentInAtNegHalfPi_isAdmissible pointRadiusThreeNegHalfPi pointRadiusThirdNegHalfPi radialSegmentInAtNegHalfPi.pointAt_zero radialSegmentInAtNegHalfPi.pointAt_one
noncomputable def twistedInnerArcPathToNegPi : Path pointRadiusThirdNegHalfPi innerPointAnglePi := twistedInnerArcSegmentToNegPi.toPath twistedInnerArcSegmentToNegPi_isAdmissible pointRadiusThirdNegHalfPi innerPointAnglePi twistedInnerArcSegmentToNegPi.pointAt_zero
  (twistedInnerArcSegmentToNegPi.pointAt_one.trans (polarPoint_add_int_mul_two_pi _ _ _ _ _ (-1) (-2) (by simp [twistedInnerArcSegmentToNegPi]; ring) (by simp [twistedInnerArcSegmentToNegPi]; ring)))
noncomputable def outerDetourLoop : Path innerPointAnglePi innerPointAnglePi := innerArcPathToHalfPi.trans (radialPathOutAtHalfPi.trans (outerArcPathToZero.trans (outerArcPathToNegHalfPi.trans (radialPathInAtNegHalfPi.trans twistedInnerArcPathToNegPi))))

end PolarSegmentPaths
end FourManifoldQuotient
