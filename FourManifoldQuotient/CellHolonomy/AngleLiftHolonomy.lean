import FourManifoldQuotient.CellHolonomy.PolarSegment

open Set unitInterval

namespace FourManifoldQuotient
namespace PolarSegmentPaths

variable (Z : SmallPointFamily) {G : Type} [Group G] {K : Holonomy ↥(pantsTube horizontalTubeRadius) G} {α β μ : G}

theorem tubeMapOfPosPoint_im (p : ↥midRegionProdCircle) : ((Z.tubeMapOfPosPoint p).1.1).im = 2 * p.1.1.im := by
  rw [SmallPointFamily.tubeMapOfPosPoint_fst_fst]; simp

theorem tubeMapOfNegPoint_im (p : ↥midRegionProdCircle) : ((Z.tubeMapOfNegPoint p).1.1).im = -2 * p.1.1.im / Complex.normSq p.1.1 := by
  rw [SmallPointFamily.tubeMapOfNegPoint_fst_fst]; simp [negInvConj, Complex.div_im]; ring

theorem pointAt_im (S : PolarSegment) (t : ℝ) :
    (S.pointAt t).1.im = linearInterp S.startRadius S.endRadius t * Real.sin (linearInterp S.startAngle S.endAngle t) := im_ofReal_mul_exp _ _

noncomputable def leftAngleLift (S : PolarSegment) (hS : S.IsAdmissible) (p q : ↥midRegionProdCircle) (hp : S.pointAt 0 = p.1) (hq : S.pointAt 1 = q.1) :
    C(I, ℝ) where
  toFun t := linearInterp S.startFiberAngle S.endFiberAngle t + Z.argPosPointDivCircle (S.toPath hS p q hp hq t)
  continuous_toFun := by
    unfold linearInterp
    exact (by fun_prop : Continuous fun t : I => S.startFiberAngle + (t : ℝ) * (S.endFiberAngle - S.startFiberAngle)).add
      (Z.argPosPointDivCircle.continuous.comp (S.toPath hS p q hp hq).continuous)

noncomputable def rightAngleLift (S : PolarSegment) (hS : S.IsAdmissible) (p q : ↥midRegionProdCircle) (hp : S.pointAt 0 = p.1) (hq : S.pointAt 1 = q.1) :
    C(I, ℝ) where
  toFun t := Real.pi + linearInterp S.startFiberAngle S.endFiberAngle t - linearInterp S.startAngle S.endAngle t + Z.negPointArg (S.toPath hS p q hp hq t)
  continuous_toFun := by
    unfold linearInterp
    exact ((by fun_prop : Continuous fun t : I =>
      Real.pi + (S.startFiberAngle + (t : ℝ) * (S.endFiberAngle - S.startFiberAngle)) - (S.startAngle + (t : ℝ) * (S.endAngle - S.startAngle)))).add
      (Z.negPointArg.continuous.comp (S.toPath hS p q hp hq).continuous)

theorem angleTurns_leftAngleLift (S : PolarSegment) (hS : S.IsAdmissible) (p q : ↥midRegionProdCircle) (hp : S.pointAt 0 = p.1) (hq : S.pointAt 1 = q.1) :
    angleTurns (leftAngleLift Z S hS p q hp hq) = floorDivTwoPi (S.endFiberAngle + Z.argPosPointDivCircle q) - floorDivTwoPi (S.startFiberAngle + Z.argPosPointDivCircle p) := by
  simp [angleTurns, leftAngleLift, floorDivTwoPi, linearInterp]

theorem angleTurns_rightAngleLift (S : PolarSegment) (hS : S.IsAdmissible) (p q : ↥midRegionProdCircle) (hp : S.pointAt 0 = p.1) (hq : S.pointAt 1 = q.1) :
    angleTurns (rightAngleLift Z S hS p q hp hq) =
      floorDivTwoPi (Real.pi + S.endFiberAngle - S.endAngle + Z.negPointArg q) - floorDivTwoPi (Real.pi + S.startFiberAngle - S.startAngle + Z.negPointArg p) := by
  simp [angleTurns, rightAngleLift, floorDivTwoPi, linearInterp]

theorem circleExp_leftAngleLift (S : PolarSegment) (hS : S.IsAdmissible) (p q : ↥midRegionProdCircle) (hp : S.pointAt 0 = p.1) (hq : S.pointAt 1 = q.1) (t : I) :
    Circle.exp (leftAngleLift Z S hS p q hp hq t) = (((S.toPath hS p q hp hq).map Z.tubeMapOfPosPoint.continuous) t).1.2.1 :=
  Z.circleExp_add_argPosPointDivCircle_eq _ _ rfl

theorem circleExp_rightAngleLift (S : PolarSegment) (hS : S.IsAdmissible) (p q : ↥midRegionProdCircle) (hp : S.pointAt 0 = p.1) (hq : S.pointAt 1 = q.1) (t : I) :
    Circle.exp (rightAngleLift Z S hS p q hp hq t) = (((S.toPath hS p q hp hq).map Z.tubeMapOfNegPoint.continuous) t).1.2.1 :=
  Z.circleExp_add_negPointArg_eq _ _ _ _ (by linarith [(S.linearInterp_radius_bounds hS t).1]) rfl rfl

theorem holonomy_tubeMapOfPosPoint_of_sin_nonneg (hK : IsPantsTable K α β μ) (S : PolarSegment) (hS : S.IsAdmissible) (p q : ↥midRegionProdCircle) (hp : S.pointAt 0 = p.1)
    (hq : S.pointAt 1 = q.1) (hsin : ∀ t : I, 0 ≤ Real.sin (linearInterp S.startAngle S.endAngle t)) :
    K.toFun ((S.toPath hS p q hp hq).map Z.tubeMapOfPosPoint.continuous) =
      μ ^ (floorDivTwoPi (S.endFiberAngle + Z.argPosPointDivCircle q) - floorDivTwoPi (S.startFiberAngle + Z.argPosPointDivCircle p)) := by
  rw [hK.holonomy_eq_of_upperHalfPlane _ (leftAngleLift Z S hS p q hp hq) (circleExp_leftAngleLift Z S hS p q hp hq) (fun t => ?_), angleTurns_leftAngleLift]
  show 0 ≤ ((Z.tubeMapOfPosPoint (S.toPath hS p q hp hq t)).1.1).im
  rw [tubeMapOfPosPoint_im, PolarSegment.toPath_apply, pointAt_im]
  have := (S.linearInterp_radius_bounds hS t).1
  have := hsin t
  positivity

theorem holonomy_tubeMapOfPosPoint_of_sin_nonpos (hK : IsPantsTable K α β μ) (S : PolarSegment) (hS : S.IsAdmissible) (p q : ↥midRegionProdCircle) (hp : S.pointAt 0 = p.1)
    (hq : S.pointAt 1 = q.1) (hsin : ∀ t : I, Real.sin (linearInterp S.startAngle S.endAngle t) ≤ 0) :
    K.toFun ((S.toPath hS p q hp hq).map Z.tubeMapOfPosPoint.continuous) =
      (lowerIntervalCorrection α β (2 * p.1.1 - 1))⁻¹ * lowerIntervalCorrection α β (2 * q.1.1 - 1) *
        μ ^ (floorDivTwoPi (S.endFiberAngle + Z.argPosPointDivCircle q) - floorDivTwoPi (S.startFiberAngle + Z.argPosPointDivCircle p)) := by
  rw [hK.holonomy_eq_of_lowerHalfPlane _ (leftAngleLift Z S hS p q hp hq) (circleExp_leftAngleLift Z S hS p q hp hq) (fun t => ?_), angleTurns_leftAngleLift]
  · rfl
  show ((Z.tubeMapOfPosPoint (S.toPath hS p q hp hq t)).1.1).im ≤ 0
  rw [tubeMapOfPosPoint_im, PolarSegment.toPath_apply, pointAt_im]
  have := (S.linearInterp_radius_bounds hS t).1
  have := hsin t
  nlinarith

theorem holonomy_tubeMapOfNegPoint_of_sin_nonpos (hK : IsPantsTable K α β μ) (S : PolarSegment) (hS : S.IsAdmissible) (p q : ↥midRegionProdCircle) (hp : S.pointAt 0 = p.1)
    (hq : S.pointAt 1 = q.1) (hsin : ∀ t : I, Real.sin (linearInterp S.startAngle S.endAngle t) ≤ 0) :
    K.toFun ((S.toPath hS p q hp hq).map Z.tubeMapOfNegPoint.continuous) =
      μ ^ (floorDivTwoPi (Real.pi + S.endFiberAngle - S.endAngle + Z.negPointArg q) - floorDivTwoPi (Real.pi + S.startFiberAngle - S.startAngle + Z.negPointArg p)) := by
  rw [hK.holonomy_eq_of_upperHalfPlane _ (rightAngleLift Z S hS p q hp hq) (circleExp_rightAngleLift Z S hS p q hp hq) (fun t => ?_), angleTurns_rightAngleLift]
  show 0 ≤ ((Z.tubeMapOfNegPoint (S.toPath hS p q hp hq t)).1.1).im
  rw [tubeMapOfNegPoint_im, PolarSegment.toPath_apply, pointAt_im]
  have := (S.linearInterp_radius_bounds hS t).1
  have := hsin t
  apply div_nonneg _ (Complex.normSq_nonneg _)
  nlinarith

theorem holonomy_tubeMapOfNegPoint_of_sin_nonneg (hK : IsPantsTable K α β μ) (S : PolarSegment) (hS : S.IsAdmissible) (p q : ↥midRegionProdCircle) (hp : S.pointAt 0 = p.1)
    (hq : S.pointAt 1 = q.1) (hsin : ∀ t : I, 0 ≤ Real.sin (linearInterp S.startAngle S.endAngle t)) :
    K.toFun ((S.toPath hS p q hp hq).map Z.tubeMapOfNegPoint.continuous) =
      (lowerIntervalCorrection α β (2 * negInvConj p.1.1 + 1))⁻¹ * lowerIntervalCorrection α β (2 * negInvConj q.1.1 + 1) *
        μ ^ (floorDivTwoPi (Real.pi + S.endFiberAngle - S.endAngle + Z.negPointArg q) - floorDivTwoPi (Real.pi + S.startFiberAngle - S.startAngle + Z.negPointArg p)) := by
  rw [hK.holonomy_eq_of_lowerHalfPlane _ (rightAngleLift Z S hS p q hp hq) (circleExp_rightAngleLift Z S hS p q hp hq) (fun t => ?_), angleTurns_rightAngleLift]
  · rfl
  show ((Z.tubeMapOfNegPoint (S.toPath hS p q hp hq t)).1.1).im ≤ 0
  rw [tubeMapOfNegPoint_im, PolarSegment.toPath_apply, pointAt_im]
  have := (S.linearInterp_radius_bounds hS t).1
  have := hsin t
  apply div_nonpos_of_nonpos_of_nonneg _ (Complex.normSq_nonneg _)
  nlinarith

end PolarSegmentPaths
end FourManifoldQuotient
