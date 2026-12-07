import MonopoleEquations.RadialAndCylinderGauges.CylinderFrameExponentialBounds
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace BranchedFrameRegularity
open PlanarFieldEquations

variable [Fact LeftHalfPlaneExpBoundCalculus] [Fact TorusGaugeCylinderProperties] [Fact BranchedCylinderCoverProperties] [Fact CylinderCoverProperties] [Fact GaugeActionCoordFormulas] [Fact ScaledDerivBigOIffExpBound]
variable {y : Fin 4 → ℝ} {c : ℂ → FieldSpace}

theorem comp_expTwoThirds_three_halves_mul {A : Type} (f : ℂ → A) :
    (fun w => f (expTwoThirds (((3 / 2 : ℝ) : ℂ) * w))) = fun w => f (Complex.exp w) := by
  funext w; rw [expTwoThirds_three_halves_mul]

theorem expBounded_firstFiberPotential_toBranchedFrame_exp (hy : y ∈ allTypes) (hsm : ContDiffOn ℝ ∞ c puncturedPlane) (heq : ∀ z ∈ puncturedPlane, c z = fieldSymmetryAction negationLift (c (-z)))
    {s₀ : ℝ} (hs0 : s₀ ≤ Real.log (1 / 4)) (ha : ScaledDerivBigONearOrigin (-(1 / 10)) (1 / 4) (firstFiberPotential c)) :
    ∃ C, ExpBoundedOnLeftHalfPlane (-(3 / 20)) (s₀ / (3 / 2)) C fun w => firstFiberPotential (toBranchedFrame y c) (Complex.exp w) := by
  obtain ⟨Ca, hCa⟩ := ((Fact.out : ScaledDerivBigOIffExpBound) GaugeAlgebra (-(1 / 10)) (1 / 4) (firstFiberPotential c) (by norm_num) ha.1).1 ha
  have hsa : ContDiff ℝ ∞ (fun w => firstFiberPotential c (Complex.exp w)) := (contDiffOn_firstFiberPotential hsm).comp_contDiff contDiff_complexExp exp_mem_puncturedPlane
  obtain ⟨hO, C3, h3⟩ := contDiff_and_expBounded_adjointAction_torusExpIm s₀ (-y)
  obtain ⟨C5, h5⟩ := expBoundedOnLeftHalfPlane_bilinear hO hsa h3 (expBoundedOnLeftHalfPlane_mono hCa hs0) (ContinuousLinearMap.id ℝ (GaugeAlgebra →L[ℝ] GaugeAlgebra))
  have hfun : (fun w => (ContinuousLinearMap.id ℝ (GaugeAlgebra →L[ℝ] GaugeAlgebra)) (InfinitesimalGaugeAlgebra.adjointAction (torusExpIm (-y) w)) (firstFiberPotential c (Complex.exp w))) =
      fun w => firstFiberPotential (toBranchedFrame y c) (expTwoThirds w) := by
    funext w; rw [(components_toBranchedFrame_eq_adjointAction hy hsm heq w).2.2.1]; rfl
  rw [hfun] at h5
  have hf' : ContDiff ℝ ∞ (fun w => firstFiberPotential (toBranchedFrame y c) (expTwoThirds w)) :=
    (contDiffOn_firstFiberPotential (toBranchedFrame_contDiffOn_and_eq_gaugeAction hy hsm heq).1).comp_contDiff contDiff_expTwoThirds expTwoThirds_mem_puncturedPlane
  obtain ⟨C6, h6⟩ := expBoundedOnLeftHalfPlane_comp_mul hf' h5 (3 / 2) (by norm_num)
  rw [show ((0 : ℝ) + -(1 / 10)) * (3 / 2) = -(3 / 20) by norm_num, comp_expTwoThirds_three_halves_mul] at h6
  exact ⟨C6, h6⟩

theorem expBounded_secondFiberPotential_toBranchedFrame_exp (hy : y ∈ allTypes) (hsm : ContDiffOn ℝ ∞ c puncturedPlane) (heq : ∀ z ∈ puncturedPlane, c z = fieldSymmetryAction negationLift (c (-z)))
    {s₀ : ℝ} (hs0 : s₀ ≤ Real.log (1 / 4)) (ha : ScaledDerivBigONearOrigin (-(1 / 10)) (1 / 4) (secondFiberPotential c)) :
    ∃ C, ExpBoundedOnLeftHalfPlane (-(3 / 20)) (s₀ / (3 / 2)) C fun w => secondFiberPotential (toBranchedFrame y c) (Complex.exp w) := by
  obtain ⟨Ca, hCa⟩ := ((Fact.out : ScaledDerivBigOIffExpBound) GaugeAlgebra (-(1 / 10)) (1 / 4) (secondFiberPotential c) (by norm_num) ha.1).1 ha
  have hsa : ContDiff ℝ ∞ (fun w => secondFiberPotential c (Complex.exp w)) := (contDiffOn_secondFiberPotential hsm).comp_contDiff contDiff_complexExp exp_mem_puncturedPlane
  obtain ⟨hO, C3, h3⟩ := contDiff_and_expBounded_adjointAction_torusExpIm s₀ (-y)
  obtain ⟨C5, h5⟩ := expBoundedOnLeftHalfPlane_bilinear hO hsa h3 (expBoundedOnLeftHalfPlane_mono hCa hs0) (ContinuousLinearMap.id ℝ (GaugeAlgebra →L[ℝ] GaugeAlgebra))
  have hfun : (fun w => (ContinuousLinearMap.id ℝ (GaugeAlgebra →L[ℝ] GaugeAlgebra)) (InfinitesimalGaugeAlgebra.adjointAction (torusExpIm (-y) w)) (secondFiberPotential c (Complex.exp w))) =
      fun w => secondFiberPotential (toBranchedFrame y c) (expTwoThirds w) := by
    funext w; rw [(components_toBranchedFrame_eq_adjointAction hy hsm heq w).2.2.2.1]; rfl
  rw [hfun] at h5
  have hf' : ContDiff ℝ ∞ (fun w => secondFiberPotential (toBranchedFrame y c) (expTwoThirds w)) :=
    (contDiffOn_secondFiberPotential (toBranchedFrame_contDiffOn_and_eq_gaugeAction hy hsm heq).1).comp_contDiff contDiff_expTwoThirds expTwoThirds_mem_puncturedPlane
  obtain ⟨C6, h6⟩ := expBoundedOnLeftHalfPlane_comp_mul hf' h5 (3 / 2) (by norm_num)
  rw [show ((0 : ℝ) + -(1 / 10)) * (3 / 2) = -(3 / 20) by norm_num, comp_expTwoThirds_three_halves_mul] at h6
  exact ⟨C6, h6⟩

theorem expBounded_spinorField_toBranchedFrame_exp (hy : y ∈ allTypes) (hsm : ContDiffOn ℝ ∞ c puncturedPlane) (heq : ∀ z ∈ puncturedPlane, c z = fieldSymmetryAction negationLift (c (-z)))
    {s₀ : ℝ} (hs0 : s₀ ≤ Real.log (1 / 4)) (ha : ScaledDerivBigONearOrigin (-(coneExponent 0 / 2)) (1 / 4) (spinorField c)) :
    ∃ C, ExpBoundedOnLeftHalfPlane (-(1 / 2)) (s₀ / (3 / 2)) C fun w => spinorField (toBranchedFrame y c) (Complex.exp w) := by
  obtain ⟨Ca, hCa⟩ := ((Fact.out : ScaledDerivBigOIffExpBound) MatterSpace (-(coneExponent 0 / 2)) (1 / 4) (spinorField c) (by norm_num) ha.1).1 ha
  have hsa : ContDiff ℝ ∞ (fun w => spinorField c (Complex.exp w)) := (contDiffOn_spinorField hsm).comp_contDiff contDiff_complexExp exp_mem_puncturedPlane
  obtain ⟨hO, C3, h3⟩ := contDiff_and_expBounded_positiveAction_rotationLift s₀ (-y)
  obtain ⟨C5, h5⟩ := expBoundedOnLeftHalfPlane_bilinear hO hsa h3 (expBoundedOnLeftHalfPlane_mono hCa hs0) (ContinuousLinearMap.id ℝ (MatterSpace →L[ℝ] MatterSpace))
  have hfun : (fun w : ℂ => (ContinuousLinearMap.id ℝ (MatterSpace →L[ℝ] MatterSpace))
      (bifundamentalDoubletFirstRep.positiveAction (rotationLift (1 / 3 * w.im) (torusExp (-y) w.im))) (spinorField c (Complex.exp w))) =
      fun w => spinorField (toBranchedFrame y c) (expTwoThirds w) := by
    funext w; rw [(components_toBranchedFrame_eq_adjointAction hy hsm heq w).2.2.2.2]; rfl
  rw [hfun] at h5
  have hf' : ContDiff ℝ ∞ (fun w => spinorField (toBranchedFrame y c) (expTwoThirds w)) :=
    (contDiffOn_spinorField (toBranchedFrame_contDiffOn_and_eq_gaugeAction hy hsm heq).1).comp_contDiff contDiff_expTwoThirds expTwoThirds_mem_puncturedPlane
  obtain ⟨C6, h6⟩ := expBoundedOnLeftHalfPlane_comp_mul hf' h5 (3 / 2) (by norm_num)
  rw [show ((0 : ℝ) + -(coneExponent 0 / 2)) * (3 / 2) = -(1 / 2) by norm_num [coneExponent], comp_expTwoThirds_three_halves_mul] at h6
  exact ⟨C6, h6⟩

end BranchedFrameRegularity
end MonopoleEquations
