import MonopoleEquations.ControlledCharts.TransformedPotentialCoercivity
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter
noncomputable section
namespace MonopoleEquations.NearIdentityCoordinateChange
open MonopoleEquations.BubbleGluing

variable {B : ℝ} [Fact UniformDerivBoundsClosedUnderAlgebra] [Fact UniformBoundsInvLogDetInvSqrt] [Fact UniformDerivBoundsClosedUnderComp] [Fact OrthogonalComplexStructureFacts]

theorem hasUniformDerivBounds_weight_smul_complexLinearPart_comp_sub : HasUniformDerivBounds 12 (constUnitBall (B := B)) (fun j => weightBoundFamily j * mapDeviationFamily j)
    (fun j y => j.1.weight y • (complexLinearPart (fderiv ℝ j.1.map y).inverse ∘L fderiv ℝ j.1.map y - 1)) := by
  have h1 : HasUniformDerivBounds 12 (constUnitBall (B := B)) mapDeviationFamily
      (fun j y => complexLinearPart (fderiv ℝ j.1.map y).inverse ∘L fderiv ℝ j.1.map y - 1) :=
    hasUniformDerivBounds_mono mapDeviationFamily 12 (hasUniformDerivBounds_constUnitBall_of_unitBallDomain hasUniformDerivBounds_complexLinearPart_inv.1) (by norm_num) 1 zero_le_one (fun j => by simp [mapDeviationFamily, deviation])
  have h2 : HasUniformDerivBounds 12 (constUnitBall (B := B)) weightBoundFamily (fun j => j.1.weight) := hasUniformDerivBounds_constUnitBall_of_unitBallDomain hasUniformDerivBounds_weight
  exact hasUniformDerivBounds_congr _ (hasUniformDerivBounds_bilinear (ContinuousLinearMap.lsmul ℝ ℝ) h2 h1)
    (fun j x _ => Eventually.of_forall fun y => rfl)

theorem hasUniformDerivBounds_complexSecondDeriv_potential_sub (hB : 0 ≤ B) : HasUniformDerivBounds 12 (constUnitBall (B := B)) mapDeviationFamily (fun j y => complexSecondDeriv j.1.potential (j.1.map y) - complexSecondDeriv (transformedPotential j.1) y) := by
  have h : HasUniformDerivBounds 12 (constUnitBall (B := B)) mapDeviationFamily (fun j y => complexSecondDeriv (transformedPotential j.1) y - complexSecondDeriv j.1.potential (j.1.map y)) :=
    hasUniformDerivBounds_mono mapDeviationFamily 12 (hasUniformDerivBounds_constUnitBall_of_unitBallDomain (hasUniformDerivBounds_complexSecondDeriv_transformed_sub hB)) (by norm_num) 1 zero_le_one (fun j => by simp [mapDeviationFamily, deviation])
  exact hasUniformDerivBounds_congr _ (hasUniformDerivBounds_clm_apply (-ContinuousLinearMap.id ℝ (RealFourSpace →L[ℝ] RealFourSpace)) h)
    (fun j x _ => Eventually.of_forall fun y => by simp)

theorem hasUniformDerivBounds_weight_smul_adjointConj_sub (hB : 0 ≤ B) : HasUniformDerivBounds 12 (constUnitBall (B := B)) (fun j => weightBoundFamily j * mapDeviationFamily j)
    (fun j y => j.1.weight y • (adjointConj (complexLinearPart (fderiv ℝ j.1.map y).inverse).inverse (complexSecondDeriv j.1.potential (j.1.map y)) -
      complexSecondDeriv (transformedPotential j.1) y)) := by
  have hA : HasUniformDerivBounds 12 (constUnitBall (B := B)) 1 (fun j y => (complexLinearPart (fderiv ℝ j.1.map y).inverse).inverse) :=
    hasUniformDerivBounds_mono 1 12 hasUniformDerivBounds_inv_complexLinearPart_inv.1 (by norm_num) 1 zero_le_one (by simp)
  have hA1 : HasUniformDerivBounds 12 (constUnitBall (B := B)) mapDeviationFamily (fun j y => (complexLinearPart (fderiv ℝ j.1.map y).inverse).inverse - 1) :=
    hasUniformDerivBounds_mono mapDeviationFamily 12 hasUniformDerivBounds_inv_complexLinearPart_inv.2 (by norm_num) 1 zero_le_one (by simp)
  have hH : HasUniformDerivBounds 12 (constUnitBall (B := B)) 1 (fun j y => complexSecondDeriv j.1.potential (j.1.map y)) :=
    hasUniformDerivBounds_mono 1 12 (hasUniformDerivBounds_constUnitBall_of_unitBallDomain (hasUniformDerivBounds_complexSecondDeriv_potential_comp hB)) (by norm_num) 1 zero_le_one (by simp)
  have t1 := hasUniformDerivBounds_mono mapDeviationFamily 12 (hasUniformDerivBounds_bilinear operatorCompL (hasUniformDerivBounds_bilinear operatorCompL (hasUniformDerivBounds_clm_apply adjointCLM hA1) hH) hA) le_rfl 1 zero_le_one
    (fun j => by simp)
  have t2 := hasUniformDerivBounds_mono mapDeviationFamily 12 (hasUniformDerivBounds_bilinear operatorCompL hH hA1) le_rfl 1 zero_le_one one_apply_mul_mapDeviationFamily_le
  have h : HasUniformDerivBounds 12 (constUnitBall (B := B)) mapDeviationFamily (fun j y => adjointConj (complexLinearPart (fderiv ℝ j.1.map y).inverse).inverse
      (complexSecondDeriv j.1.potential (j.1.map y)) - complexSecondDeriv (transformedPotential j.1) y) :=
    hasUniformDerivBounds_congr _ (hasUniformDerivBounds_add (hasUniformDerivBounds_add t1 t2) (hasUniformDerivBounds_complexSecondDeriv_potential_sub hB)) (fun j x _ => Eventually.of_forall fun y => adjointConj_sub_eq _ _ _)
  exact hasUniformDerivBounds_congr _ (hasUniformDerivBounds_bilinear (ContinuousLinearMap.lsmul ℝ ℝ) (hasUniformDerivBounds_constUnitBall_of_unitBallDomain hasUniformDerivBounds_weight) h)
    (fun j x _ => Eventually.of_forall fun y => rfl)

theorem potentialLogVolume_sub (u v : RealFourSpace → ℝ) (x y : RealFourSpace) : potentialLogVolume u x - potentialLogVolume v y =
    -(Real.log |(inverseSqrt (complexSecondDeriv u x)).det| - Real.log |(inverseSqrt (complexSecondDeriv v y)).det|) + (v y - u x) := by
  simp only [potentialLogVolume, Frame.volumeDensity, potentialFrame, Real.log_inv]
  ring

variable [Fact ComplexSecondDerivCalculus]

theorem hasUniformDerivBounds_weight_mul_potentialLogVolume_sub (hB : 0 < B) : HasUniformDerivBounds 12 (constUnitBall (B := B)) (fun j => weightBoundFamily j * mapDeviationFamily j)
    (fun j y => j.1.weight y * (potentialLogVolume j.1.potential (j.1.map y) - potentialLogVolume (transformedPotential j.1) y)) := by
  have hB0 : 0 ≤ B := hB.le
  have hc : 0 < B⁻¹ / 2 := by positivity
  have hH : HasUniformDerivBounds 12 (constUnitBall (B := B)) 1 (fun j y => complexSecondDeriv j.1.potential (j.1.map y)) :=
    hasUniformDerivBounds_mono 1 12 (hasUniformDerivBounds_constUnitBall_of_unitBallDomain (hasUniformDerivBounds_complexSecondDeriv_potential_comp hB0)) (by norm_num) 1 zero_le_one (by simp)
  have hH' : HasUniformDerivBounds 12 (constUnitBall (B := B)) 1 (fun j y => complexSecondDeriv (transformedPotential j.1) y) :=
    hasUniformDerivBounds_mono 1 12 (hasUniformDerivBounds_constUnitBall_of_unitBallDomain (hasUniformDerivBounds_complexSecondDeriv_transformedPotential hB0)) (by norm_num) 1 zero_le_one (by simp)
  have pH : ∀ (j : HalfMarginData B), ∀ x ∈ constUnitBall j, complexSecondDeriv j.1.potential (j.1.map x) ∈ posDefOperators ∧
      ∀ v, B⁻¹ / 2 * ‖v‖ ^ 2 ≤ ⟪complexSecondDeriv j.1.potential (j.1.map x) v, v⟫ := fun j x hx =>
    ⟨mem_posDefOperators_of_coercive hc ((Fact.out : ComplexSecondDerivCalculus).complexSecondDeriv_selfAdjoint_complexLinear (isSmoothNear_potential_map hB0 j.1 x hx)).1 (norm_sq_le_inner_complexSecondDeriv_potential_map hB0 j x hx), norm_sq_le_inner_complexSecondDeriv_potential_map hB0 j x hx⟩
  have pH' : ∀ (j : HalfMarginData B), ∀ x ∈ constUnitBall j, complexSecondDeriv (transformedPotential j.1) x ∈ posDefOperators ∧
      ∀ v, B⁻¹ / 2 * ‖v‖ ^ 2 ≤ ⟪complexSecondDeriv (transformedPotential j.1) x v, v⟫ := fun j x hx =>
    ⟨mem_posDefOperators_of_coercive hc ((Fact.out : ComplexSecondDerivCalculus).complexSecondDeriv_selfAdjoint_complexLinear ((hasUniformDerivBounds_transformedPotential hB0).1 j.1 x hx)).1 (norm_sq_le_inner_complexSecondDeriv_transformedPotential hB0 j x hx), norm_sq_le_inner_complexSecondDeriv_transformedPotential hB0 j x hx⟩
  obtain ⟨hP, c1, hc1, hl1⟩ := hasUniformDerivBounds_inverseSqrt_and_lower_bound _ hc hH pH
  obtain ⟨hP', c2, hc2, hl2⟩ := hasUniformDerivBounds_inverseSqrt_and_lower_bound _ hc hH' pH'
  have hd := hasUniformDerivBounds_inverseSqrt_sub _ hc hH pH hH' pH' (hasUniformDerivBounds_complexSecondDeriv_potential_sub hB0)
  have hm : 0 < min c1 c2 := lt_min hc1 hc2
  have D := (hasUniformDerivBounds_inverse_sub_and_logDet_sub (min c1 c2) hm hP (fun j x hx v => (mul_le_mul_of_nonneg_right (min_le_left _ _)
    (norm_nonneg v)).trans (hl1 j x hx v)) hP' (fun j x hx v => (mul_le_mul_of_nonneg_right
    (min_le_right _ _) (norm_nonneg v)).trans (hl2 j x hx v)) hd).2
  have hl : HasUniformDerivBounds 12 (constUnitBall (B := B)) mapDeviationFamily (fun j => logAbsDetFDeriv j.1) :=
    hasUniformDerivBounds_mono mapDeviationFamily 12 (hasUniformDerivBounds_constUnitBall_of_unitBallDomain hasUniformDerivBounds_logAbsDetFDeriv) (by norm_num) 1 zero_le_one (fun j => by simp [mapDeviationFamily, deviation])
  have Z : HasUniformDerivBounds 12 (constUnitBall (B := B)) mapDeviationFamily (fun j y => potentialLogVolume j.1.potential (j.1.map y) - potentialLogVolume (transformedPotential j.1) y) :=
    hasUniformDerivBounds_congr _ (hasUniformDerivBounds_add (hasUniformDerivBounds_clm_apply (-ContinuousLinearMap.id ℝ ℝ) D) hl)
      (fun j x _ => Eventually.of_forall fun y => by
        beta_reduce
        rw [potentialLogVolume_sub]; simp [transformedPotential])
  exact hasUniformDerivBounds_congr _ (hasUniformDerivBounds_bilinear (ContinuousLinearMap.mul ℝ ℝ) (hasUniformDerivBounds_constUnitBall_of_unitBallDomain hasUniformDerivBounds_weight) Z)
    (fun j x _ => Eventually.of_forall fun y => rfl)

end MonopoleEquations.NearIdentityCoordinateChange
