import MonopoleEquations.ControlledCharts.NearIdentityChangeData
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter
noncomputable section
namespace MonopoleEquations.NearIdentityCoordinateChange
open MonopoleEquations.BubbleGluing

theorem inverse_one : (1 : RealFourSpace →L[ℝ] RealFourSpace).inverse = 1 := by exact ContinuousLinearMap.inverse_id
theorem det_one : (1 : RealFourSpace →L[ℝ] RealFourSpace).det = 1 := by simp [ContinuousLinearMap.det]
theorem complexLinearPartCLM_sub_one [Fact OrthogonalComplexStructureFacts] (A : RealFourSpace →L[ℝ] RealFourSpace) : complexLinearPartCLM (A - 1) = complexLinearPart A - 1 := by
  rw [map_sub, complexLinearPartCLM_apply, complexLinearPartCLM_apply, complexLinearPart_one]

variable {B : ℝ} [Fact UniformDerivBoundsClosedUnderAlgebra] [Fact UniformBoundsInvLogDetInvSqrt]

theorem hasUniformDerivBounds_const_one : HasUniformDerivBounds 16 (unitBallDomain (B := B)) 1 fun _ (_ : RealFourSpace) => (1 : RealFourSpace →L[ℝ] RealFourSpace) :=
  hasUniformDerivBounds_const 16 unitBallDomain 1 (fun _ => 1) ⟨1, fun i => by simp⟩ (fun _ => zero_le_one)

theorem hasUniformDerivBounds_inverse_and_logAbsDet_fderiv_map : HasUniformDerivBounds 16 (unitBallDomain (B := B)) 1 (fun i x => (fderiv ℝ i.map x).inverse) ∧
    HasUniformDerivBounds 16 (unitBallDomain (B := B)) 1 (fun i x => Real.log |(fderiv ℝ i.map x).det|) :=
  hasUniformDerivBounds_inverse_and_logDet (1 / 2) (by norm_num) hasUniformDerivBounds_fderiv_map (fun i x hx v => half_norm_le_norm_fderiv_map_apply i x hx v)

theorem hasUniformDerivBounds_inverse_sub_and_logAbsDet_sub : HasUniformDerivBounds 16 (unitBallDomain (B := B)) deviation (fun i x => (fderiv ℝ i.map x).inverse - (1 : RealFourSpace →L[ℝ] RealFourSpace).inverse) ∧
    HasUniformDerivBounds 16 (unitBallDomain (B := B)) deviation fun i x => Real.log |(fderiv ℝ i.map x).det| - Real.log |(1 : RealFourSpace →L[ℝ] RealFourSpace).det| := by
  have hl : ∀ (i : SmallNearIdentityData B), ∀ x ∈ unitBallDomain i, ∀ v : RealFourSpace, 1 / 2 * ‖v‖ ≤ ‖fderiv ℝ i.map x v‖ :=
    fun i x hx v => half_norm_le_norm_fderiv_map_apply i x hx v
  have hl' : ∀ (i : SmallNearIdentityData B), ∀ x ∈ unitBallDomain i, ∀ v : RealFourSpace, 1 / 2 * ‖v‖ ≤ ‖(1 : RealFourSpace →L[ℝ] RealFourSpace) v‖ :=
    fun i x hx v => by rw [ContinuousLinearMap.one_apply]; linarith [norm_nonneg v]
  exact hasUniformDerivBounds_inverse_sub_and_logDet_sub (1 / 2) (by norm_num) hasUniformDerivBounds_fderiv_map hl hasUniformDerivBounds_const_one hl' hasUniformDerivBounds_fderiv_map_sub_one

theorem hasUniformDerivBounds_inverse_fderiv_map_sub_one : HasUniformDerivBounds 16 (unitBallDomain (B := B)) deviation (fun i x => (fderiv ℝ i.map x).inverse - 1) :=
  hasUniformDerivBounds_congr _ hasUniformDerivBounds_inverse_sub_and_logAbsDet_sub.1 (fun i x _ => Eventually.of_forall fun y => by rw [inverse_one])

theorem hasUniformDerivBounds_logAbsDetFDeriv : HasUniformDerivBounds 16 (unitBallDomain (B := B)) deviation (fun i => logAbsDetFDeriv i) :=
  hasUniformDerivBounds_congr _ hasUniformDerivBounds_inverse_sub_and_logAbsDet_sub.2 (fun i x _ => Eventually.of_forall fun y => by simp [logAbsDetFDeriv, det_one])

variable [Fact UniformDerivBoundsClosedUnderComp]

theorem hasUniformDerivBounds_transformedPotential (hB : 0 ≤ B) : HasUniformDerivBounds 16 (unitBallDomain (B := B)) 1 (fun i => transformedPotential i) :=
  hasUniformDerivBounds_congr _ (hasUniformDerivBounds_add (hasUniformDerivBounds_mono 1 16 (hasUniformDerivBounds_potential_comp_map hB) (by norm_num) 1 zero_le_one (by simp))
    (hasUniformDerivBounds_mono 1 16 hasUniformDerivBounds_logAbsDetFDeriv le_rfl 1 zero_le_one deviation_le_one_mul_one_apply)) (fun i x _ => Eventually.of_forall fun y => rfl)

theorem hasUniformDerivBounds_fderiv_fderiv_potential_comp_sub (hB : 0 ≤ B) : HasUniformDerivBounds 15 (unitBallDomain (B := B)) deviation (fun i y =>
    fderiv ℝ (fderiv ℝ (fun z => i.potential (i.map z))) y - fderiv ℝ (fderiv ℝ i.potential) (i.map y)) := by
  have m1 : HasUniformDerivBounds 15 (unitBallDomain (B := B)) 1 (fun i => fderiv ℝ i.potential ∘ i.map) :=
    hasUniformDerivBounds_mono 1 15 (hasUniformDerivBounds_fderiv_potential_comp_map hB) (by norm_num) 1 zero_le_one (by simp)
  have m2 : HasUniformDerivBounds 15 (unitBallDomain (B := B)) 1 (fun i => fderiv ℝ (fderiv ℝ i.potential) ∘ i.map) :=
    hasUniformDerivBounds_mono 1 15 (hasUniformDerivBounds_fderiv_fderiv_potential_comp_map hB) (by norm_num) 1 zero_le_one (by simp)
  have m3 : HasUniformDerivBounds 15 (unitBallDomain (B := B)) 1 (fun i => fderiv ℝ i.map) :=
    hasUniformDerivBounds_mono 1 15 hasUniformDerivBounds_fderiv_map (by norm_num) 1 zero_le_one (by simp)
  have m4 : HasUniformDerivBounds 15 (unitBallDomain (B := B)) deviation (fun i y => fderiv ℝ i.map y - 1) :=
    hasUniformDerivBounds_mono deviation 15 hasUniformDerivBounds_fderiv_map_sub_one (by norm_num) 1 zero_le_one deviation_le_one_mul_deviation
  have t1 := hasUniformDerivBounds_mono deviation 15 (hasUniformDerivBounds_bilinear covectorCompBilinearL m1 hasUniformDerivBounds_fderiv_fderiv_map) le_rfl 1 zero_le_one one_apply_mul_deviation_le
  have t2 := hasUniformDerivBounds_mono deviation 15 (hasUniformDerivBounds_bilinear precompSecondArgL m3 (hasUniformDerivBounds_mono deviation 15 (hasUniformDerivBounds_bilinear precompFirstArgL m2 m4) le_rfl 1 zero_le_one one_apply_mul_deviation_le))
    le_rfl 1 zero_le_one one_apply_mul_deviation_le
  have t3 := hasUniformDerivBounds_mono deviation 15 (hasUniformDerivBounds_bilinear precompSecondArgL m4 m2) le_rfl 1 zero_le_one deviation_mul_one_apply_le
  refine hasUniformDerivBounds_congr _ (hasUniformDerivBounds_add (hasUniformDerivBounds_add t1 t2) t3) (fun i x hx => ?_)
  filter_upwards [isOpen_ball.mem_nhds hx] with y hy
  rw [fderiv_fderiv_comp (isSmoothNear_map i y hy) (isSmoothNear_potential_map hB i y hy), covectorCompBilinearL_add_precomp_sub_eq]
  rfl

theorem hasUniformDerivBounds_complexSecondDeriv_transformed_sub (hB : 0 ≤ B) : HasUniformDerivBounds 14 (unitBallDomain (B := B)) deviation (fun i y => complexSecondDeriv (transformedPotential i) y - complexSecondDeriv i.potential (i.map y)) := by
  have h1 := hasUniformDerivBounds_clm_apply complexSecondDerivCLM (hasUniformDerivBounds_mono deviation 14 (hasUniformDerivBounds_fderiv_fderiv_potential_comp_sub hB) (by norm_num) 1 zero_le_one deviation_le_one_mul_deviation)
  have h2 := hasUniformDerivBounds_clm_apply complexSecondDerivCLM (hasUniformDerivBounds_fderiv (hasUniformDerivBounds_fderiv (hasUniformDerivBounds_logAbsDetFDeriv (B := B))))
  refine hasUniformDerivBounds_congr _ (hasUniformDerivBounds_add h1 h2) (fun i x hx => ?_)
  filter_upwards [isOpen_ball.mem_nhds hx] with y hy
  have s1 : IsSmoothNear (fun z => i.potential (i.map z)) y := (hasUniformDerivBounds_potential_comp_map hB).1 i y hy
  have s2 : IsSmoothNear (logAbsDetFDeriv i) y := hasUniformDerivBounds_logAbsDetFDeriv.1 i y hy
  rw [complexSecondDeriv_eq_complexSecondDerivCLM, complexSecondDeriv_eq_complexSecondDerivCLM, show transformedPotential i = fun z => i.potential (i.map z) + logAbsDetFDeriv i z from rfl, fderiv_fderiv_add s1 s2]
  simp only [map_add, map_sub]
  abel

theorem hasUniformDerivBounds_complexSecondDeriv_potential_comp (hB : 0 ≤ B) : HasUniformDerivBounds 14 (unitBallDomain (B := B)) 1 (fun i y => complexSecondDeriv i.potential (i.map y)) :=
  hasUniformDerivBounds_congr _ (hasUniformDerivBounds_clm_apply complexSecondDerivCLM (hasUniformDerivBounds_mono 1 14 (hasUniformDerivBounds_fderiv_fderiv_potential_comp_map hB) (by norm_num) 1 zero_le_one (by simp)))
    (fun i x _ => Eventually.of_forall fun y => complexSecondDeriv_eq_complexSecondDerivCLM i.potential (i.map y))

theorem hasUniformDerivBounds_complexSecondDeriv_transformedPotential (hB : 0 ≤ B) : HasUniformDerivBounds 14 (unitBallDomain (B := B)) 1 (fun i y => complexSecondDeriv (transformedPotential i) y) :=
  hasUniformDerivBounds_congr _ (hasUniformDerivBounds_add (hasUniformDerivBounds_complexSecondDeriv_potential_comp hB) (hasUniformDerivBounds_mono 1 14 (hasUniformDerivBounds_complexSecondDeriv_transformed_sub hB) le_rfl 1 zero_le_one deviation_le_one_mul_one_apply))
    (fun i x _ => Eventually.of_forall fun y => by abel)

variable [Fact OrthogonalComplexStructureFacts]

theorem hasUniformDerivBounds_complexLinearPart_inv : HasUniformDerivBounds 16 (unitBallDomain (B := B)) deviation (fun i y => complexLinearPart (fderiv ℝ i.map y).inverse ∘L fderiv ℝ i.map y - 1) ∧
    HasUniformDerivBounds 16 (unitBallDomain (B := B)) 1 (fun i y => complexLinearPart (fderiv ℝ i.map y).inverse) ∧
    HasUniformDerivBounds 16 (unitBallDomain (B := B)) deviation (fun i y => complexLinearPart (fderiv ℝ i.map y).inverse - 1) := by
  have p1 : HasUniformDerivBounds 16 (unitBallDomain (B := B)) deviation (fun i y => complexLinearPart (fderiv ℝ i.map y).inverse - 1) :=
    hasUniformDerivBounds_congr _ (hasUniformDerivBounds_clm_apply complexLinearPartCLM hasUniformDerivBounds_inverse_fderiv_map_sub_one) (fun i x _ => Eventually.of_forall fun y => (complexLinearPartCLM_sub_one _).symm)
  refine ⟨?_, hasUniformDerivBounds_congr _ (hasUniformDerivBounds_clm_apply complexLinearPartCLM hasUniformDerivBounds_inverse_and_logAbsDet_fderiv_map.1) (fun i x _ => Eventually.of_forall fun y => rfl), p1⟩
  refine hasUniformDerivBounds_congr _ (hasUniformDerivBounds_add (hasUniformDerivBounds_mono deviation 16 (hasUniformDerivBounds_bilinear operatorCompL p1 hasUniformDerivBounds_fderiv_map) le_rfl 1 zero_le_one deviation_mul_one_apply_le) hasUniformDerivBounds_fderiv_map_sub_one)
    (fun i x _ => Eventually.of_forall fun y => ?_)
  ext1 v
  simp only [operatorCompL_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply]
  abel

end MonopoleEquations.NearIdentityCoordinateChange
