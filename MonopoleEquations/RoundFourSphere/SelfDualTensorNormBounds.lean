import MonopoleEquations.RoundFourSphere.ParallelTransportStatements
import MonopoleEquations.BubblingCompactness.QuaternionInversionDerivative
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ClutchingConjugateDecay
variable {r s : ℕ}

abbrev ZeroRepresentationSpace : Type := EuclideanSpace ℝ (Fin 0)
def zeroRepresentation (r s : ℕ) : QuaternionicRepresentation r s ZeroRepresentationSpace := ⟨0, fun _ => 0⟩

theorem zeroRepresentation_isQuaternionicUnitary : (zeroRepresentation r s).IsQuaternionicUnitary where
  quaternionMul_one := by ext v i; exact i.elim0
  quaternionMul_mul := fun _ _ => by ext v i; exact i.elim0
  inner_quaternionMul_left := fun _ _ _ => by simp [zeroRepresentation]
  contDiff_groupAction := contDiff_const
  groupAction_one := by ext v i; exact i.elim0
  groupAction_mul := fun _ _ => by ext v i; exact i.elim0
  inner_groupAction_left := fun _ _ _ => by simp [zeroRepresentation]
  groupAction_commute_quaternionMul := fun _ _ => by ext v i; exact i.elim0

theorem flat_isSmoothOn {U : Set RealFourSpace} (hU : IsOpen U) : Frame.flat.IsSmoothOn U :=
  ⟨hU, contDiffOn_const, fun _ _ => ⟨ContinuousLinearEquiv.refl ℝ RealFourSpace, rfl⟩⟩

theorem gaugeTransform_congr_apply (e : Frame) (g : RealFourSpace → GaugeAmbientAlgebra r s) {A A' : GaugePotential r s} {x : RealFourSpace} (h : A x = A' x) :
    gaugeTransform e g A x = gaugeTransform e g A' x := by
  simp [gaugeTransform, h]

theorem selfDualTensorMap_one_apply {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] (κ : W →L[ℝ] W') (w : SelfDualTensor W) (a : Fin 3) :
    selfDualTensorMap 1 κ w a = κ (w a) := by
  fin_cases a <;> simp [selfDualTensorMap, conjImMatrix, imCoords, imaginaryUnits, Fin.sum_univ_three]

theorem norm_sq_selfDualTensor {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (w : SelfDualTensor W) :
    ‖w‖ ^ 2 = ∑ a, ‖w a‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]

theorem norm_selfDualTensorMap_adjointAction {u : GaugeAmbientAlgebra r s} (hu : u ∈ unitary (GaugeAmbientAlgebra r s)) (w : SelfDualTensor (InfinitesimalGaugeAlgebra r s)) :
    ‖selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction u) w‖ = ‖w‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_selfDualTensor, norm_sq_selfDualTensor]
  simp [selfDualTensorMap_one_apply, InfinitesimalGaugeAlgebra.norm_adjointAction_of_mem_unitary hu]

theorem leftRightMulCLM_one_one (y : RealFourSpace) : leftRightMulCLM 1 1 y = y := by
  apply_fun toQuaternion using (fun a b h => by rw [← QuaternionInversion.ofQuaternion_toQuaternion a, h, QuaternionInversion.ofQuaternion_toQuaternion])
  simp [QuaternionInversion.toQuaternion_leftRightMulCLM]

theorem norm_leftRightMulCLM_apply (p q : ℍ) (y : RealFourSpace) : ‖leftRightMulCLM p q y‖ = ‖p‖ * ‖y‖ * ‖q‖ := by
  rw [← QuaternionInversion.norm_toQuaternion, QuaternionInversion.toQuaternion_leftRightMulCLM, norm_mul, norm_mul, norm_star, QuaternionInversion.norm_toQuaternion]

theorem opNorm_leftRightMulCLM_le_one {p q : ℍ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) : ‖leftRightMulCLM p q‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by simp [norm_leftRightMulCLM_apply, hp, hq]

theorem cotangentTensorMap_id_apply (O : RealFourSpace →L[ℝ] RealFourSpace) (X : CotangentTensor (InfinitesimalGaugeAlgebra r s)) (i : Fin 4) :
    pullbackTensorMap O (ContinuousLinearMap.id ℝ (InfinitesimalGaugeAlgebra r s)) X i = ∑ j, matrixEntry O j i • X j := by
  simp [pullbackTensorMap, matrixEntry]

theorem norm_cotangentTensorMap_id_apply_le_four_mul (O : RealFourSpace →L[ℝ] RealFourSpace) (X : CotangentTensor (InfinitesimalGaugeAlgebra r s)) (i : Fin 4) :
    ‖pullbackTensorMap O (ContinuousLinearMap.id ℝ (InfinitesimalGaugeAlgebra r s)) X i‖ ≤ 4 * (‖O‖ * ‖X‖) := by
  rw [cotangentTensorMap_id_apply]
  refine (norm_sum_le _ _).trans ?_
  have h : ∀ j, ‖matrixEntry O j i • X j‖ ≤ ‖O‖ * ‖X‖ := fun j => by
    rw [norm_smul]
    refine mul_le_mul ?_ (PiLp.norm_apply_le X j) (norm_nonneg _) (norm_nonneg _)
    calc ‖matrixEntry O j i‖ = ‖(O (EuclideanSpace.single i 1)) j‖ := rfl
      _ ≤ ‖O (EuclideanSpace.single i 1)‖ := PiLp.norm_apply_le _ j
      _ ≤ ‖O‖ * ‖(EuclideanSpace.single i (1 : ℝ) : RealFourSpace)‖ := O.le_opNorm _
      _ = ‖O‖ := by simp
  calc ∑ j, ‖matrixEntry O j i • X j‖ ≤ ∑ _j : Fin 4, ‖O‖ * ‖X‖ := Finset.sum_le_sum fun j _ => h j
    _ = 4 * (‖O‖ * ‖X‖) := by simp

theorem opNorm_le_sum_norm_apply_single {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (f : RealFourSpace →L[ℝ] W) :
    ‖f‖ ≤ ∑ i, ‖f (EuclideanSpace.single i 1)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun v => ?_
  have hv : v = ∑ i, v i • (EuclideanSpace.single i (1 : ℝ) : RealFourSpace) := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v]
    simp
  rw [hv, map_sum]
  refine (norm_sum_le _ _).trans ?_
  rw [← hv, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [map_smul, norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v i) (norm_nonneg _)

theorem antiSelfDualFieldStrength_gaugeTransform [Fact CurvatureGaugeCovariant] {U : Set RealFourSpace} (hU : IsOpen U) {A : GaugePotential r s} {g : RealFourSpace → GaugeAmbientAlgebra r s}
    (hA : ContDiffOn ℝ ∞ A U) (hg : IsSmoothUnitaryOn g U) {x : RealFourSpace} (hx : x ∈ U) :
    antiSelfDualFieldStrength Frame.flat (gaugeTransform Frame.flat g A) x = selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction (g x)) (antiSelfDualFieldStrength Frame.flat A x) := by
  have h2 := ((Fact.out : CurvatureGaugeCovariant) r s Frame.flat U A g (flat_isSmoothOn hU) hA hg).2.1 x hx
  ext1 a
  rw [selfDualTensorMap_one_apply]
  fin_cases a <;> simp [antiSelfDualFieldStrength, antiSelfDualComponents, cotangentTensorEntry, h2, map_sub]

theorem adjointAction_adjointAction (g h : GaugeAmbientAlgebra r s) (ξ : InfinitesimalGaugeAlgebra r s) : InfinitesimalGaugeAlgebra.adjointAction g (InfinitesimalGaugeAlgebra.adjointAction h ξ) = InfinitesimalGaugeAlgebra.adjointAction (g * h) ξ := by
  rw [InfinitesimalGaugeAlgebra.adjointAction_mul]; rfl

end ClutchingConjugateDecay
end MonopoleEquations
