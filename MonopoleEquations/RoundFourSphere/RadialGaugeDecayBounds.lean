import MonopoleEquations.RoundFourSphere.RadialGaugePotential
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace RadialGaugeRotation
variable {r s : ℕ}

variable {v : TwoChartConnection r s}

abbrev ZeroRepresentationSpace : Type := EuclideanSpace ℝ (Fin 0)
def zeroRepresentation (r s : ℕ) : QuaternionicRepresentation r s ZeroRepresentationSpace := ⟨0, fun _ => 0⟩

theorem zeroRepresentation_isQuaternionicUnitary : (zeroRepresentation r s).IsQuaternionicUnitary where
  quaternionMul_one := ContinuousLinearMap.ext fun _ => Subsingleton.elim _ _
  quaternionMul_mul _ _ := ContinuousLinearMap.ext fun _ => Subsingleton.elim _ _
  inner_quaternionMul_left _ v w := by rw [Subsingleton.elim v 0, Subsingleton.elim w 0]; simp
  contDiff_groupAction := contDiff_const
  groupAction_one := ContinuousLinearMap.ext fun _ => Subsingleton.elim _ _
  groupAction_mul _ _ := ContinuousLinearMap.ext fun _ => Subsingleton.elim _ _
  inner_groupAction_left _ v w := by rw [Subsingleton.elim v 0, Subsingleton.elim w 0]; simp
  groupAction_commute_quaternionMul _ _ := ContinuousLinearMap.ext fun _ => Subsingleton.elim _ _

theorem exists_sq_norm_fieldStrength_potential_le [Fact EnergyDensityProperties] (hv : v.IsSmoothAntiSelfDual) : ∃ C, 0 ≤ C ∧ ∀ y, ‖fieldStrength Frame.flat v.potential y‖ ^ 2 ≤ C := by
  have E := (Fact.out : EnergyDensityProperties) r s ZeroRepresentationSpace (zeroRepresentation r s) 0 zeroRepresentation_isQuaternionicUnitary v hv
  obtain ⟨C, hC⟩ := E.1
  have hsq := E.2.2.2.1
  have hle : ∀ y : RealFourSpace, ((1 + ‖y‖ ^ 2)⁻¹) ^ 4 ≤ 1 := fun y =>
    pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ‖y‖]))
  have C0 : 0 ≤ C := by
    have h1 := hC 0
    have h0 := E.2.2.1 0
    simp at h1
    linarith
  refine ⟨C, C0, fun y => ?_⟩
  rw [hsq y]
  calc v.energyDensity y ≤ C * ((1 + ‖y‖ ^ 2)⁻¹) ^ 4 := hC y
    _ ≤ C * 1 := mul_le_mul_of_nonneg_left (hle y) C0
    _ = C := mul_one C

variable [Fact SegmentTransportProperties] [Fact RadialGaugeExistsUnique] [Fact NegInvPullbackIsConformal]

theorem norm_fieldStrength_radialGaugePotentialPullback (hv : v.IsSmoothAntiSelfDual) {y : RealFourSpace} (hy : y ≠ 0) :
    ‖fieldStrength Frame.flat (radialGaugePotentialPullback v) y‖ = ‖fieldStrength Frame.flat v.potential y‖ := by
  have h : ∀ i j, ‖fieldStrength Frame.flat (radialGaugePotentialPullback v) y i j‖ = ‖fieldStrength Frame.flat v.potential y i j‖ := fun i j => by
    rw [fieldStrength_radialGaugePotentialPullback hv hy, InfinitesimalGaugeAlgebra.norm_adjointAction_of_mem_unitary ((isSmoothUnitaryOn_star_radialFraming hv).mem_unitary y hy)]
  have h2 := QuaternionInversion.sum_norm_sq_cotangentTensor_apply_eq (fieldStrength Frame.flat (radialGaugePotentialPullback v) y)
  have h3 := QuaternionInversion.sum_norm_sq_cotangentTensor_apply_eq (fieldStrength Frame.flat v.potential y)
  simp only [h] at h2
  have h4 := h2.symm.trans h3
  rw [← Real.sqrt_sq (norm_nonneg (fieldStrength Frame.flat (radialGaugePotentialPullback v) y)), h4, Real.sqrt_sq (norm_nonneg _)]

theorem exists_norm_antiSelfDualFieldStrength_le [Fact EnergyDensityProperties] (hv : v.IsSmoothAntiSelfDual) : ∃ C, ∀ y, y ≠ 0 → ‖antiSelfDualFieldStrength Frame.flat (radialGaugePotentialPullback v) y‖ ≤ C := by
  obtain ⟨C, C0, hC⟩ := exists_sq_norm_fieldStrength_potential_le hv
  refine ⟨‖antiSelfDualComponents (InfinitesimalGaugeAlgebra r s)‖ * (1 + C), fun y hy => ?_⟩
  have h1 : ‖fieldStrength Frame.flat (radialGaugePotentialPullback v) y‖ ≤ 1 + C := by
    rw [norm_fieldStrength_radialGaugePotentialPullback hv hy]
    have := hC y
    nlinarith [norm_nonneg (fieldStrength Frame.flat v.potential y), sq_nonneg (‖fieldStrength Frame.flat v.potential y‖ - 1)]
  have h2 : ‖antiSelfDualComponents (InfinitesimalGaugeAlgebra r s) (fieldStrength Frame.flat (radialGaugePotentialPullback v) y)‖ ≤ ‖antiSelfDualComponents (InfinitesimalGaugeAlgebra r s)‖ * ‖fieldStrength Frame.flat (radialGaugePotentialPullback v) y‖ :=
    (antiSelfDualComponents (InfinitesimalGaugeAlgebra r s)).le_opNorm (fieldStrength Frame.flat (radialGaugePotentialPullback v) y)
  have h3 : antiSelfDualFieldStrength Frame.flat (radialGaugePotentialPullback v) y = antiSelfDualComponents (InfinitesimalGaugeAlgebra r s) (fieldStrength Frame.flat (radialGaugePotentialPullback v) y) := rfl
  rw [h3]
  exact h2.trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))

theorem norm_cotangentTensorMap_id_le (O : RealFourSpace →L[ℝ] RealFourSpace) (X : CotangentTensor (InfinitesimalGaugeAlgebra r s)) :
    ‖pullbackTensorMap O (ContinuousLinearMap.id ℝ (InfinitesimalGaugeAlgebra r s)) X‖ ≤ 8 * (‖O‖ * ‖X‖) := by
  have hc : ∀ i, ‖pullbackTensorMap O (ContinuousLinearMap.id ℝ (InfinitesimalGaugeAlgebra r s)) X i‖ ≤ 4 * (‖O‖ * ‖X‖) := by
    intro i
    rw [QuaternionInversion.cotangentTensorMap_id_apply]
    calc ‖∑ j, matrixEntry O j i • X j‖ ≤ ∑ j, ‖matrixEntry O j i • X j‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin 4, ‖O‖ * ‖X‖ := Finset.sum_le_sum fun j _ => by
          rw [norm_smul]
          have h1 : ‖matrixEntry O j i‖ ≤ ‖O‖ := by
            calc ‖matrixEntry O j i‖ = ‖O (EuclideanSpace.single i 1) j‖ := rfl
              _ ≤ ‖O (EuclideanSpace.single i 1)‖ := PiLp.norm_apply_le _ _
              _ ≤ ‖O‖ * ‖(EuclideanSpace.single i 1 : RealFourSpace)‖ := O.le_opNorm _
              _ = ‖O‖ := by simp
          exact mul_le_mul h1 (PiLp.norm_apply_le X j) (norm_nonneg _) (norm_nonneg _)
      _ = 4 * (‖O‖ * ‖X‖) := by simp
  have hsq : ‖pullbackTensorMap O (ContinuousLinearMap.id ℝ (InfinitesimalGaugeAlgebra r s)) X‖ ^ 2 ≤ (8 * (‖O‖ * ‖X‖)) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc ∑ i, ‖pullbackTensorMap O (ContinuousLinearMap.id ℝ (InfinitesimalGaugeAlgebra r s)) X i‖ ^ 2
        ≤ ∑ _i : Fin 4, (4 * (‖O‖ * ‖X‖)) ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hc i) 2
      _ ≤ (8 * (‖O‖ * ‖X‖)) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          nlinarith [sq_nonneg (‖O‖ * ‖X‖)]
  have hp : 0 ≤ 8 * (‖O‖ * ‖X‖) := by positivity
  nlinarith [norm_nonneg (pullbackTensorMap O (ContinuousLinearMap.id ℝ (InfinitesimalGaugeAlgebra r s)) X)]

theorem norm_fderiv_quaternionNegInv_le [Fact LeftRightMulIsDoubleCover] {y : RealFourSpace} (hy : y ≠ 0) : ‖fderiv ℝ quaternionNegInv y‖ ≤ ‖y‖⁻¹ ^ 2 := by
  rw [QuaternionInversion.fderiv_quaternionNegInv hy, norm_smul]
  have h1 : ‖star (QuaternionInversion.unitQuaternion y)‖ = 1 := by rw [norm_star, QuaternionInversion.norm_unitQuaternion hy]
  have h2 : ‖star (QuaternionInversion.starUnitQuaternion y)‖ = 1 := by rw [norm_star, QuaternionInversion.norm_starUnitQuaternion hy]
  have hA : ‖leftRightMulCLM (star (QuaternionInversion.unitQuaternion y)) (star (QuaternionInversion.starUnitQuaternion y))‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      rw [((Fact.out : LeftRightMulIsDoubleCover).2.2.1 _ _ h1 h2).1 x, one_mul]
  have h3 : ‖(‖y‖⁻¹ ^ 2 : ℝ)‖ = ‖y‖⁻¹ ^ 2 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [h3]
  calc _ ≤ ‖y‖⁻¹ ^ 2 * 1 := mul_le_mul_of_nonneg_left hA (by positivity)
    _ = _ := mul_one _

theorem exists_norm_radialGaugePotentialPullback_le_div_sq [Fact LeftRightMulIsDoubleCover] (hv : v.IsSmoothAntiSelfDual) : ∃ C, ∀ y, 1 ≤ ‖y‖ → ‖radialGaugePotentialPullback v y‖ ≤ C / ‖y‖ ^ 2 := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : RealFourSpace) 1).exists_bound_of_continuousOn
    (contDiff_radialGaugePotential hv).continuous.continuousOn
  refine ⟨8 * M, fun y hy => ?_⟩
  have hy0 : y ≠ 0 := by
    intro h; rw [h, norm_zero] at hy; linarith
  have hq : quaternionNegInv y ∈ closedBall (0 : RealFourSpace) 1 := by
    rw [mem_closedBall_zero_iff, QuaternionInversion.norm_quaternionNegInv]; exact inv_le_one_of_one_le₀ hy
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM _ hq)
  calc ‖radialGaugePotentialPullback v y‖ ≤ 8 * (‖fderiv ℝ quaternionNegInv y‖ * ‖radialGaugePotential v (quaternionNegInv y)‖) := norm_cotangentTensorMap_id_le _ _
    _ ≤ 8 * (‖y‖⁻¹ ^ 2 * M) := by
        have := mul_le_mul (norm_fderiv_quaternionNegInv_le hy0) (hM _ hq) (norm_nonneg _) (by positivity)
        linarith
    _ = 8 * M / ‖y‖ ^ 2 := by rw [inv_pow]; ring

end RadialGaugeRotation
end MonopoleEquations
