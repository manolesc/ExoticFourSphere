import MonopoleEquations.BubblingCompactness.SelfDualPartConformalTransform
import MonopoleEquations.BubblingCompactness.QuaternionInversionChangeOfVariables
open scoped Quaternion RealInnerProductSpace ContDiff
open MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace QuaternionInversion
variable {r s : ℕ}

theorem flat_isSmoothOn {U : Set RealFourSpace} (hU : IsOpen U) : Frame.flat.IsSmoothOn U :=
  ⟨hU, contDiffOn_const, fun _ _ => ⟨ContinuousLinearEquiv.refl ℝ RealFourSpace, rfl⟩⟩

theorem isOpen_preimage_quaternionNegInv_diff_zero {U : Set RealFourSpace} (hU : IsOpen U) : IsOpen (quaternionNegInv ⁻¹' U \ {0}) := by
  have h := contDiffOn_quaternionNegInv.continuousOn.isOpen_inter_preimage isOpen_compl_singleton hU
  rwa [Set.diff_eq, Set.inter_comm]

theorem cotangentTensorMap_id_apply (O : RealFourSpace →L[ℝ] RealFourSpace) (X : CotangentTensor (InfinitesimalGaugeAlgebra r s)) (i : Fin 4) :
    pullbackTensorMap O (ContinuousLinearMap.id ℝ (InfinitesimalGaugeAlgebra r s)) X i = ∑ j, matrixEntry O j i • X j := by
  simp [pullbackTensorMap, matrixEntry]

theorem sum_matrixEntry_mul_eq_matrixEntry_comp (O O' : RealFourSpace →L[ℝ] RealFourSpace) (k i : Fin 4) :
    ∑ j, matrixEntry O' k j * matrixEntry O j i = matrixEntry (O' ∘L O) k i := by
  conv_rhs => rw [matrixEntry, ContinuousLinearMap.comp_apply,
    ← (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr (O (EuclideanSpace.single i 1))]
  simp [matrixEntry, map_sum, map_smul, mul_comm]

theorem cotangentTensorMap_id_leftInverse_of_comp_eq_id (O O' : RealFourSpace →L[ℝ] RealFourSpace) (h : O' ∘L O = ContinuousLinearMap.id ℝ RealFourSpace)
    (X : CotangentTensor (InfinitesimalGaugeAlgebra r s)) :
    pullbackTensorMap O (ContinuousLinearMap.id ℝ (InfinitesimalGaugeAlgebra r s)) (pullbackTensorMap O' (ContinuousLinearMap.id ℝ (InfinitesimalGaugeAlgebra r s)) X) = X := by
  refine PiLp.ext fun i => ?_
  simp only [cotangentTensorMap_id_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  have : ∀ k, ∑ j, matrixEntry O j i * matrixEntry O' k j = if k = i then 1 else 0 := by
    intro k
    rw [show (∑ j, matrixEntry O j i * matrixEntry O' k j) = ∑ j, matrixEntry O' k j * matrixEntry O j i from
      Finset.sum_congr rfl fun j _ => mul_comm _ _, sum_matrixEntry_mul_eq_matrixEntry_comp, h]
    simp [matrixEntry, EuclideanSpace.single_apply]
  simp [this]

theorem fderiv_quaternionNegInv_comp_fderiv_eq_id {y : RealFourSpace} (hy : y ≠ 0) :
    fderiv ℝ quaternionNegInv (quaternionNegInv y) ∘L fderiv ℝ quaternionNegInv y = ContinuousLinearMap.id ℝ RealFourSpace := by
  have h1 := (hasFDerivAt_quaternionNegInv (quaternionNegInv_ne_zero hy)).differentiableAt.hasFDerivAt
  have h2 := (hasFDerivAt_quaternionNegInv hy).differentiableAt.hasFDerivAt
  have h := h1.comp y h2
  have hid : quaternionNegInv ∘ quaternionNegInv = id := funext quaternionNegInv_quaternionNegInv
  rw [hid] at h
  exact h.unique (hasFDerivAt_id y)

theorem flatFieldStrengthNormSq_eq_sum_factorNormSq [Fact TwoFormDecomposition] (A : GaugePotential r s) (y : RealFourSpace) :
    flatFieldStrengthNormSq A y = ∑ f, factorNormSq f (selfDualFieldStrength Frame.flat A y) + ∑ f, factorNormSq f (antiSelfDualFieldStrength Frame.flat A y) := by
  rw [flatFieldStrengthNormSq, sum_norm_sq_cotangentTensor_apply_eq, ((Fact.out : TwoFormDecomposition).eq_selfDual_add_antiSelfDual_of_skew _ (fieldStrength_swap Frame.flat A y)).2.1,
    norm_sq_eq_sum_factorNormSq, norm_sq_eq_sum_factorNormSq]
  rfl

end QuaternionInversion
open QuaternionInversion

theorem negInvPullbackIsConformal [Fact FieldStrengthPullbackNaturality] [Fact TwoFormDecomposition] [Fact LeftRightMulIsDoubleCover] : NegInvPullbackIsConformal := by
  intro r s A U hU hA
  have hW := isOpen_preimage_quaternionNegInv_diff_zero hU
  have hPC := (Fact.out : FieldStrengthPullbackNaturality) r s Frame.flat Frame.flat (quaternionNegInv ⁻¹' U \ {0}) U quaternionNegInv
    (fderiv ℝ quaternionNegInv) A (flat_isSmoothOn hW) (flat_isSmoothOn hU)
    (contDiffOn_quaternionNegInv.mono fun x hx => hx.2) (fun x hx => hx.1) (fun x _ => by simp [Frame.flat]) hA
  obtain ⟨hsm, hcurv, -, -⟩ := hPC
  refine ⟨⟨contDiffOn_quaternionNegInv, fun y => ⟨quaternionNegInv_quaternionNegInv y, norm_quaternionNegInv y⟩⟩, hsm, ?_, ?_,
    fun u T hT => integrableOn_iff_and_integral_comp_quaternionNegInv u T hT⟩
  · intro w hw
    have hw0 : w ≠ 0 := hw.2
    have hrel : ∀ i j, fieldStrength Frame.flat (pullbackPotential A quaternionNegInv (fderiv ℝ quaternionNegInv)) w i j =
        ∑ m, ∑ n, (matrixEntry ((‖w‖⁻¹ ^ 2) • leftRightMulCLM (star (unitQuaternion w)) (star (starUnitQuaternion w))) m i *
          matrixEntry ((‖w‖⁻¹ ^ 2) • leftRightMulCLM (star (unitQuaternion w)) (star (starUnitQuaternion w))) n j) •
          fieldStrength Frame.flat A (quaternionNegInv w) m n := by
      intro i j; rw [hcurv w hw i j, fderiv_quaternionNegInv hw0]
    obtain ⟨hP, hM⟩ := selfDualPart_antiSelfDualPart_conformal_transform (fieldStrength Frame.flat A (quaternionNegInv w))
      (fieldStrength Frame.flat (pullbackPotential A quaternionNegInv (fderiv ℝ quaternionNegInv)) w) (‖w‖⁻¹ ^ 2) (unitQuaternion w) (starUnitQuaternion w)
      (norm_unitQuaternion hw0) (norm_starUnitQuaternion hw0) (fieldStrength_swap _ _ _) hrel
    have h8 : ∀ x : ℝ, ((‖w‖⁻¹ ^ 2) ^ 2) ^ 2 * x = x / ‖w‖ ^ 8 := by
      intro x; rw [← pow_mul, ← pow_mul, inv_pow, div_eq_inv_mul]
    have hPf : ∀ f, factorNormSq f (selfDualFieldStrength Frame.flat (pullbackPotential A quaternionNegInv (fderiv ℝ quaternionNegInv)) w) =
        factorNormSq f (selfDualFieldStrength Frame.flat A (quaternionNegInv w)) / ‖w‖ ^ 8 := by
      intro f; simp only [selfDualFieldStrength]; rw [hP, factorNormSq_smul, factorNormSq_selfDualTensorMap _ _ (norm_unitQuaternion hw0), h8]
    have hMf : ∀ f, factorNormSq f (antiSelfDualFieldStrength Frame.flat (pullbackPotential A quaternionNegInv (fderiv ℝ quaternionNegInv)) w) =
        factorNormSq f (antiSelfDualFieldStrength Frame.flat A (quaternionNegInv w)) / ‖w‖ ^ 8 := by
      intro f; simp only [antiSelfDualFieldStrength]; rw [hM, factorNormSq_smul, factorNormSq_selfDualTensorMap _ _ (norm_starUnitQuaternion hw0), h8]
    intro f
    refine ⟨hPf f, hMf f, ?_⟩
    rw [flatFieldStrengthNormSq_eq_sum_factorNormSq, flatFieldStrengthNormSq_eq_sum_factorNormSq]
    simp only [hPf, hMf, ← Finset.sum_div, add_div]
  · intro y hy
    simp only [pullbackPotential]
    rw [quaternionNegInv_quaternionNegInv]
    exact cotangentTensorMap_id_leftInverse_of_comp_eq_id _ _ (fderiv_quaternionNegInv_comp_fderiv_eq_id hy.2) _

instance instFactNegInvPullbackIsConformal [Fact FieldStrengthPullbackNaturality] [Fact TwoFormDecomposition] [Fact LeftRightMulIsDoubleCover] :
    Fact NegInvPullbackIsConformal := ⟨negInvPullbackIsConformal⟩

end MonopoleEquations
