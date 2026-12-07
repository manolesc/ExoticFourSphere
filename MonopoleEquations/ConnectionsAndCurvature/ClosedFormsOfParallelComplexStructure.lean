import MonopoleEquations.ConnectionsAndCurvature.StandardSymplecticFormClosed
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace WedgePairingCalculus

variable {e : Frame} {U : Set RealFourSpace} {x : RealFourSpace}

theorem connectionFormICurvature_typeOneOne_selfDualPart_wedge (hKC : ParallelComplexStructureIdentities) (hRS : CurvatureTensorSymmetries) (he : e.IsSmoothOn U) (hK : e.HasParallelComplexStructureOn U)
    (hx : x ∈ U) : IsTypeOneOne (e.connectionFormICurvature x) ∧ selfDualComponents ℝ (e.connectionFormICurvature x) 0 = -e.scalarCurvature x / 4 ∧
      wedgePairing (e.connectionFormICurvature x) (e.connectionFormICurvature x) = e.scalarCurvature x ^ 2 / 16 -
        (∑ j, ∑ k, (e.contractedCurvature x j k - if j = k then e.scalarCurvature x / 4 else 0) ^ 2) / 4 := by
  obtain ⟨-, hq, h0, h1, h2⟩ := hKC.curvatureSelfDualBlock_eq he hK x hx
  have hr : ∀ i j, e.connectionFormICurvature x i j = (e.selfDualCurvatureQuaternion x i j).imI := fun i j => ((hq i j).2.2).symm
  have s := fun i j k l => hRS.curvatureTensor_antisymm_last_pair he x hx i j k l
  have hI : ∀ i j, (e.selfDualCurvatureQuaternion x i j).imI = (e.curvatureTensor x i j 0 1 + e.curvatureTensor x i j 2 3) / 2 := by
    intro i j
    simp [Frame.selfDualCurvatureQuaternion, Fin.sum_univ_four, quaternionBasis, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul]
    linarith [s i j 0 1, s i j 2 3]
  have hJ : ∀ i j, e.curvatureTensor x i j 0 2 + e.curvatureTensor x i j 3 1 = 0 := by
    intro i j
    have h := (hq i j).1
    simp [Frame.selfDualCurvatureQuaternion, Fin.sum_univ_four, quaternionBasis, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul] at h
    linarith [s i j 0 2, s i j 1 3]
  have hK' : ∀ i j, e.curvatureTensor x i j 0 3 + e.curvatureTensor x i j 1 2 = 0 := by
    intro i j
    have h := (hq i j).2.1
    simp [Frame.selfDualCurvatureQuaternion, Fin.sum_univ_four, quaternionBasis, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul] at h
    linarith [s i j 0 3, s i j 1 2]
  have hA : IsAlgebraicCurvatureTensor (fun i j k l => e.curvatureTensor x i j k l) :=
    ⟨hRS.curvatureTensor_antisymm_first_pair e x, hRS.curvatureTensor_antisymm_last_pair he x hx, hRS.curvatureTensor_pair_symm he x hx, hRS.curvatureTensor_cyclic_sum_eq_zero he x hx⟩
  have s0 : selfDualComponents ℝ (e.connectionFormICurvature x) 0 = -e.scalarCurvature x / 4 := by
    rw [selfDualPart_zero, hr, hr, ← Quaternion.imI_add, h0]; simp [imaginaryUnits]
  have s1 : selfDualComponents ℝ (e.connectionFormICurvature x) 1 = 0 := by
    rw [selfDualPart_one, hr, hr, ← Quaternion.imI_add, h1]; simp
  have s2 : selfDualComponents ℝ (e.connectionFormICurvature x) 2 = 0 := by
    rw [selfDualPart_two, hr, hr, ← Quaternion.imI_add, h2]; simp
  refine ⟨⟨s1, s2⟩, s0, ?_⟩
  have hm : ∀ b, antiSelfDualComponents ℝ (e.connectionFormICurvature x) b =
      antiSelfDualCoords (fun i j => (e.curvatureTensor x i j 0 1 + e.curvatureTensor x i j 2 3) / 2) b := by
    intro b; fin_cases b <;> simp [antiSelfDualPart_zero, antiSelfDualPart_one, antiSelfDualPart_two, antiSelfDualCoords, hr, hI]
  have key := sum_sq_selfDualBlock_eq_sum_sq_contractionTracelessPart_div_four hA hJ hK'
  simp only [Fin.sum_univ_three] at key
  have hric : ∑ j, ∑ k, (e.contractedCurvature x j k - if j = k then e.scalarCurvature x / 4 else 0) ^ 2 =
      ∑ j, ∑ k, contractionTracelessPart (fun i j k l => e.curvatureTensor x i j k l) j k ^ 2 := rfl
  rw [wedgePairing_apply, s0, s1, s2, hm 0, hm 1, hm 2, hric, ← key]
  ring

theorem closedForms_ddcForm_of_hasParallelComplexStructureOn (hPA : ParallelMapProperties) (hKC : ParallelComplexStructureIdentities) (hRS : CurvatureTensorSymmetries) (hRI : CurvatureIdentities) (hCT : CurvatureOfInducedConnections)
    (he : e.IsSmoothOn U) (hK : e.HasParallelComplexStructureOn U) :
    IsClosedTwoFormOn e 0 U (fun _ => standardSymplecticForm) ∧ IsClosedTwoFormOn e 0 U e.connectionFormICurvature ∧
    (∀ x ∈ U, IsTypeOneOne (e.connectionFormICurvature x) ∧ selfDualComponents ℝ (e.connectionFormICurvature x) 0 = -e.scalarCurvature x / 4 ∧
      wedgePairing (e.connectionFormICurvature x) (e.connectionFormICurvature x) = e.scalarCurvature x ^ 2 / 16 -
        (∑ j, ∑ k, (e.contractedCurvature x j k - if j = k then e.scalarCurvature x / 4 else 0) ^ 2) / 4) ∧
    ∀ f, ContDiffOn ℝ ∞ f U → IsClosedTwoFormOn e 0 U (ddcForm e f) ∧ ∀ x ∈ U, IsTypeOneOne (ddcForm e f x) ∧
      wedgePairing (ddcForm e f x) standardSymplecticForm = 2 * divCovariantDeriv e (0 : Connection ℝ) f x ∧
      ∀ F : ℝ → ℝ, ContDiffAt ℝ 2 F (f x) → ddcForm e (fun y => F (f y)) x =
        deriv F (f x) • ddcForm e f x +
        deriv (deriv F) (f x) • wedgeOneForm (covariantDeriv e (0 : Connection ℝ) f x) (dcForm e f x) := by
  refine ⟨isClosedTwoFormOn_standardSymplecticForm hPA hKC he hK,
    (isClosedTwoFormOn_extDerivOneForm_and_exact hRI hCT hRS hPA (α := e.connectionFormICoeff) (f := fun _ => (0 : ℝ)) he).1 (contDiffOn_connectionFormICoeff he),
    fun x hx => connectionFormICurvature_typeOneOne_selfDualPart_wedge hKC hRS he hK hx, fun f hf =>
    ⟨(isClosedTwoFormOn_extDerivOneForm_and_exact hRI hCT hRS hPA (α := dcForm e f) (f := fun _ => (0 : ℝ)) he).1 (contDiffOn_dcForm he hf),
      fun x hx => ?_⟩⟩
  have h := hKC.selfDualPart_d_complexGrad_eq he hK hf x hx
  have d0 : selfDualComponents ℝ (ddcForm e f x) 0 = divCovariantDeriv e (0 : Connection ℝ) f x := by
    have := h 0; simp at this; exact this
  have d1 : selfDualComponents ℝ (ddcForm e f x) 1 = 0 := by
    have := h 1; simp at this; exact this
  have d2 : selfDualComponents ℝ (ddcForm e f x) 2 = 0 := by
    have := h 2; simp at this; exact this
  refine ⟨⟨d1, d2⟩, ?_, fun F hF => ddcForm_comp he hf hx F hF⟩
  rw [(wedgePairing_wedgeOneForm_complexStructure 0 0 (ddcForm e f x)).2.2.2.2.1, d0]

end WedgePairingCalculus
end MonopoleEquations
