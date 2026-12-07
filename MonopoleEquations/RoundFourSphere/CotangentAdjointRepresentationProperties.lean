import MonopoleEquations.RoundFourSphere.CotangentAdjointRepresentation
open scoped ContDiff Topology RealInnerProductSpace Quaternion
noncomputable section
namespace MonopoleEquations
namespace CotangentAdjointRepresentation
variable {r s : ℕ} {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

theorem flat_structureCoeff_eq_zero (i j k : Fin 4) (x : RealFourSpace) : Frame.flat.structureCoeff i j k x = 0 := by
  have h : ∀ a : Fin 4, Frame.flat.basisVector a = fun _ => EuclideanSpace.single a (1 : ℝ) := fun _ => rfl
  simp [Frame.structureCoeff, VectorField.lieBracket_eq, h]

theorem flat_connectionCoeff_eq_zero (i j k : Fin 4) (x : RealFourSpace) : Frame.flat.connectionCoeff i j k x = 0 := by
  simp [Frame.connectionCoeff, flat_structureCoeff_eq_zero]

theorem flat_antiSelfDualConnectionForm_eq_zero (x : RealFourSpace) (i : Fin 4) : Frame.flat.antiSelfDualConnectionForm x i = 0 := by
  simp [Frame.antiSelfDualConnectionForm, flat_connectionCoeff_eq_zero]

theorem orthogonalSum_fst_sum (f : Fin 4 → OrthogonalSum W W') : (∑ i, f i).fst = ∑ i, (f i).fst :=
  map_sum (WithLp.fstL 2 ℝ W W') f Finset.univ

theorem orthogonalSum_snd_sum (f : Fin 4 → OrthogonalSum W W') : (∑ i, f i).snd = ∑ i, (f i).snd :=
  map_sum (WithLp.sndL 2 ℝ W W') f Finset.univ

theorem orthogonalSumProd_fst {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (f : X →L[ℝ] W) (g : X →L[ℝ] W')
    (x : X) : (orthogonalSumProd f g x).fst = f x := rfl

theorem orthogonalSumProd_snd {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (f : X →L[ℝ] W) (g : X →L[ℝ] W')
    (x : X) : (orthogonalSumProd f g x).snd = g x := rfl

theorem leftRightMulMatrix_one_quaternionBasis_zero (i n : Fin 4) : leftRightMulMatrix 1 (quaternionBasis i) 0 n = if n = i then 1 else 0 := by
  fin_cases i <;> fin_cases n <;>
    simp [leftRightMulMatrix, quaternionCoords, quaternionBasis, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]

theorem leftRightMulMatrix_one_quaternionBasis_succ (i n : Fin 4) (c : Fin 3) : leftRightMulMatrix 1 (quaternionBasis i) c.succ n = -imCoords (quaternionBasis i * star (quaternionBasis n)) c := by
  fin_cases i <;> fin_cases n <;> fin_cases c <;>
    simp [leftRightMulMatrix, quaternionCoords, imCoords, quaternionBasis, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]

theorem covariantDerivAlong_flat_adjoint_eq_negativeSpinor (A a : GaugePotential r s) (i : Fin 4) (y : RealFourSpace) :
    covariantDerivAlong Frame.flat ((adjointConnection A).cotangentTensor Frame.flat) i a y = covariantDerivAlong Frame.flat ((cotangentAdjointRepresentation r s).negativeSpinorConnection Frame.flat A) i a y := by
  refine PiLp.ext fun j => ?_
  simp [covariantDerivAlong, Connection.cotangentTensor, QuaternionicRepresentation.negativeSpinorConnection, flat_antiSelfDualConnectionForm_eq_zero, flat_connectionCoeff_eq_zero, adjointConnection, cotangentAdjointRepresentation_infinitesimalAction_apply]

theorem chiralOperatorAdjoint_zero_eq_fst (A a : GaugePotential r s) (y : RealFourSpace) :
    (cotangentAdjointRepresentation r s).chiralOperatorAdjoint Frame.flat A a y 0 = (codiffSelfDualOperator Frame.flat (adjointConnection A) a y).fst := by
  have hD : (cotangentAdjointRepresentation r s).chiralOperatorAdjoint Frame.flat A a y =
      -∑ i, (cotangentAdjointRepresentation r s).quaternionMul (quaternionBasis i) (covariantDerivAlong Frame.flat ((cotangentAdjointRepresentation r s).negativeSpinorConnection Frame.flat A) i a y) := rfl
  have hd : codiffSelfDualOperator Frame.flat (adjointConnection A) a y =
      ∑ i, codiffSelfDualSymbol (InfinitesimalGaugeAlgebra r s) i (covariantDerivAlong Frame.flat ((cotangentAdjointRepresentation r s).negativeSpinorConnection Frame.flat A) i a y) := by
    simp only [codiffSelfDualOperator, covariantFirstOrderOperator, covariantDerivAlong_flat_adjoint_eq_negativeSpinor]
  rw [hD, hd]
  rw [orthogonalSum_fst_sum]
  simp [cotangentAdjointRepresentation_quaternionMul_apply, leftRightMulMatrix_one_quaternionBasis_zero, codiffSelfDualSymbol, orthogonalSumProd_fst]

theorem chiralOperatorAdjoint_succ_eq_neg_snd (A a : GaugePotential r s) (y : RealFourSpace) (c : Fin 3) :
    (cotangentAdjointRepresentation r s).chiralOperatorAdjoint Frame.flat A a y c.succ = -(codiffSelfDualOperator Frame.flat (adjointConnection A) a y).snd c := by
  have hD : (cotangentAdjointRepresentation r s).chiralOperatorAdjoint Frame.flat A a y =
      -∑ i, (cotangentAdjointRepresentation r s).quaternionMul (quaternionBasis i) (covariantDerivAlong Frame.flat ((cotangentAdjointRepresentation r s).negativeSpinorConnection Frame.flat A) i a y) := rfl
  have hd : codiffSelfDualOperator Frame.flat (adjointConnection A) a y =
      ∑ i, codiffSelfDualSymbol (InfinitesimalGaugeAlgebra r s) i (covariantDerivAlong Frame.flat ((cotangentAdjointRepresentation r s).negativeSpinorConnection Frame.flat A) i a y) := by
    simp only [codiffSelfDualOperator, covariantFirstOrderOperator, covariantDerivAlong_flat_adjoint_eq_negativeSpinor]
  rw [hD, hd]
  rw [orthogonalSum_snd_sum]
  simp [cotangentAdjointRepresentation_quaternionMul_apply, leftRightMulMatrix_one_quaternionBasis_succ, codiffSelfDualSymbol, orthogonalSumProd_snd]

theorem codiffSelfDualOperator_eq_zero_iff (A a : GaugePotential r s) (y : RealFourSpace) :
    codiffSelfDualOperator Frame.flat (adjointConnection A) a y = 0 ↔ (cotangentAdjointRepresentation r s).chiralOperatorAdjoint Frame.flat A a y = 0 := by
  constructor
  · intro h
    refine PiLp.ext fun m => ?_
    refine Fin.cases ?_ (fun c => ?_) m
    · rw [chiralOperatorAdjoint_zero_eq_fst, h]; simp
    · rw [chiralOperatorAdjoint_succ_eq_neg_snd, h]; simp
  · intro h
    have h1 : (codiffSelfDualOperator Frame.flat (adjointConnection A) a y).fst = 0 := by
      rw [← chiralOperatorAdjoint_zero_eq_fst, h]; simp
    have h2 : (codiffSelfDualOperator Frame.flat (adjointConnection A) a y).snd = 0 := PiLp.ext fun c => by
      have := chiralOperatorAdjoint_succ_eq_neg_snd A a y c
      rw [h] at this
      simp only [PiLp.zero_apply] at this ⊢
      exact neg_eq_zero.mp this.symm
    apply WithLp.ofLp_injective
    exact Prod.ext h1 h2

theorem codiffSelfDualL2Kernel_eq_chiralAdjointL2Kernel (v : TwoChartConnection r s) : v.codiffSelfDualL2Kernel = v.chiralAdjointL2Kernel (cotangentAdjointRepresentation r s) := by
  ext α
  simp only [TwoChartConnection.codiffSelfDualL2Kernel, TwoChartConnection.chiralAdjointL2Kernel, Set.mem_setOf_eq, codiffSelfDualOperator_eq_zero_iff]

end CotangentAdjointRepresentation
open CotangentAdjointRepresentation

theorem cotangentAdjointRepresentationProperties_holds : CotangentAdjointRepresentationProperties := fun _ _ =>
  ⟨cotangentAdjointRepresentation_isQuaternionicUnitary, cotangentAdjointRepresentation_quaternionMul_apply, cotangentAdjointRepresentation_groupAction_apply, cotangentAdjointRepresentation_infinitesimalAction_apply, fun A a y => ⟨chiralOperatorAdjoint_zero_eq_fst A a y, chiralOperatorAdjoint_succ_eq_neg_snd A a y⟩, codiffSelfDualL2Kernel_eq_chiralAdjointL2Kernel⟩

instance instFactPaddingPropertiesHold : Fact CotangentAdjointRepresentationProperties := ⟨cotangentAdjointRepresentationProperties_holds⟩

end MonopoleEquations
