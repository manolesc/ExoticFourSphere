import MonopoleEquations.WeightedAnalysis.ModelCoefficientProperties
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
import MonopoleEquations.WeightedAnalysis.CosAddSinMulFixedVectors
open scoped Quaternion RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath
namespace ExponentialProductFixedVectors

theorem rightMatrixAction_apply {ι : Type} [Fintype ι] (M : ι → ι → ℍ) (v : QuaternionInnerProductSpace ι) (i : ι) :
    QuaternionInnerProductSpace.rightMatrixAction M v i = ∑ j, v j * M i j := rfl
theorem leftMul_apply {ι : Type} [Fintype ι] (a : ℍ) (v : QuaternionInnerProductSpace ι) (i : ι) : QuaternionInnerProductSpace.leftMul a v i = a * v i := rfl

def imaginaryRotationMatrix : Fin 3 → Fin 3 → ℝ := ![![0, 0, 1], ![0, 0, 0], ![-1, 0, 0]]
def rightMulJ : MatterSpace →L[ℝ] MatterSpace := QuaternionInnerProductSpace.rightMatrixAction fun i j => if i = j then imaginaryUnits 1 else 0
def bifundamentalComplexStructure : MatterSpace →L[ℝ] MatterSpace := QuaternionInnerProductSpace.rightMatrixAction (blockDiagonal (fun i j => if i.2 = j.2 then ((complexMulMatrix Complex.I i.1 j.1 : ℝ) : ℍ) else 0) 0)
def secondBlockComplexStructure : MatterSpace →L[ℝ] MatterSpace := QuaternionInnerProductSpace.rightMatrixAction (blockDiagonal 0 fun a b => ((complexMulMatrix Complex.I a b : ℝ) : ℍ))
def tripletHalfRotation : MatterSpace →L[ℝ] MatterSpace := QuaternionInnerProductSpace.rightMatrixAction (blockDiagonal (fun i j => if i.1 = j.1 then ((imaginaryRotationMatrix i.2 j.2 : ℝ) : ℍ) else 0) 0)

theorem rightMulJ_apply (v : MatterSpace) (i : BifundamentalIndex ⊕ Fin 2) : rightMulJ v i = v i * imaginaryUnits 1 := by
  simp [rightMulJ, rightMatrixAction_apply]
theorem bifundamentalComplexStructure_inl (v : MatterSpace) (a : Fin 2) (k : Fin 3) :
    bifundamentalComplexStructure v (.inl (a, k)) = ![-v (.inl (1, k)), v (.inl (0, k))] a := by
  fin_cases a <;> simp [bifundamentalComplexStructure, rightMatrixAction_apply, blockDiagonal, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two,
    Fin.sum_univ_three, complexMulMatrix] <;> fin_cases k <;> simp
theorem bifundamentalComplexStructure_inr (v : MatterSpace) (b : Fin 2) : bifundamentalComplexStructure v (.inr b) = 0 := by
  simp [bifundamentalComplexStructure, rightMatrixAction_apply, blockDiagonal, Fintype.sum_sum_type]
theorem secondBlockComplexStructure_inl (v : MatterSpace) (i : BifundamentalIndex) : secondBlockComplexStructure v (.inl i) = 0 := by
  simp [secondBlockComplexStructure, rightMatrixAction_apply, blockDiagonal, Fintype.sum_sum_type]
theorem secondBlockComplexStructure_inr (v : MatterSpace) (b : Fin 2) : secondBlockComplexStructure v (.inr b) = ![-v (.inr 1), v (.inr 0)] b := by
  fin_cases b <;> simp [secondBlockComplexStructure, rightMatrixAction_apply, blockDiagonal, Fintype.sum_sum_type, Fin.sum_univ_two, complexMulMatrix]
theorem tripletHalfRotation_inl (v : MatterSpace) (a : Fin 2) (k : Fin 3) :
    tripletHalfRotation v (.inl (a, k)) = ![v (.inl (a, 2)), 0, -v (.inl (a, 0))] k := by
  fin_cases a <;> fin_cases k <;> simp [tripletHalfRotation, rightMatrixAction_apply, blockDiagonal, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fin.sum_univ_two, Fin.sum_univ_three, imaginaryRotationMatrix]
theorem tripletHalfRotation_inr (v : MatterSpace) (b : Fin 2) : tripletHalfRotation v (.inr b) = 0 := by
  simp [tripletHalfRotation, rightMatrixAction_apply, blockDiagonal, Fintype.sum_sum_type]

theorem imaginaryUnitAction_one_apply (v : MatterSpace) (i : BifundamentalIndex ⊕ Fin 2) : imaginaryUnitAction 1 v i = imaginaryUnits 1 * v i := rfl

attribute [local simp] rightMulJ_apply bifundamentalComplexStructure_inl bifundamentalComplexStructure_inr secondBlockComplexStructure_inl secondBlockComplexStructure_inr tripletHalfRotation_inl tripletHalfRotation_inr imaginaryUnitAction_one_apply mul_assoc imaginaryUnits_mul_self
  ContinuousLinearMap.mul_apply

theorem rightMulJ_mul_self : rightMulJ * rightMulJ = -1 := by
  refine ContinuousLinearMap.ext fun v => PiLp.ext fun i => ?_; simp
theorem imaginaryUnitAction_one_mul_self : imaginaryUnitAction 1 * imaginaryUnitAction 1 = -1 := by
  refine ContinuousLinearMap.ext fun v => PiLp.ext fun i => ?_; simp [← mul_assoc]
theorem tripletHalfRotation_cube : tripletHalfRotation * tripletHalfRotation * tripletHalfRotation = -tripletHalfRotation := by
  refine ContinuousLinearMap.ext fun v => PiLp.ext fun i => ?_; rcases i with ⟨a, k⟩ | b
  · fin_cases k <;> simp
  · simp
theorem bifundamentalComplexStructure_cube : bifundamentalComplexStructure * bifundamentalComplexStructure * bifundamentalComplexStructure = -bifundamentalComplexStructure := by
  refine ContinuousLinearMap.ext fun v => PiLp.ext fun i => ?_; rcases i with ⟨a, k⟩ | b
  · fin_cases a <;> simp
  · simp
theorem secondBlockComplexStructure_cube : secondBlockComplexStructure * secondBlockComplexStructure * secondBlockComplexStructure = -secondBlockComplexStructure := by
  refine ContinuousLinearMap.ext fun v => PiLp.ext fun i => ?_; rcases i with ⟨a, k⟩ | b
  · simp
  · fin_cases b <;> simp
theorem tripletHalfRotation_mul_secondBlockComplexStructure : tripletHalfRotation * secondBlockComplexStructure = 0 := by
  refine ContinuousLinearMap.ext fun v => PiLp.ext fun i => ?_; rcases i with ⟨a, k⟩ | b
  · fin_cases k <;> simp
  · simp
theorem secondBlockComplexStructure_mul_tripletHalfRotation : secondBlockComplexStructure * tripletHalfRotation = 0 := by
  refine ContinuousLinearMap.ext fun v => PiLp.ext fun i => ?_; rcases i with ⟨a, k⟩ | b
  · simp
  · fin_cases b <;> simp
theorem bifundamentalComplexStructure_mul_secondBlockComplexStructure : bifundamentalComplexStructure * secondBlockComplexStructure = 0 := by
  refine ContinuousLinearMap.ext fun v => PiLp.ext fun i => ?_; rcases i with ⟨a, k⟩ | b
  · fin_cases a <;> simp
  · simp
theorem secondBlockComplexStructure_mul_bifundamentalComplexStructure : secondBlockComplexStructure * bifundamentalComplexStructure = 0 := by
  refine ContinuousLinearMap.ext fun v => PiLp.ext fun i => ?_; rcases i with ⟨a, k⟩ | b
  · simp
  · fin_cases b <;> simp
theorem complexStructures_mul_self_add_mul_self_eq_neg_one : bifundamentalComplexStructure * bifundamentalComplexStructure + secondBlockComplexStructure * secondBlockComplexStructure = -1 := by
  refine ContinuousLinearMap.ext fun v => PiLp.ext fun i => ?_; rcases i with ⟨a, k⟩ | b
  · fin_cases a <;> simp
  · fin_cases b <;> simp
theorem commute_rightMulJ_tripletHalfRotation : Commute rightMulJ tripletHalfRotation := by
  show rightMulJ * tripletHalfRotation = tripletHalfRotation * rightMulJ
  refine ContinuousLinearMap.ext fun v => PiLp.ext fun i => ?_; rcases i with ⟨a, k⟩ | b
  · fin_cases k <;> simp
  · simp
theorem commute_rightMulJ_bifundamentalComplexStructure : Commute rightMulJ bifundamentalComplexStructure := by
  show rightMulJ * bifundamentalComplexStructure = bifundamentalComplexStructure * rightMulJ
  refine ContinuousLinearMap.ext fun v => PiLp.ext fun i => ?_; rcases i with ⟨a, k⟩ | b
  · fin_cases a <;> simp
  · simp
theorem commute_rightMulJ_secondBlockComplexStructure : Commute rightMulJ secondBlockComplexStructure := by
  show rightMulJ * secondBlockComplexStructure = secondBlockComplexStructure * rightMulJ
  refine ContinuousLinearMap.ext fun v => PiLp.ext fun i => ?_; rcases i with ⟨a, k⟩ | b
  · simp
  · fin_cases b <;> simp
theorem commute_tripletHalfRotation_bifundamentalComplexStructure : Commute tripletHalfRotation bifundamentalComplexStructure := by
  show tripletHalfRotation * bifundamentalComplexStructure = bifundamentalComplexStructure * tripletHalfRotation
  refine ContinuousLinearMap.ext fun v => PiLp.ext fun i => ?_; rcases i with ⟨a, k⟩ | b
  · fin_cases a <;> fin_cases k <;> simp
  · simp
theorem commute_tripletHalfRotation_secondBlockComplexStructure : Commute tripletHalfRotation secondBlockComplexStructure := by
  show tripletHalfRotation * secondBlockComplexStructure = secondBlockComplexStructure * tripletHalfRotation
  rw [tripletHalfRotation_mul_secondBlockComplexStructure, secondBlockComplexStructure_mul_tripletHalfRotation]
theorem commute_bifundamentalComplexStructure_secondBlockComplexStructure : Commute bifundamentalComplexStructure secondBlockComplexStructure := by
  show bifundamentalComplexStructure * secondBlockComplexStructure = secondBlockComplexStructure * bifundamentalComplexStructure
  rw [bifundamentalComplexStructure_mul_secondBlockComplexStructure, secondBlockComplexStructure_mul_bifundamentalComplexStructure]
theorem commute_imaginaryUnitAction_one_rightMulJ : Commute (imaginaryUnitAction 1) rightMulJ := by
  show imaginaryUnitAction 1 * rightMulJ = rightMulJ * imaginaryUnitAction 1
  refine ContinuousLinearMap.ext fun v => PiLp.ext fun i => ?_; simp
theorem commute_imaginaryUnitAction_one_tripletHalfRotation : Commute (imaginaryUnitAction 1) tripletHalfRotation := by
  show imaginaryUnitAction 1 * tripletHalfRotation = tripletHalfRotation * imaginaryUnitAction 1
  refine ContinuousLinearMap.ext fun v => PiLp.ext fun i => ?_; rcases i with ⟨a, k⟩ | b
  · fin_cases k <;> simp
  · simp
theorem commute_imaginaryUnitAction_one_bifundamentalComplexStructure : Commute (imaginaryUnitAction 1) bifundamentalComplexStructure := by
  show imaginaryUnitAction 1 * bifundamentalComplexStructure = bifundamentalComplexStructure * imaginaryUnitAction 1
  refine ContinuousLinearMap.ext fun v => PiLp.ext fun i => ?_; rcases i with ⟨a, k⟩ | b
  · fin_cases a <;> simp
  · simp
theorem commute_imaginaryUnitAction_one_secondBlockComplexStructure : Commute (imaginaryUnitAction 1) secondBlockComplexStructure := by
  show imaginaryUnitAction 1 * secondBlockComplexStructure = secondBlockComplexStructure * imaginaryUnitAction 1
  refine ContinuousLinearMap.ext fun v => PiLp.ext fun i => ?_; rcases i with ⟨a, k⟩ | b
  · simp
  · fin_cases b <;> simp

theorem spComponent_torusVector_zero (y : Fin 4 → ℝ) : InfinitesimalGaugeAlgebra.spComponent (torusVector y) 0 = y 0 • imaginaryUnits 1 := by
  ext <;> simp [InfinitesimalGaugeAlgebra.spComponent, torusVector, imaginaryQuaternion, imaginaryUnits, InfinitesimalGaugeAlgebra.basisVector]
theorem spComponent_torusVector_one (y : Fin 4 → ℝ) : InfinitesimalGaugeAlgebra.spComponent (torusVector y) 1 = y 1 • imaginaryUnits 1 := by
  ext <;> simp [InfinitesimalGaugeAlgebra.spComponent, torusVector, imaginaryQuaternion, imaginaryUnits, InfinitesimalGaugeAlgebra.basisVector]
theorem torusVector_inr_zero (y : Fin 4 → ℝ) : torusVector y (.inr 0) = y 2 := by simp [torusVector, InfinitesimalGaugeAlgebra.basisVector]
theorem torusVector_inr_one (y : Fin 4 → ℝ) : torusVector y (.inr 1) = y 3 := by simp [torusVector, InfinitesimalGaugeAlgebra.basisVector]

theorem gaugeAction_torusVector (y : Fin 4 → ℝ) :
    infinitesimalRepresentation (torusVector y) = (-y 0) • rightMulJ + (2 * y 1) • tripletHalfRotation + y 2 • bifundamentalComplexStructure + y 3 • secondBlockComplexStructure := by
  have hR := (Fact.out : BifundamentalDoubletFirstRepInfinitesimalActionEq)
  refine ContinuousLinearMap.ext fun v => PiLp.ext fun i => ?_
  rcases i with ⟨a, k⟩ | b
  · rw [(hR (torusVector y) v).1 (a, k), spComponent_torusVector_zero, spComponent_torusVector_one, torusVector_inr_zero]
    simp only [bifundamentalAction, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, PiLp.add_apply,
      PiLp.smul_apply, rightMulJ_apply, tripletHalfRotation_inl, bifundamentalComplexStructure_inl, secondBlockComplexStructure_inl]
    fin_cases a <;> fin_cases k <;>
      simp [Fin.sum_univ_two, Fin.sum_univ_three, imCoords, imaginaryUnits, complexMulMatrix, mul_smul_comm, smul_mul_assoc] <;> module
  · rw [(hR (torusVector y) v).2 b, spComponent_torusVector_zero, torusVector_inr_one]
    simp only [doubletAction, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, PiLp.add_apply,
      PiLp.smul_apply, rightMulJ_apply, tripletHalfRotation_inr, bifundamentalComplexStructure_inr, secondBlockComplexStructure_inr]
    fin_cases b <;> simp [Fin.sum_univ_two, complexMulMatrix, mul_smul_comm]

theorem star_quaternionMk_zero_zero_one_zero : star (quaternionMk 0 0 1 0) = -quaternionMk 0 0 1 0 := by
  ext <;> simp

theorem groupAction_imaginaryUnitGauge : bifundamentalDoubletFirstRep.groupAction imaginaryUnitGauge = -(rightMulJ * (1 + (2 : ℝ) • (tripletHalfRotation * tripletHalfRotation))) := by
  refine ContinuousLinearMap.ext fun v => PiLp.ext fun i => ?_
  show QuaternionInnerProductSpace.rightMatrixAction _ v i = _
  rcases i with ⟨a, k⟩ | b
  · fin_cases a <;> fin_cases k <;>
      simp [rightMatrixAction_apply, blockDiagonal, bifundamentalMatrix, complexMulMatrix, conjImMatrix, imaginaryUnitGauge, imCoords, imaginaryUnits, Fintype.sum_sum_type, Fintype.sum_prod_type,
        Fin.sum_univ_two, Fin.sum_univ_three, ContinuousLinearMap.mul_apply, rightMulJ_apply, tripletHalfRotation_inl, star_quaternionMk_zero_zero_one_zero] <;> module
  · fin_cases b <;> simp [rightMatrixAction_apply, blockDiagonal, doubletMatrix, complexMulMatrix, imaginaryUnitGauge, imaginaryUnits, Fintype.sum_sum_type, Fin.sum_univ_two,
      ContinuousLinearMap.mul_apply, rightMulJ_apply, tripletHalfRotation_inr, star_quaternionMk_zero_zero_one_zero]

end ExponentialProductFixedVectors
end MonopoleEquations
