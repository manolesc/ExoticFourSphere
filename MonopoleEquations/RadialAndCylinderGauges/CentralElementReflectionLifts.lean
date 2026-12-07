import MonopoleEquations.RadialAndCylinderGauges.SymmetryGroupActionBasic
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace SymmetryGroupAction
open PlanarFieldEquations

open QuaternionStarNorm

theorem groupAction_inl (g : GaugeAmbientAlgebra 2 2) (v : MatterSpace) (i : BifundamentalIndex) : bifundamentalDoubletFirstRep.groupAction g v (.inl i) =
    ∑ j : BifundamentalIndex, v (.inl j) * ((complexMulMatrix (g.2 0) i.1 j.1 * conjImMatrix (g.1 1) i.2 j.2) • star (g.1 0)) := by
  show QuaternionInnerProductSpace.rightMatrixAction _ v (.inl i) = _
  rw [QuaternionInnerProductSpace.rightMatrixAction_apply, Fintype.sum_sum_type]
  simp [blockDiagonal, bifundamentalMatrix]

theorem groupAction_inr (g : GaugeAmbientAlgebra 2 2) (v : MatterSpace) (a : Fin 2) : bifundamentalDoubletFirstRep.groupAction g v (.inr a) =
    ∑ b, v (.inr b) * (complexMulMatrix (g.2 1) a b • star (g.1 0)) := by
  show QuaternionInnerProductSpace.rightMatrixAction _ v (.inr a) = _
  rw [QuaternionInnerProductSpace.rightMatrixAction_apply, Fintype.sum_sum_type]
  simp [blockDiagonal, doubletMatrix]

theorem groupAction_pair_one_inl (p p' : ℍ) (v : MatterSpace) (i : BifundamentalIndex) : bifundamentalDoubletFirstRep.groupAction (![p, p'], 1) v (.inl i) =
    ∑ l, conjImMatrix p' i.2 l • (v (.inl (i.1, l)) * star p) := by
  rw [groupAction_inl, Fintype.sum_prod_type]
  obtain ⟨a, k⟩ := i
  fin_cases a <;> simp [complexMulMatrix_one]

theorem groupAction_pair_one_inr (p p' : ℍ) (v : MatterSpace) (a : Fin 2) : bifundamentalDoubletFirstRep.groupAction (![p, p'], 1) v (.inr a) =
    v (.inr a) * star p := by
  rw [groupAction_inr]
  fin_cases a <;> simp [complexMulMatrix_one]

theorem quaternionMul_apply (a : ℍ) (v : MatterSpace) (i : BifundamentalIndex ⊕ Fin 2) : bifundamentalDoubletFirstRep.quaternionMul a v i = a * v i := rfl

theorem norm_quaternionExpJ (α : ℝ) : ‖quaternionExpJ α‖ = 1 := by
  apply norm_eq_one_of_sum_sq_eq_one
  simp [quaternionExpJ, Real.cos_sq_add_sin_sq]

theorem quaternionExpJ_mul (a b : ℝ) : quaternionExpJ a * quaternionExpJ b = quaternionExpJ (a + b) := by
  ext <;> simp [quaternionExpJ, Real.cos_add, Real.sin_add] <;> ring

def centralNegOne : SpinGaugeMonoid 2 2 := (-1, -1, (![-1, -1], 1))

theorem imaginaryUnitGauge_mem_unitary : imaginaryUnitGauge ∈ unitary (GaugeAmbientAlgebra 2 2) := by
  rw [mem_unitary_iff]
  refine ⟨fun a => ?_, fun b => ?_⟩
  · fin_cases a <;> simp [imaginaryUnitGauge, norm_imaginaryUnits]
  · simp [imaginaryUnitGauge]

theorem reflectionLift_mem_unitary : reflectionLift ∈ unitary (SpinGaugeMonoid 2 2) := by
  refine mem_unitary_spinGaugeMonoid_iff.2 ⟨mem_unitary_of_norm_eq_one (by simp [reflectionLift, norm_imaginaryUnits]), mem_unitary_of_norm_eq_one (norm_imaginaryUnits 0), ?_⟩
  rw [mem_unitary_iff]
  refine ⟨fun a => ?_, fun b => ?_⟩
  · fin_cases a <;> simp [reflectionLift, norm_imaginaryUnits]
  · simp [reflectionLift]

theorem conjImMatrix_neg_one (k l : Fin 3) : conjImMatrix (-1) k l = if k = l then 1 else 0 := by
  rw [← conjImMatrix_one]; simp [conjImMatrix]

theorem leftRightMulMatrix_neg_one_neg_one (m n : Fin 4) : leftRightMulMatrix (-1) (-1) m n = if m = n then 1 else 0 := by
  rw [← leftRightMulMatrix_one]; simp [leftRightMulMatrix]

theorem adjointAction_centralNegOne : InfinitesimalGaugeAlgebra.adjointAction centralNegOne.2.2 = 1 := by
  ext1 ξ
  ext α
  rcases α with ⟨a, k⟩ | b
  · rw [InfinitesimalGaugeAlgebra.adjointAction_inl]
    fin_cases a <;> simp [centralNegOne, conjImMatrix_neg_one]
  · rw [InfinitesimalGaugeAlgebra.adjointAction_inr]; simp [centralNegOne]

theorem quaternionMul_neg_one_groupAction_centralNegOne (v : MatterSpace) : bifundamentalDoubletFirstRep.quaternionMul (-1) (bifundamentalDoubletFirstRep.groupAction centralNegOne.2.2 v) = v := by
  ext1 i
  rcases i with ⟨a, k⟩ | b
  · rw [quaternionMul_apply]
    show (-1) * bifundamentalDoubletFirstRep.groupAction (![-1, -1], 1) v (.inl (a, k)) = _
    rw [groupAction_pair_one_inl]; simp [conjImMatrix_neg_one]
  · rw [quaternionMul_apply]
    show (-1) * bifundamentalDoubletFirstRep.groupAction (![-1, -1], 1) v (.inr b) = _
    rw [groupAction_pair_one_inr]; simp

theorem fieldSymmetryAction_centralNegOne (v : FieldSpace) : fieldSymmetryAction centralNegOne v = v := by
  refine fieldSpace_ext ?_ ?_
  · rw [fieldSymmetryAction_fst, adjointAction_centralNegOne]
    ext1 i
    rw [cotangentTensorMap_leftRightMulCLM_apply]
    simp [centralNegOne, leftRightMulMatrix_neg_one_neg_one]
  · rw [fieldSymmetryAction_snd, positiveAction_apply]; exact quaternionMul_neg_one_groupAction_centralNegOne _

theorem equationSymmetryAction_centralNegOne (y : EquationSpace) : equationSymmetryAction centralNegOne y = y := by
  refine equationSpace_ext ?_ ?_
  · rw [equationSymmetryAction_fst, adjointAction_centralNegOne]
    ext1 a
    rw [selfDualTensorMap_apply]
    simp [centralNegOne, conjImMatrix_neg_one]
  · rw [equationSymmetryAction_snd, negativeAction_apply]; exact quaternionMul_neg_one_groupAction_centralNegOne _

theorem negationLift_mul_self : negationLift * negationLift = centralNegOne := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext (funext fun a => ?_) (funext fun b => ?_)))
  · ext <;> simp [negationLift, centralNegOne, imaginaryUnitGauge, imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
  · ext <;> simp [negationLift, centralNegOne, imaginaryUnitGauge, imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
  · fin_cases a <;> ext <;> simp [negationLift, centralNegOne, imaginaryUnitGauge, imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
  · fin_cases b <;> simp [negationLift, centralNegOne, imaginaryUnitGauge]

theorem reflectionLift_mul_self : reflectionLift * reflectionLift = centralNegOne := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext (funext fun a => ?_) (funext fun b => ?_)))
  · ext <;> simp [reflectionLift, centralNegOne, imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
  · ext <;> simp [reflectionLift, centralNegOne, imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
  · fin_cases a <;> ext <;> simp [reflectionLift, centralNegOne, imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
  · fin_cases b <;> simp [reflectionLift, centralNegOne]

theorem reflectionLift_mul_negationLift : reflectionLift * negationLift = centralNegOne * (negationLift * reflectionLift) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext (funext fun a => ?_) (funext fun b => ?_)))
  · ext <;> simp [reflectionLift, negationLift, imaginaryUnitGauge, centralNegOne, imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
  · ext <;> simp [reflectionLift, negationLift, imaginaryUnitGauge, centralNegOne, imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
  · fin_cases a <;> ext <;> simp [reflectionLift, negationLift, imaginaryUnitGauge, centralNegOne, imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
  · fin_cases b <;> simp [reflectionLift, negationLift, imaginaryUnitGauge, centralNegOne]

theorem fieldSymmetryAction_negationLift_negationLift (v : FieldSpace) : fieldSymmetryAction negationLift (fieldSymmetryAction negationLift v) = v := by
  rw [← fieldSymmetryAction_mul, negationLift_mul_self, fieldSymmetryAction_centralNegOne]

theorem equationSymmetryAction_negationLift_negationLift (y : EquationSpace) : equationSymmetryAction negationLift (equationSymmetryAction negationLift y) = y := by
  rw [← equationSymmetryAction_mul, negationLift_mul_self, equationSymmetryAction_centralNegOne]

theorem fieldSymmetryAction_reflectionLift_reflectionLift (v : FieldSpace) : fieldSymmetryAction reflectionLift (fieldSymmetryAction reflectionLift v) = v := by
  rw [← fieldSymmetryAction_mul, reflectionLift_mul_self, fieldSymmetryAction_centralNegOne]

theorem fieldSymmetryAction_reflectionLift_negationLift_comm (v : FieldSpace) : fieldSymmetryAction reflectionLift (fieldSymmetryAction negationLift v) = fieldSymmetryAction negationLift (fieldSymmetryAction reflectionLift v) := by
  rw [← fieldSymmetryAction_mul, reflectionLift_mul_negationLift, fieldSymmetryAction_mul, fieldSymmetryAction_centralNegOne, fieldSymmetryAction_mul]

theorem positiveAction_negationLift_basePointSpinor : bifundamentalDoubletFirstRep.positiveAction negationLift basePointSpinor = basePointSpinor := by
  ext1 i
  rcases i with ⟨a, l⟩ | b
  · rw [positiveAction_apply, quaternionMul_apply]
    show imaginaryUnits 1 * bifundamentalDoubletFirstRep.groupAction (![imaginaryUnits 1, imaginaryUnits 1], 1) basePointSpinor (.inl (a, l)) = _
    rw [groupAction_pair_one_inl]
    fin_cases a <;> fin_cases l <;> ext <;>
      simp [basePointSpinor, firstRepBasePoint, Fin.sum_univ_three, conjImMatrix, imCoords, imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
  · rw [positiveAction_apply, quaternionMul_apply]
    show imaginaryUnits 1 * bifundamentalDoubletFirstRep.groupAction (![imaginaryUnits 1, imaginaryUnits 1], 1) basePointSpinor (.inr b) = _
    rw [groupAction_pair_one_inr]
    fin_cases b <;> ext <;> simp [basePointSpinor, firstRepBasePoint, imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]

theorem positiveAction_reflectionLift_basePointSpinor : bifundamentalDoubletFirstRep.positiveAction reflectionLift basePointSpinor = basePointSpinor := by
  ext1 i
  rcases i with ⟨a, l⟩ | b
  · rw [positiveAction_apply, quaternionMul_apply]
    show -imaginaryUnits 0 * bifundamentalDoubletFirstRep.groupAction (![-imaginaryUnits 0, -imaginaryUnits 0], 1) basePointSpinor (.inl (a, l)) = _
    rw [groupAction_pair_one_inl]
    fin_cases a <;> fin_cases l <;> ext <;>
      simp [basePointSpinor, firstRepBasePoint, Fin.sum_univ_three, conjImMatrix, imCoords, imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
  · rw [positiveAction_apply, quaternionMul_apply]
    show -imaginaryUnits 0 * bifundamentalDoubletFirstRep.groupAction (![-imaginaryUnits 0, -imaginaryUnits 0], 1) basePointSpinor (.inr b) = _
    rw [groupAction_pair_one_inr]
    fin_cases b <;> ext <;> simp [basePointSpinor, firstRepBasePoint, imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]

end SymmetryGroupAction
end MonopoleEquations
