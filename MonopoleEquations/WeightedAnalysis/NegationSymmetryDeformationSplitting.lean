import MonopoleEquations.WeightedAnalysis.NegationSymmetryFieldComponents
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations.FibreNegationSymmetry
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex

theorem cotangentTensorMap_apply {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] (O : RealFourSpace →L[ℝ] RealFourSpace) (κ : W →L[ℝ] W') (w : CotangentTensor W) (i : Fin 4) :
    pullbackTensorMap O κ w i = ∑ j, O (EuclideanSpace.single i 1) j • κ (w j) := by
  simp [pullbackTensorMap]

theorem selfDualTensorMap_apply {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] (q : ℍ) (κ : W →L[ℝ] W') (w : SelfDualTensor W) (a : Fin 3) :
    selfDualTensorMap q κ w a = ∑ b, conjImMatrix q a b • κ (w b) := by
  simp [selfDualTensorMap]

theorem leftRightMulCLM_negationLift_single (i j : Fin 4) : leftRightMulCLM (star negationLift.1) (star negationLift.2.1) (EuclideanSpace.single i 1) j =
    if j = i then (![-1, 1, -1, 1] i : ℝ) else 0 := by
  fin_cases i <;> fin_cases j <;> simp [leftRightMulCLM, leftRightMulMatrix, quaternionCoords, quaternionBasis, imaginaryUnits, negationLift, Fin.sum_univ_four]

theorem conjImMatrix_negationLift (a b : Fin 3) : conjImMatrix negationLift.1 a b = if b = a then (![-1, 1, -1] a : ℝ) else 0 := by
  fin_cases a <;> fin_cases b <;> simp [conjImMatrix, imCoords, imaginaryUnits, negationLift]

theorem negationLift_snd_snd : negationLift.2.2 = imaginaryUnitGauge := rfl

theorem fieldNegationSymmetry_eq (u : FieldSpace) :
    fieldNegationSymmetry u = mkField ![-gaugeNegationSymmetry (u.fst 0), gaugeNegationSymmetry (u.fst 1), -gaugeNegationSymmetry (u.fst 2), gaugeNegationSymmetry (u.fst 3)] (bifundamentalDoubletFirstRep.positiveAction negationLift u.snd) := by
  refine fieldSpace_ext (fun i => ?_) rfl
  rw [mkField_fst]
  show pullbackTensorMap _ _ u.fst i = _
  rw [cotangentTensorMap_apply]
  fin_cases i <;> simp [leftRightMulCLM_negationLift_single, gaugeNegationSymmetry, negationLift_snd_snd]

theorem fieldNegationSymmetry_fst (u : FieldSpace) (i : Fin 4) : (fieldNegationSymmetry u).fst i = (![-1, 1, -1, 1] i : ℝ) • gaugeNegationSymmetry (u.fst i) := by
  rw [fieldNegationSymmetry_eq]; fin_cases i <;> simp

theorem fieldNegationSymmetry_snd (u : FieldSpace) : (fieldNegationSymmetry u).snd = bifundamentalDoubletFirstRep.positiveAction negationLift u.snd := rfl

theorem negativeAction_negationLift : bifundamentalDoubletFirstRep.negativeAction negationLift = -bifundamentalDoubletFirstRep.positiveAction negationLift := by
  ext1 v
  show bifundamentalDoubletFirstRep.quaternionMul (-imaginaryUnits 1) (bifundamentalDoubletFirstRep.groupAction imaginaryUnitGauge v) = -(bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 1) (bifundamentalDoubletFirstRep.groupAction imaginaryUnitGauge v))
  rw [map_neg]; rfl

theorem equationNegationSymmetry_fst (y : EquationSpace) (k : Fin 3) : (equationNegationSymmetry y).fst k = (![-1, 1, -1] k : ℝ) • gaugeNegationSymmetry (y.fst k) := by
  show selfDualTensorMap _ _ y.fst k = _
  rw [selfDualTensorMap_apply]
  fin_cases k <;> simp [conjImMatrix_negationLift, gaugeNegationSymmetry, negationLift_snd_snd]

theorem equationNegationSymmetry_snd (y : EquationSpace) : (equationNegationSymmetry y).snd = bifundamentalDoubletFirstRep.negativeAction negationLift y.snd := rfl

theorem equationNegationSymmetry_components (y : EquationSpace) : (equationNegationSymmetry y).fst 0 = -gaugeNegationSymmetry (y.fst 0) ∧ (equationNegationSymmetry y).fst 1 = gaugeNegationSymmetry (y.fst 1) ∧
    (equationNegationSymmetry y).fst 2 = -gaugeNegationSymmetry (y.fst 2) ∧ (equationNegationSymmetry y).snd = -bifundamentalDoubletFirstRep.positiveAction negationLift y.snd := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [equationNegationSymmetry_fst]; simp
  · rw [equationNegationSymmetry_fst]; simp
  · rw [equationNegationSymmetry_fst]; simp
  · rw [equationNegationSymmetry_snd, negativeAction_negationLift]; rfl

theorem positiveAction_negationLift : bifundamentalDoubletFirstRep.positiveAction negationLift = imaginaryUnitAction 1 ∘L bifundamentalDoubletFirstRep.groupAction imaginaryUnitGauge := rfl

theorem fibreTensorNegationSymmetry_snd (τ : FibreTensorSpace) : (fibreTensorNegationSymmetry τ).snd = bifundamentalDoubletFirstRep.positiveAction negationLift τ.snd := rfl

theorem fibreTensorNegationSymmetry_fst (τ : FibreTensorSpace) (i : Fin 4) : (fibreTensorNegationSymmetry τ).fst i = (![-1, 1, -1, 1] i : ℝ) • fibreNegationSymmetry (τ.fst i) := by
  show pullbackTensorMap _ _ τ.fst i = _
  rw [cotangentTensorMap_apply]
  fin_cases i <;> simp [leftRightMulCLM_negationLift_single, negationLift_snd_snd]

@[simp] theorem deformationGaugeIncl_fst_fst (v : GaugeAlgebra) : (deformationGaugeIncl v).fst.fst = v := rfl
@[simp] theorem deformationGaugeIncl_fst_snd (v : GaugeAlgebra) (k : Fin 3) : (deformationGaugeIncl v).fst.snd k = 0 := rfl
@[simp] theorem deformationGaugeIncl_snd (v : GaugeAlgebra) : (deformationGaugeIncl v).snd = 0 := rfl
@[simp] theorem deformationEquationIncl_fst_fst (y : EquationSpace) : (deformationEquationIncl y).fst.fst = 0 := rfl
@[simp] theorem deformationEquationIncl_fst_snd (y : EquationSpace) (k : Fin 3) : (deformationEquationIncl y).fst.snd k = y.fst k := rfl
@[simp] theorem deformationEquationIncl_snd (y : EquationSpace) : (deformationEquationIncl y).snd = y.snd := rfl
theorem deformationEquationProj_deformationGaugeIncl (v : GaugeAlgebra) : deformationEquationProj (deformationGaugeIncl v) = 0 := equationSpace_ext (fun _ => rfl) rfl
theorem deformationEquationProj_deformationEquationIncl (y : EquationSpace) : deformationEquationProj (deformationEquationIncl y) = y := equationSpace_ext (fun _ => rfl) rfl
theorem deformationGaugeProj_deformationGaugeIncl (v : GaugeAlgebra) : deformationGaugeProj (deformationGaugeIncl v) = v := rfl
theorem deformationGaugeProj_deformationEquationIncl (y : EquationSpace) : deformationGaugeProj (deformationEquationIncl y) = 0 := rfl

theorem deformationEquationIncl_add_deformationGaugeIncl (w : DeformationTarget) : deformationEquationIncl (deformationEquationProj w) + deformationGaugeIncl (deformationGaugeProj w) = w := by
  refine deformationTarget_ext ?_ (fun k => ?_) ?_ <;> simp [WithLp.add_fst, WithLp.add_snd]

theorem deformationTarget_inner_eq_add_and_incl_proj_relations : (∀ w w' : DeformationTarget, ⟪w, w'⟫ = ⟪deformationGaugeProj w, deformationGaugeProj w'⟫ + ⟪deformationEquationProj w, deformationEquationProj w'⟫) ∧
    IsAdjointPair deformationGaugeIncl deformationGaugeProj ∧ IsAdjointPair deformationEquationIncl deformationEquationProj ∧ deformationEquationIncl ∘L deformationEquationProj + deformationGaugeIncl ∘L deformationGaugeProj = 1 ∧ deformationEquationProj ∘L deformationEquationIncl = 1 ∧ deformationGaugeProj ∘L deformationGaugeIncl = 1 ∧ deformationEquationProj ∘L deformationGaugeIncl = 0 ∧
    deformationGaugeProj ∘L deformationEquationIncl = 0 := by
  refine ⟨deformationTarget_inner, fun v w => ?_, fun v w => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [deformationTarget_inner, deformationGaugeProj_deformationGaugeIncl, deformationEquationProj_deformationGaugeIncl, inner_zero_left, add_zero]
  · rw [deformationTarget_inner, deformationGaugeProj_deformationEquationIncl, deformationEquationProj_deformationEquationIncl, inner_zero_left, zero_add]
  · ext1 w; exact deformationEquationIncl_add_deformationGaugeIncl w
  · ext1 y; exact deformationEquationProj_deformationEquationIncl y
  · ext1 v; rfl
  · ext1 v; exact deformationEquationProj_deformationGaugeIncl v
  · ext1 v; rfl

theorem deformationNegationSymmetry_comm_proj_incl : deformationGaugeProj ∘L deformationNegationSymmetry = gaugeNegationSymmetry ∘L deformationGaugeProj ∧ deformationEquationProj ∘L deformationNegationSymmetry = equationNegationSymmetry ∘L deformationEquationProj ∧ deformationNegationSymmetry ∘L deformationGaugeIncl = deformationGaugeIncl ∘L gaugeNegationSymmetry ∧ deformationNegationSymmetry ∘L deformationEquationIncl = deformationEquationIncl ∘L equationNegationSymmetry := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext1 x
  · simp [deformationNegationSymmetry, deformationGaugeProj_deformationGaugeIncl, deformationGaugeProj_deformationEquationIncl]
  · simp [deformationNegationSymmetry, deformationEquationProj_deformationGaugeIncl, deformationEquationProj_deformationEquationIncl]
  · simp [deformationNegationSymmetry, deformationGaugeProj_deformationGaugeIncl, deformationEquationProj_deformationGaugeIncl]
  · simp [deformationNegationSymmetry, deformationGaugeProj_deformationEquationIncl, deformationEquationProj_deformationEquationIncl]

end MonopoleEquations.FibreNegationSymmetry
