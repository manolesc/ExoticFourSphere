import MonopoleEquations.WeightedAnalysis.SymbolAdjointNegationSymmetry
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations.FibreMassTerm
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

variable (D : CouplingPath)

theorem quaternionicOrbitContraction_fieldNegationSymmetry (hF : FieldComponentProperties) (hA : FrameChangeActionProperties) (u : FieldSpace) : quaternionicOrbitContraction D (fieldNegationSymmetry u) = -bifundamentalDoubletFirstRep.positiveAction negationLift (quaternionicOrbitContraction D u) := by
  have hσ := hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u
  have s0 : (fieldNegationSymmetry u).fst 0 = -gaugeNegationSymmetry (u.fst 0) := by rw [hσ]; rfl
  have s1 : (fieldNegationSymmetry u).fst 1 = gaugeNegationSymmetry (u.fst 1) := by rw [hσ]; rfl
  have s2 : (fieldNegationSymmetry u).fst 2 = -gaugeNegationSymmetry (u.fst 2) := by rw [hσ]; rfl
  have s3 : (fieldNegationSymmetry u).fst 3 = gaugeNegationSymmetry (u.fst 3) := by rw [hσ]; rfl
  simp only [quaternionicOrbitContraction, s0, s1, s2, s3, scaledOrbitMap_neg, scaledOrbitMap_gaugeNegationSymmetry hA, map_sub, map_neg, positiveAction_negationLift_imaginaryUnitAction_zero hA, positiveAction_negationLift_imaginaryUnitAction_one hA, positiveAction_negationLift_imaginaryUnitAction_two hA]
  abel

theorem massTerm_comp_fieldNegationSymmetry (hF : FieldComponentProperties) (hS : SymbolComplexStructureProperties) (hA : FrameChangeActionProperties) : D.massTerm ∘L fieldNegationSymmetry = deformationNegationSymmetry ∘L D.massTerm := by
  ext1 u
  show D.massTerm (fieldNegationSymmetry u) = deformationNegationSymmetry (D.massTerm u)
  refine eq_of_forall_inner_symbol_zero_eq hS fun w => ?_
  have e : symbolAdjoint 0 (deformationNegationSymmetry (D.massTerm u)) = -fieldNegationSymmetry (symbolAdjoint 0 (D.massTerm u)) := by
    have := congrArg (fun L => L (D.massTerm u)) ((hS.2.2.2.2.2.1 0).2); simpa using this
  rw [inner_symbol_zero_massTerm, inner_symbol_zero_eq_inner_symbolAdjoint_zero hS w (deformationNegationSymmetry _), e, inner_neg_right, ← inner_fieldNegationSymmetry_left hA, ← inner_symbol_zero_eq_inner_symbolAdjoint_zero hS, inner_symbol_zero_massTerm, quaternionicOrbitContraction_fieldNegationSymmetry D hF hA,
    quaternionicOrbitContraction_fieldNegationSymmetry D hF hA, fieldNegationSymmetry_snd, fieldNegationSymmetry_snd, ← inner_positiveAction_negationLift_left hA (quaternionicOrbitContraction D w), ← inner_positiveAction_negationLift_left hA (quaternionicOrbitContraction D u)]
  simp only [inner_neg_left]
  ring

theorem inner_symbol_massTerm_symm (hS : SymbolComplexStructureProperties) : ∀ i v w, ⟪symbol i v, D.massTerm w⟫ = ⟪symbol i w, D.massTerm v⟫ := by
  have k1 : ∀ v w, ⟪symbol 1 v, D.massTerm w⟫ = ⟪symbol 1 w, D.massTerm v⟫ := fun v w => by
    rw [symbol_one_eq_neg_symbol_zero_fieldSymbolComplexStructure hS, symbol_one_eq_neg_symbol_zero_fieldSymbolComplexStructure hS, inner_neg_left, inner_neg_left, inner_symbol_zero_massTerm, inner_symbol_zero_massTerm, quaternionicOrbitContraction_fieldSymbolComplexStructure, quaternionicOrbitContraction_fieldSymbolComplexStructure, fieldSymbolComplexStructure_snd, fieldSymbolComplexStructure_snd]
    simp only [inner_neg_left, inner_imaginaryUnitAction_left]
    ring
  intro i; fin_cases i
  · exact inner_symbol_zero_massTerm_comm D
  · exact k1

theorem inner_massTerm_eq_inner_symbol_symbolAdjoint (hS : SymbolComplexStructureProperties) (a : FieldSpace) (y : DeformationTarget) : ⟪D.massTerm a, y⟫ = ⟪symbol 0 (symbolAdjoint 0 y), D.massTerm a⟫ := by
  rw [symbol_zero_symbolAdjoint_zero hS, real_inner_comm]

theorem inner_symbolAdjoint_adjoint_massTerm_symm (hS : SymbolComplexStructureProperties) : ∀ i v w,
    ⟪symbolAdjoint i v, ContinuousLinearMap.adjoint (𝕜 := ℝ) D.massTerm w⟫ =
      ⟪symbolAdjoint i w, ContinuousLinearMap.adjoint (𝕜 := ℝ) D.massTerm v⟫ := by
  have k0 : ∀ v w, ⟪symbolAdjoint 0 v, ContinuousLinearMap.adjoint (𝕜 := ℝ) D.massTerm w⟫ =
      ⟪symbolAdjoint 0 w, ContinuousLinearMap.adjoint (𝕜 := ℝ) D.massTerm v⟫ := fun v w => by
    rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right, inner_massTerm_eq_inner_symbol_symbolAdjoint D hS,
      inner_massTerm_eq_inner_symbol_symbolAdjoint D hS, inner_symbol_zero_massTerm_comm]
  have k1 : ∀ v w, ⟪symbolAdjoint 1 v, ContinuousLinearMap.adjoint (𝕜 := ℝ) D.massTerm w⟫ =
      ⟪symbolAdjoint 1 w, ContinuousLinearMap.adjoint (𝕜 := ℝ) D.massTerm v⟫ := fun v w => by
    rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right, symbolAdjoint_one_eq_fieldSymbolComplexStructure hS,
      symbolAdjoint_one_eq_fieldSymbolComplexStructure hS, inner_massTerm_eq_inner_symbol_symbolAdjoint D hS, inner_massTerm_eq_inner_symbol_symbolAdjoint D hS, inner_symbol_zero_massTerm, inner_symbol_zero_massTerm, quaternionicOrbitContraction_fieldSymbolComplexStructure, quaternionicOrbitContraction_fieldSymbolComplexStructure, fieldSymbolComplexStructure_snd, fieldSymbolComplexStructure_snd]
    simp only [inner_neg_left, inner_imaginaryUnitAction_left]
    ring
  intro i; fin_cases i
  · exact k0
  · exact k1

theorem massTerm_comp_fieldMassComplexStructure (hS : SymbolComplexStructureProperties) : D.massTerm ∘L fieldMassComplexStructure = deformationMassComplexStructure ∘L D.massTerm := by
  ext1 v
  show D.massTerm (fieldMassComplexStructure v) = symbol 0 (fieldMassComplexStructure (symbolAdjoint 0 (D.massTerm v)))
  refine eq_of_forall_inner_symbol_zero_eq hS fun w => ?_
  have e : ∀ a b : FieldSpace, ⟪a, fieldMassComplexStructure b⟫ = -⟪fieldMassComplexStructure a, b⟫ := fun a b => by rw [inner_fieldMassComplexStructure_left, neg_neg]
  rw [inner_symbol_zero_eq_inner_symbolAdjoint_zero hS w (symbol 0 _), symbolAdjoint_zero_symbol_zero hS, e, ← inner_symbol_zero_eq_inner_symbolAdjoint_zero hS, inner_symbol_zero_massTerm, inner_symbol_zero_massTerm, quaternionicOrbitContraction_fieldMassComplexStructure, quaternionicOrbitContraction_fieldMassComplexStructure, fieldMassComplexStructure_snd, fieldMassComplexStructure_snd]
  simp only [inner_neg_left, inner_imaginaryUnitAction_left]
  ring

theorem isAdjointPair_quaternionicSymbolAdjoint_comp_massTerm (hS : SymbolComplexStructureProperties) : IsAdjointPair (quaternionicSymbolAdjoint ∘L D.massTerm) (quaternionicSymbolAdjoint ∘L D.massTerm) := by
  intro v w
  show ⟪fieldQuaternionicUnit (symbolAdjoint 0 (D.massTerm v)), w⟫ = ⟪v, fieldQuaternionicUnit (symbolAdjoint 0 (D.massTerm w))⟫
  have e2 : ⟪v, fieldQuaternionicUnit (symbolAdjoint 0 (D.massTerm w))⟫ = -⟪fieldQuaternionicUnit v, symbolAdjoint 0 (D.massTerm w)⟫ := by rw [inner_fieldQuaternionicUnit_left, neg_neg]
  rw [e2, inner_fieldQuaternionicUnit_left, real_inner_comm (fieldQuaternionicUnit w), ← inner_symbol_zero_eq_inner_symbolAdjoint_zero hS, ← inner_symbol_zero_eq_inner_symbolAdjoint_zero hS, inner_symbol_zero_massTerm, inner_symbol_zero_massTerm, quaternionicOrbitContraction_fieldQuaternionicUnit, quaternionicOrbitContraction_fieldQuaternionicUnit,
    fieldQuaternionicUnit_snd, fieldQuaternionicUnit_snd]
  simp only [inner_neg_left, inner_imaginaryUnitAction_left]
  ring

end MonopoleEquations.FibreMassTerm
