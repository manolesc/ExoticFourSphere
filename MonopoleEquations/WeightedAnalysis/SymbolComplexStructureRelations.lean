import MonopoleEquations.WeightedAnalysis.SymbolComplexStructureComponents
open scoped Quaternion RealInnerProductSpace
noncomputable section
namespace MonopoleEquations.SymbolComplexStructure
open PlanarFieldEquations ModelDeformationComplex WeightedPuncturedPlane
variable [hF : Fact FieldComponentProperties] [hA : Fact FrameChangeActionProperties]

attribute [local simp] Fin.sum_univ_four Fin.sum_univ_three inner_neg_left inner_neg_right inner_imaginaryUnitAction_left
  positiveAction_negationLift_gaugeAction gaugeNegationSymmetry_bracket

theorem isAdjointPair_symbol_symbolAdjoint (i : Fin 2) : IsAdjointPair (symbol i) (symbolAdjoint i) := by
  intro v w
  rw [inner_deformationTarget_eq_sum, inner_fieldSpace_eq_sum]
  fin_cases i <;> simp [symbol, symbolAdjoint] <;> ring

theorem symbolAdjoint_zero_comp_symbol_zero : symbolAdjoint 0 ∘L symbol 0 = 1 := by
  ext1 u; apply fieldSpace_ext
  · intro i; fin_cases i <;> simp [symbolAdjoint, symbol]
  · simp [symbolAdjoint, symbol]

theorem symbol_zero_comp_symbolAdjoint_zero : symbol 0 ∘L symbolAdjoint 0 = 1 := by
  ext1 w; apply deformationTarget_ext
  · simp [symbolAdjoint, symbol]
  · intro k; fin_cases k <;> simp [symbolAdjoint, symbol]
  · simp [symbolAdjoint, symbol]

theorem symbol_one_eq : symbol 1 = -symbol 0 ∘L fieldSymbolComplexStructure := by
  ext1 u; apply deformationTarget_ext
  · simp [symbol, fieldSymbolComplexStructure]
  · intro k; fin_cases k <;> simp [symbol, fieldSymbolComplexStructure]
  · simp [symbol, fieldSymbolComplexStructure]

theorem fieldNegationSymmetry_comp_fieldSymbolComplexStructure : fieldNegationSymmetry ∘L fieldSymbolComplexStructure = fieldSymbolComplexStructure ∘L fieldNegationSymmetry := by
  ext1 u; apply fieldSpace_ext
  · intro i; fin_cases i <;> simp [fieldSymbolComplexStructure]
  · simp [fieldSymbolComplexStructure]

theorem symbol_comp_fieldNegationSymmetry (i : Fin 2) : symbol i ∘L fieldNegationSymmetry = -deformationNegationSymmetry ∘L symbol i := by
  ext1 u; apply deformationTarget_ext
  · fin_cases i <;> simp [symbol]
  · intro k; fin_cases i <;> fin_cases k <;> simp [symbol]
  · fin_cases i <;> simp [symbol]

theorem symbolAdjoint_comp_deformationNegationSymmetry (i : Fin 2) : symbolAdjoint i ∘L deformationNegationSymmetry = -fieldNegationSymmetry ∘L symbolAdjoint i := by
  ext1 w; apply fieldSpace_ext
  · intro k; fin_cases i <;> fin_cases k <;> simp [symbolAdjoint]
  · fin_cases i <;> simp [symbolAdjoint]

theorem isAdjointPair_fieldSymbolComplexStructure_neg : IsAdjointPair fieldSymbolComplexStructure (-fieldSymbolComplexStructure) := by
  intro v w
  rw [inner_fieldSpace_eq_sum, inner_fieldSpace_eq_sum]
  simp [fieldSymbolComplexStructure]; ring

theorem fieldSymbolComplexStructure_comp_self : fieldSymbolComplexStructure ∘L fieldSymbolComplexStructure = -1 := by
  ext1 u; apply fieldSpace_ext
  · intro i; fin_cases i <;> simp [fieldSymbolComplexStructure]
  · simp [fieldSymbolComplexStructure]

theorem fieldMassComplexStructure_comp_self : fieldMassComplexStructure ∘L fieldMassComplexStructure = -1 := by
  ext1 u; apply fieldSpace_ext
  · intro i; fin_cases i <;> simp [fieldMassComplexStructure]
  · simp [fieldMassComplexStructure]

theorem deformationMassComplexStructure_sq : deformationMassComplexStructure ∘L deformationMassComplexStructure = -1 := by
  ext1 w; apply deformationTarget_ext
  · simp [deformationMassComplexStructure, fieldMassComplexStructure, symbol, symbolAdjoint]
  · intro k; fin_cases k <;> simp [deformationMassComplexStructure, fieldMassComplexStructure, symbol, symbolAdjoint]
  · simp [deformationMassComplexStructure, fieldMassComplexStructure, symbol, symbolAdjoint]

theorem fieldMassComplexStructure_comm_fieldNegationSymmetry : fieldMassComplexStructure ∘L fieldNegationSymmetry = fieldNegationSymmetry ∘L fieldMassComplexStructure := by
  ext1 u; apply fieldSpace_ext
  · intro i; fin_cases i <;> simp [fieldMassComplexStructure]
  · simp [fieldMassComplexStructure]

theorem deformationMassComplexStructure_comm_deformationNegationSymmetry : deformationMassComplexStructure ∘L deformationNegationSymmetry = deformationNegationSymmetry ∘L deformationMassComplexStructure := by
  ext1 w; apply deformationTarget_ext
  · simp [deformationMassComplexStructure, fieldMassComplexStructure, symbol, symbolAdjoint]
  · intro k; fin_cases k <;> simp [deformationMassComplexStructure, fieldMassComplexStructure, symbol, symbolAdjoint]
  · simp [deformationMassComplexStructure, fieldMassComplexStructure, symbol, symbolAdjoint]

theorem symbol_comp_fieldMassComplexStructure (i : Fin 2) : symbol i ∘L fieldMassComplexStructure = deformationMassComplexStructure ∘L symbol i := by
  ext1 u; apply deformationTarget_ext
  · fin_cases i <;> simp [deformationMassComplexStructure, fieldMassComplexStructure, symbol, symbolAdjoint]
  · intro k; fin_cases i <;> fin_cases k <;> simp [deformationMassComplexStructure, fieldMassComplexStructure, symbol, symbolAdjoint]
  · fin_cases i <;> simp [deformationMassComplexStructure, fieldMassComplexStructure, symbol, symbolAdjoint]

theorem fieldDiagonal_comm (α β γ : ℝ) : fieldDiagonal α β γ ∘L fieldMassComplexStructure = fieldMassComplexStructure ∘L fieldDiagonal α β γ ∧ fieldDiagonal α β γ ∘L fieldSymbolComplexStructure = fieldSymbolComplexStructure ∘L fieldDiagonal α β γ ∧
    fieldQuaternionicUnit ∘L fieldDiagonal α β γ = fieldDiagonal β α γ ∘L fieldQuaternionicUnit := by
  refine ⟨?_, ?_, ?_⟩ <;> ext1 u <;> apply fieldSpace_ext <;>
    first | (intro i; fin_cases i <;> simp [fieldDiagonal, fieldMassComplexStructure, fieldSymbolComplexStructure, fieldQuaternionicUnit]) | simp [fieldDiagonal, fieldMassComplexStructure, fieldSymbolComplexStructure, fieldQuaternionicUnit]

theorem fieldInfinitesimalAction_isAdjointPair_and_comm (ξ : GaugeAlgebra) : IsAdjointPair (fieldInfinitesimalAction ξ) (-fieldInfinitesimalAction ξ) ∧ fieldInfinitesimalAction ξ ∘L fieldMassComplexStructure = fieldMassComplexStructure ∘L fieldInfinitesimalAction ξ ∧
    fieldInfinitesimalAction ξ ∘L fieldSymbolComplexStructure = fieldSymbolComplexStructure ∘L fieldInfinitesimalAction ξ ∧ fieldInfinitesimalAction ξ ∘L fieldQuaternionicUnit = fieldQuaternionicUnit ∘L fieldInfinitesimalAction ξ ∧ fieldInfinitesimalAction (gaugeNegationSymmetry ξ) ∘L fieldNegationSymmetry = fieldNegationSymmetry ∘L fieldInfinitesimalAction ξ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro v w
    rw [inner_fieldSpace_eq_sum, inner_fieldSpace_eq_sum]
    simp [fieldInfinitesimalAction, InfinitesimalGaugeAlgebra.inner_bracket_eq_neg_inner_bracket, inner_gaugeAction_left]
  all_goals ext1 u; apply fieldSpace_ext
  all_goals first | (intro i; fin_cases i <;> simp [fieldInfinitesimalAction, fieldMassComplexStructure, fieldSymbolComplexStructure, fieldQuaternionicUnit]) | simp [fieldInfinitesimalAction, fieldMassComplexStructure, fieldSymbolComplexStructure, fieldQuaternionicUnit]

end MonopoleEquations.SymbolComplexStructure
