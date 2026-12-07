import MonopoleEquations.WeightedAnalysis.SymbolComplexStructureRelations
open scoped Quaternion RealInnerProductSpace
noncomputable section
namespace MonopoleEquations.SymbolComplexStructure
open PlanarFieldEquations ModelDeformationComplex WeightedPuncturedPlane
variable [hF : Fact FieldComponentProperties] [hA : Fact FrameChangeActionProperties]

attribute [local simp] Fin.sum_univ_four Fin.sum_univ_three inner_neg_left inner_neg_right inner_imaginaryUnitAction_left
  positiveAction_negationLift_gaugeAction gaugeNegationSymmetry_bracket

theorem quaternionicSymbolAdjoint_comp_deformationNegationSymmetry : quaternionicSymbolAdjoint ∘L deformationNegationSymmetry = fieldNegationSymmetry ∘L quaternionicSymbolAdjoint := by
  ext1 w; apply fieldSpace_ext
  · intro i; fin_cases i <;> simp [quaternionicSymbolAdjoint, fieldQuaternionicUnit, symbolAdjoint]
  · simp [quaternionicSymbolAdjoint, fieldQuaternionicUnit, symbolAdjoint]

theorem isAdjointPair_fieldQuaternionicUnit_neg : IsAdjointPair fieldQuaternionicUnit (-fieldQuaternionicUnit) := by
  intro v w
  rw [inner_fieldSpace_eq_sum, inner_fieldSpace_eq_sum]
  simp [fieldQuaternionicUnit]; ring

theorem adjoint_quaternionicSymbolAdjoint : ContinuousLinearMap.adjoint (𝕜 := ℝ) quaternionicSymbolAdjoint = -(symbol 0 ∘L fieldQuaternionicUnit) := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.comp_apply, inner_neg_left, quaternionicSymbolAdjoint]
  rw [isAdjointPair_symbol_symbolAdjoint 0, isAdjointPair_fieldQuaternionicUnit_neg]
  simp

theorem quaternionicSymbolAdjoint_comp_adjoint : quaternionicSymbolAdjoint ∘L ContinuousLinearMap.adjoint (𝕜 := ℝ) quaternionicSymbolAdjoint = 1 := by
  rw [adjoint_quaternionicSymbolAdjoint]
  ext1 u; apply fieldSpace_ext
  · intro i; fin_cases i <;> simp [quaternionicSymbolAdjoint, fieldQuaternionicUnit, symbolAdjoint, symbol]
  · simp [quaternionicSymbolAdjoint, fieldQuaternionicUnit, symbolAdjoint, symbol]

theorem adjoint_comp_quaternionicSymbolAdjoint : ContinuousLinearMap.adjoint (𝕜 := ℝ) quaternionicSymbolAdjoint ∘L quaternionicSymbolAdjoint = 1 := by
  rw [adjoint_quaternionicSymbolAdjoint]
  ext1 w; apply deformationTarget_ext
  · simp [quaternionicSymbolAdjoint, fieldQuaternionicUnit, symbolAdjoint, symbol]
  · intro k; fin_cases k <;> simp [quaternionicSymbolAdjoint, fieldQuaternionicUnit, symbolAdjoint, symbol]
  · simp [quaternionicSymbolAdjoint, fieldQuaternionicUnit, symbolAdjoint, symbol]

theorem isAdjointPair_quaternionicSymbolAdjoint_comp_symbol (i : Fin 2) : IsAdjointPair (quaternionicSymbolAdjoint ∘L symbol i) (-(quaternionicSymbolAdjoint ∘L symbol i)) := by
  intro v w
  rw [inner_fieldSpace_eq_sum, inner_fieldSpace_eq_sum]
  fin_cases i <;> simp [quaternionicSymbolAdjoint, fieldQuaternionicUnit, symbolAdjoint, symbol, imaginaryUnitAction_zero_one_anticomm] <;> ring

theorem quaternionicSymbolAdjoint_comp_symbol_zero : quaternionicSymbolAdjoint ∘L symbol 0 = fieldQuaternionicUnit := by
  ext1 u; apply fieldSpace_ext
  · intro i; fin_cases i <;> simp [quaternionicSymbolAdjoint, fieldQuaternionicUnit, symbolAdjoint, symbol]
  · simp [quaternionicSymbolAdjoint, fieldQuaternionicUnit, symbolAdjoint, symbol]

theorem quaternionicSymbolAdjoint_comp_symbol_one : quaternionicSymbolAdjoint ∘L symbol 1 = -fieldQuaternionicUnit ∘L fieldSymbolComplexStructure := by
  ext1 u; apply fieldSpace_ext
  · intro i; fin_cases i <;> simp [quaternionicSymbolAdjoint, fieldQuaternionicUnit, symbolAdjoint, symbol, fieldSymbolComplexStructure]
  · simp [quaternionicSymbolAdjoint, fieldQuaternionicUnit, symbolAdjoint, symbol, fieldSymbolComplexStructure, imaginaryUnitAction_zero_one_anticomm]

theorem gaugeToFibreAlgebra_adjointPart_positivePart_negativePart (g : GaugeAmbientAlgebra 2 2) : (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g).adjointPart = InfinitesimalGaugeAlgebra.adjointAction g ∧ (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g).positivePart = bifundamentalDoubletFirstRep.groupAction g ∧
    (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g).negativePart = bifundamentalDoubletFirstRep.groupAction g := by
  have := (fibreAlgebraOperationsContinuousLinear_holds 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_isQuaternionicUnitary).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g (InfinitesimalGaugeAlgebra.adjointAction g) (bifundamentalDoubletFirstRep.groupAction g) (bifundamentalDoubletFirstRep.groupAction g)
  exact ⟨this.2.1, this.2.2.1, this.2.2.2⟩

theorem actOnConfig_gaugeToFibreAlgebra_fst (g : GaugeAmbientAlgebra 2 2) (u : FieldSpace) (i : Fin 4) : ((bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g).actOnConfig u).fst i = InfinitesimalGaugeAlgebra.adjointAction g (u.fst i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, h, -⟩ := hF.out
  rw [h, (gaugeToFibreAlgebra_adjointPart_positivePart_negativePart g).1]; rfl

theorem actOnConfig_gaugeToFibreAlgebra_snd (g : GaugeAmbientAlgebra 2 2) (u : FieldSpace) : ((bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g).actOnConfig u).snd = bifundamentalDoubletFirstRep.groupAction g u.snd := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, h, -⟩ := hF.out
  rw [h, (gaugeToFibreAlgebra_adjointPart_positivePart_negativePart g).2.1]; rfl

theorem actOnEquation_gaugeToFibreAlgebra (g : GaugeAmbientAlgebra 2 2) (y : EquationSpace) : (∀ k, ((bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g).actOnEquation y).fst k = InfinitesimalGaugeAlgebra.adjointAction g (y.fst k)) ∧
    ((bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g).actOnEquation y).snd = bifundamentalDoubletFirstRep.groupAction g y.snd := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, h, -⟩ := hF.out
  refine ⟨fun k => ?_, ?_⟩
  · rw [(h _ y).1 k, (gaugeToFibreAlgebra_adjointPart_positivePart_negativePart g).1]
  · rw [(h _ y).2, (gaugeToFibreAlgebra_adjointPart_positivePart_negativePart g).2.2]

theorem gaugeToFibreAlgebra_comm_massComplexStructure : ∀ g ∈ unitary (GaugeAmbientAlgebra 2 2), (∀ u, (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g).actOnConfig (fieldMassComplexStructure u) = fieldMassComplexStructure ((bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g).actOnConfig u)) ∧
    ∀ w, deformationEquationIncl ((bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g).actOnEquation (deformationEquationProj (deformationMassComplexStructure w))) + deformationGaugeIncl ((bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g).adjointPart (deformationGaugeProj (deformationMassComplexStructure w))) =
      deformationMassComplexStructure (deformationEquationIncl ((bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g).actOnEquation (deformationEquationProj w)) + deformationGaugeIncl ((bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g).adjointPart (deformationGaugeProj w))) := by
  intro g _
  have hy := actOnEquation_gaugeToFibreAlgebra g
  refine ⟨fun u => ?_, fun w => ?_⟩
  · apply fieldSpace_ext
    · intro i; fin_cases i <;> simp [fieldMassComplexStructure, actOnConfig_gaugeToFibreAlgebra_fst, actOnConfig_gaugeToFibreAlgebra_snd]
    · simp [fieldMassComplexStructure, actOnConfig_gaugeToFibreAlgebra_fst, actOnConfig_gaugeToFibreAlgebra_snd, groupAction_imaginaryUnitAction]
  · rw [(gaugeToFibreAlgebra_adjointPart_positivePart_negativePart g).1]
    apply deformationTarget_ext
    · simp [deformationMassComplexStructure, fieldMassComplexStructure, symbol, symbolAdjoint, (actOnEquation_gaugeToFibreAlgebra g _).1]
    · intro k; fin_cases k <;> simp [deformationMassComplexStructure, fieldMassComplexStructure, symbol, symbolAdjoint, (actOnEquation_gaugeToFibreAlgebra g _).1]
    · simp [deformationMassComplexStructure, fieldMassComplexStructure, symbol, symbolAdjoint, (actOnEquation_gaugeToFibreAlgebra g _).2, groupAction_imaginaryUnitAction]

end MonopoleEquations.SymbolComplexStructure
