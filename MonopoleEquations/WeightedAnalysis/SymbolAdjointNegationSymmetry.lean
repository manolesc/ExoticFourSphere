import MonopoleEquations.WeightedAnalysis.MassTermSymbolComplexStructure
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations.FibreMassTerm
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem inner_symbol_zero_eq_inner_symbolAdjoint_zero (hS : SymbolComplexStructureProperties) (a : FieldSpace) (y : DeformationTarget) : ⟪symbol 0 a, y⟫ = ⟪a, symbolAdjoint 0 y⟫ := hS.1 0 a y

theorem symbol_zero_symbolAdjoint_zero (hS : SymbolComplexStructureProperties) (y : DeformationTarget) : symbol 0 (symbolAdjoint 0 y) = y := by
  have := congrArg (fun L => L y) hS.2.2.1; simpa using this

theorem symbolAdjoint_zero_symbol_zero (hS : SymbolComplexStructureProperties) (a : FieldSpace) : symbolAdjoint 0 (symbol 0 a) = a := by
  have := congrArg (fun L => L a) hS.2.1; simpa using this

theorem eq_of_forall_inner_symbol_zero_eq (hS : SymbolComplexStructureProperties) {y y' : DeformationTarget} (h : ∀ w, ⟪symbol 0 w, y⟫ = ⟪symbol 0 w, y'⟫) : y = y' :=
  ext_inner_left ℝ fun x => by rw [← symbol_zero_symbolAdjoint_zero hS x]; exact h _

theorem symbol_one_eq_neg_symbol_zero_fieldSymbolComplexStructure (hS : SymbolComplexStructureProperties) (v : FieldSpace) : symbol 1 v = -symbol 0 (fieldSymbolComplexStructure v) := by
  have := congrArg (fun L => L v) hS.2.2.2.1; simpa using this

theorem inner_fieldSymbolComplexStructure_left (a b : FieldSpace) : ⟪fieldSymbolComplexStructure a, b⟫ = -⟪a, fieldSymbolComplexStructure b⟫ := by
  rw [fieldSpace_inner, fieldSpace_inner, Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [fieldSymbolComplexStructure_fst_zero, fieldSymbolComplexStructure_fst_one, fieldSymbolComplexStructure_fst_two, fieldSymbolComplexStructure_fst_three, fieldSymbolComplexStructure_snd, inner_neg_left, inner_neg_right, inner_imaginaryUnitAction_left]
  ring

theorem symbolAdjoint_one_eq_fieldSymbolComplexStructure (hS : SymbolComplexStructureProperties) (y : DeformationTarget) : symbolAdjoint 1 y = fieldSymbolComplexStructure (symbolAdjoint 0 y) := by
  refine ext_inner_right ℝ fun z => ?_
  have e1 : ⟪symbol 1 z, y⟫ = ⟪z, symbolAdjoint 1 y⟫ := hS.1 1 z y
  rw [symbol_one_eq_neg_symbol_zero_fieldSymbolComplexStructure hS, inner_neg_left, inner_symbol_zero_eq_inner_symbolAdjoint_zero hS, inner_fieldSymbolComplexStructure_left] at e1
  rw [real_inner_comm, ← e1, neg_neg, real_inner_comm]

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem inner_apply_comm_of_norm_eq_of_involutive (T : E →L[ℝ] E) (hn : ∀ x, ‖T x‖ = ‖x‖) (hi : ∀ x, T (T x) = x) (a b : E) :
    ⟪T a, b⟫ = ⟪a, T b⟫ := by
  let L : E →ₗᵢ[ℝ] E := { toLinearMap := T.toLinearMap, norm_map' := hn }
  have := L.inner_map_map a (T b)
  have e : L a = T a := rfl
  have e' : L (T b) = T (T b) := rfl
  rw [e, e', hi] at this
  exact this
end

theorem positiveAction_negationLift_apply (x : MatterSpace) : bifundamentalDoubletFirstRep.positiveAction negationLift x = imaginaryUnitAction 1 (bifundamentalDoubletFirstRep.groupAction imaginaryUnitGauge x) := rfl
theorem fieldNegationSymmetry_snd (u : FieldSpace) : (fieldNegationSymmetry u).snd = bifundamentalDoubletFirstRep.positiveAction negationLift u.snd := rfl

section
variable (hA : FrameChangeActionProperties)
include hA
theorem imaginaryUnitGauge_mem_unitary : imaginaryUnitGauge ∈ unitary (GaugeAmbientAlgebra 2 2) := hA.2.2.2.2.2.2.2.2.1
theorem negationLift_mem_unitary : negationLift ∈ unitary (SpinGaugeMonoid 2 2) := by
  rw [hA.2.2.2.2.2.2.1]; exact hA.2.2.2.2.1 _ _ (imaginaryUnitGauge_mem_unitary hA)
theorem fieldNegationSymmetry_apply_apply (u : FieldSpace) : fieldNegationSymmetry (fieldNegationSymmetry u) = u := hA.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u
theorem norm_fieldNegationSymmetry (u : FieldSpace) : ‖fieldNegationSymmetry u‖ = ‖u‖ := ((hA.1 negationLift negationLift (negationLift_mem_unitary hA) (negationLift_mem_unitary hA)).2.2.2.1 u)
theorem inner_fieldNegationSymmetry_left (a b : FieldSpace) : ⟪fieldNegationSymmetry a, b⟫ = ⟪a, fieldNegationSymmetry b⟫ := inner_apply_comm_of_norm_eq_of_involutive fieldNegationSymmetry (norm_fieldNegationSymmetry hA) (fieldNegationSymmetry_apply_apply hA) a b
theorem positiveAction_negationLift_basePointSpinor : bifundamentalDoubletFirstRep.positiveAction negationLift basePointSpinor = basePointSpinor := hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem positiveAction_negationLift_apply_apply (x : MatterSpace) : bifundamentalDoubletFirstRep.positiveAction negationLift (bifundamentalDoubletFirstRep.positiveAction negationLift x) = x := by
  have := congrArg Prod.snd (congrArg WithLp.ofLp (fieldNegationSymmetry_apply_apply hA (mkField 0 x)))
  exact this
theorem norm_positiveAction_negationLift (x : MatterSpace) : ‖bifundamentalDoubletFirstRep.positiveAction negationLift x‖ = ‖x‖ := by
  rw [positiveAction_negationLift_apply, imaginaryUnitAction, bifundamentalDoubletFirstRep_isQuaternionicUnitary.norm_quaternionMul, norm_imaginaryUnits, one_mul, bifundamentalDoubletFirstRep_isQuaternionicUnitary.norm_groupAction (imaginaryUnitGauge_mem_unitary hA)]
theorem inner_positiveAction_negationLift_left (a b : MatterSpace) : ⟪bifundamentalDoubletFirstRep.positiveAction negationLift a, b⟫ = ⟪a, bifundamentalDoubletFirstRep.positiveAction negationLift b⟫ := by
  let T : MatterSpace →L[ℝ] MatterSpace := bifundamentalDoubletFirstRep.positiveAction negationLift
  exact inner_apply_comm_of_norm_eq_of_involutive T (norm_positiveAction_negationLift hA) (positiveAction_negationLift_apply_apply hA) a b
theorem groupAction_imaginaryUnitGauge_imaginaryUnitAction (a : Fin 3) (x : MatterSpace) : bifundamentalDoubletFirstRep.groupAction imaginaryUnitGauge (imaginaryUnitAction a x) = imaginaryUnitAction a (bifundamentalDoubletFirstRep.groupAction imaginaryUnitGauge x) := by
  have := congrArg (fun L => L x) (bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_commute_quaternionMul imaginaryUnitGauge (imaginaryUnits a)); exact this
theorem positiveAction_negationLift_imaginaryUnitAction_zero (x : MatterSpace) : bifundamentalDoubletFirstRep.positiveAction negationLift (imaginaryUnitAction 0 x) = -imaginaryUnitAction 0 (bifundamentalDoubletFirstRep.positiveAction negationLift x) := by
  rw [positiveAction_negationLift_apply, positiveAction_negationLift_apply, groupAction_imaginaryUnitGauge_imaginaryUnitAction hA, imaginaryUnitAction_one_zero, imaginaryUnitAction_zero_one]
theorem positiveAction_negationLift_imaginaryUnitAction_one (x : MatterSpace) : bifundamentalDoubletFirstRep.positiveAction negationLift (imaginaryUnitAction 1 x) = imaginaryUnitAction 1 (bifundamentalDoubletFirstRep.positiveAction negationLift x) := by
  rw [positiveAction_negationLift_apply, positiveAction_negationLift_apply, groupAction_imaginaryUnitGauge_imaginaryUnitAction hA]
theorem positiveAction_negationLift_imaginaryUnitAction_two (x : MatterSpace) : bifundamentalDoubletFirstRep.positiveAction negationLift (imaginaryUnitAction 2 x) = -imaginaryUnitAction 2 (bifundamentalDoubletFirstRep.positiveAction negationLift x) := by
  rw [positiveAction_negationLift_apply, positiveAction_negationLift_apply, groupAction_imaginaryUnitGauge_imaginaryUnitAction hA, imaginaryUnitAction_one_two, imaginaryUnitAction_two_one, neg_neg]
theorem scaledOrbitMap_gaugeNegationSymmetry (D : CouplingPath) (ξ : GaugeAlgebra) : scaledOrbitMap D (gaugeNegationSymmetry ξ) = bifundamentalDoubletFirstRep.positiveAction negationLift (scaledOrbitMap D ξ) := by
  have e : bifundamentalDoubletFirstRep.groupAction imaginaryUnitGauge (infinitesimalRepresentation (InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling ξ) basePointSpinor) = infinitesimalRepresentation (InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge (InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling ξ)) (bifundamentalDoubletFirstRep.groupAction imaginaryUnitGauge basePointSpinor) := by
    have := congrArg (fun L => L basePointSpinor) (bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_mul_infinitesimalAction (imaginaryUnitGauge_mem_unitary hA) (InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling ξ)); exact this
  rw [scaledOrbitMap, scaledOrbitMap, gaugeNegationSymmetry, InfinitesimalGaugeAlgebra.couplingScale_adjointAction, positiveAction_negationLift_apply, e, ← gaugeAction_imaginaryUnitAction_comm, ← positiveAction_negationLift_apply, positiveAction_negationLift_basePointSpinor hA]
end

end MonopoleEquations.FibreMassTerm
