import MonopoleEquations.WeightedAnalysis.MassTermFieldComponents
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations.FibreMassTerm
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

variable (D : CouplingPath)

def scaledOrbitMap (ξ : GaugeAlgebra) : MatterSpace := infinitesimalRepresentation (InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling ξ) basePointSpinor

def quaternionicOrbitContraction (u : FieldSpace) : MatterSpace :=
  scaledOrbitMap D (u.fst 0) - imaginaryUnitAction 0 (scaledOrbitMap D (u.fst 1)) - imaginaryUnitAction 1 (scaledOrbitMap D (u.fst 2)) - imaginaryUnitAction 2 (scaledOrbitMap D (u.fst 3))

theorem scaledOrbitMap_neg (ξ : GaugeAlgebra) : scaledOrbitMap D (-ξ) = -scaledOrbitMap D ξ := by simp [scaledOrbitMap, map_neg]

theorem massTerm_fst_fst (v : FieldSpace) : (D.massTerm v).fst.fst = -InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling (bifundamentalDoubletFirstRep.infinitesimalActionDual basePointSpinor v.snd) := by
  show -InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling (clmOfFun (bifundamentalDoubletFirstRep.infinitesimalActionDual basePointSpinor) v.snd) = _
  rw [clmOfFun_infinitesimalActionDual]

theorem massTerm_fst_snd (v : FieldSpace) (k : Fin 3) : (D.massTerm v).fst.snd k = -InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling (bifundamentalDoubletFirstRep.polarizedMomentMap k basePointSpinor v.snd) := rfl

theorem massTerm_snd_eq_sum_symbol_gaugeAction (v : FieldSpace) : (D.massTerm v).snd = ∑ i, bifundamentalDoubletFirstRep.symbol i (infinitesimalRepresentation (InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling (v.fst i)) basePointSpinor) := rfl

theorem massTerm_snd_eq_quaternionicOrbitContraction (v : FieldSpace) : (D.massTerm v).snd = quaternionicOrbitContraction D v := by
  rw [massTerm_snd_eq_sum_symbol_gaugeAction, Fin.sum_univ_four, symbol_zero_apply, symbol_one_apply, symbol_two_apply, symbol_three_apply]
  simp only [quaternionicOrbitContraction, scaledOrbitMap]; abel

theorem symbol_zero_fst_fst (w : FieldSpace) : (symbol 0 w).fst.fst = -w.fst 0 := rfl
theorem symbol_zero_fst_snd_zero (w : FieldSpace) : (symbol 0 w).fst.snd 0 = w.fst 1 := rfl
theorem symbol_zero_fst_snd_one (w : FieldSpace) : (symbol 0 w).fst.snd 1 = w.fst 2 := rfl
theorem symbol_zero_fst_snd_two (w : FieldSpace) : (symbol 0 w).fst.snd 2 = w.fst 3 := rfl
theorem symbol_zero_snd (w : FieldSpace) : (symbol 0 w).snd = w.snd := rfl

theorem inner_couplingScale_infinitesimalActionDual (ξ : GaugeAlgebra) (φ : MatterSpace) : ⟪ξ, InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling (bifundamentalDoubletFirstRep.infinitesimalActionDual basePointSpinor φ)⟫ = ⟪scaledOrbitMap D ξ, φ⟫ := by
  rw [← InfinitesimalGaugeAlgebra.inner_couplingScale, real_inner_comm, inner_infinitesimalActionDual]; rfl

theorem inner_couplingScale_polarizedMomentMap (k : Fin 3) (ξ : GaugeAlgebra) (φ : MatterSpace) : ⟪ξ, InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling (bifundamentalDoubletFirstRep.polarizedMomentMap k basePointSpinor φ)⟫ = ⟪imaginaryUnitAction k (scaledOrbitMap D ξ), φ⟫ := by
  rw [← InfinitesimalGaugeAlgebra.inner_couplingScale, real_inner_comm, QuaternionicRepresentation.inner_polarizedMomentMap]; rfl

theorem inner_symbol_zero_massTerm (w v : FieldSpace) : ⟪symbol 0 w, D.massTerm v⟫ = ⟪quaternionicOrbitContraction D w, v.snd⟫ + ⟪quaternionicOrbitContraction D v, w.snd⟫ := by
  rw [deformationTarget_inner, Fin.sum_univ_three, symbol_zero_fst_fst, symbol_zero_fst_snd_zero, symbol_zero_fst_snd_one, symbol_zero_fst_snd_two, symbol_zero_snd, massTerm_fst_fst, massTerm_fst_snd, massTerm_fst_snd, massTerm_fst_snd,
    massTerm_snd_eq_quaternionicOrbitContraction]
  simp only [inner_neg_left, inner_neg_right, neg_neg, inner_couplingScale_infinitesimalActionDual, inner_couplingScale_polarizedMomentMap]
  rw [real_inner_comm w.snd]
  simp only [quaternionicOrbitContraction, inner_sub_left]
  ring

theorem inner_symbol_zero_massTerm_comm (w v : FieldSpace) : ⟪symbol 0 w, D.massTerm v⟫ = ⟪symbol 0 v, D.massTerm w⟫ := by
  rw [inner_symbol_zero_massTerm, inner_symbol_zero_massTerm]; ring

theorem fieldSymbolComplexStructure_fst_zero (u : FieldSpace) : (fieldSymbolComplexStructure u).fst 0 = -u.fst 2 := rfl
theorem fieldSymbolComplexStructure_fst_one (u : FieldSpace) : (fieldSymbolComplexStructure u).fst 1 = -u.fst 3 := rfl
theorem fieldSymbolComplexStructure_fst_two (u : FieldSpace) : (fieldSymbolComplexStructure u).fst 2 = u.fst 0 := rfl
theorem fieldSymbolComplexStructure_fst_three (u : FieldSpace) : (fieldSymbolComplexStructure u).fst 3 = u.fst 1 := rfl
theorem fieldSymbolComplexStructure_snd (u : FieldSpace) : (fieldSymbolComplexStructure u).snd = imaginaryUnitAction 1 u.snd := rfl
theorem fieldMassComplexStructure_fst_zero (u : FieldSpace) : (fieldMassComplexStructure u).fst 0 = u.fst 2 := rfl
theorem fieldMassComplexStructure_fst_one (u : FieldSpace) : (fieldMassComplexStructure u).fst 1 = u.fst 3 := rfl
theorem fieldMassComplexStructure_fst_two (u : FieldSpace) : (fieldMassComplexStructure u).fst 2 = -u.fst 0 := rfl
theorem fieldMassComplexStructure_fst_three (u : FieldSpace) : (fieldMassComplexStructure u).fst 3 = -u.fst 1 := rfl
theorem fieldMassComplexStructure_snd (u : FieldSpace) : (fieldMassComplexStructure u).snd = imaginaryUnitAction 1 u.snd := rfl
theorem fieldQuaternionicUnit_fst_zero (u : FieldSpace) : (fieldQuaternionicUnit u).fst 0 = -u.fst 1 := rfl
theorem fieldQuaternionicUnit_fst_one (u : FieldSpace) : (fieldQuaternionicUnit u).fst 1 = u.fst 0 := rfl
theorem fieldQuaternionicUnit_fst_two (u : FieldSpace) : (fieldQuaternionicUnit u).fst 2 = u.fst 3 := rfl
theorem fieldQuaternionicUnit_fst_three (u : FieldSpace) : (fieldQuaternionicUnit u).fst 3 = -u.fst 2 := rfl
theorem fieldQuaternionicUnit_snd (u : FieldSpace) : (fieldQuaternionicUnit u).snd = imaginaryUnitAction 0 u.snd := rfl

theorem quaternionicOrbitContraction_fieldSymbolComplexStructure (u : FieldSpace) : quaternionicOrbitContraction D (fieldSymbolComplexStructure u) = -imaginaryUnitAction 1 (quaternionicOrbitContraction D u) := by
  simp only [quaternionicOrbitContraction, fieldSymbolComplexStructure_fst_zero, fieldSymbolComplexStructure_fst_one, fieldSymbolComplexStructure_fst_two, fieldSymbolComplexStructure_fst_three, scaledOrbitMap_neg, map_sub, map_neg, imaginaryUnitAction_one_zero, imaginaryUnitAction_one_one, imaginaryUnitAction_one_two]; abel

theorem quaternionicOrbitContraction_fieldMassComplexStructure (u : FieldSpace) : quaternionicOrbitContraction D (fieldMassComplexStructure u) = imaginaryUnitAction 1 (quaternionicOrbitContraction D u) := by
  simp only [quaternionicOrbitContraction, fieldMassComplexStructure_fst_zero, fieldMassComplexStructure_fst_one, fieldMassComplexStructure_fst_two, fieldMassComplexStructure_fst_three, scaledOrbitMap_neg, map_sub, map_neg, imaginaryUnitAction_one_zero, imaginaryUnitAction_one_one, imaginaryUnitAction_one_two]; abel

theorem quaternionicOrbitContraction_fieldQuaternionicUnit (u : FieldSpace) : quaternionicOrbitContraction D (fieldQuaternionicUnit u) = -imaginaryUnitAction 0 (quaternionicOrbitContraction D u) := by
  simp only [quaternionicOrbitContraction, fieldQuaternionicUnit_fst_zero, fieldQuaternionicUnit_fst_one, fieldQuaternionicUnit_fst_two, fieldQuaternionicUnit_fst_three, scaledOrbitMap_neg, map_sub, map_neg, imaginaryUnitAction_zero_zero, imaginaryUnitAction_zero_one, imaginaryUnitAction_zero_two]; abel

theorem inner_fieldMassComplexStructure_left (a b : FieldSpace) : ⟪fieldMassComplexStructure a, b⟫ = -⟪a, fieldMassComplexStructure b⟫ := by
  rw [fieldSpace_inner, fieldSpace_inner, Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [fieldMassComplexStructure_fst_zero, fieldMassComplexStructure_fst_one, fieldMassComplexStructure_fst_two, fieldMassComplexStructure_fst_three, fieldMassComplexStructure_snd, inner_neg_left, inner_neg_right, inner_imaginaryUnitAction_left]
  ring

theorem inner_fieldQuaternionicUnit_left (a b : FieldSpace) : ⟪fieldQuaternionicUnit a, b⟫ = -⟪a, fieldQuaternionicUnit b⟫ := by
  rw [fieldSpace_inner, fieldSpace_inner, Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [fieldQuaternionicUnit_fst_zero, fieldQuaternionicUnit_fst_one, fieldQuaternionicUnit_fst_two, fieldQuaternionicUnit_fst_three, fieldQuaternionicUnit_snd, inner_neg_left, inner_neg_right, inner_imaginaryUnitAction_left]
  ring

end MonopoleEquations.FibreMassTerm
