import MonopoleEquations.WeightedAnalysis.ModelCoefficientProperties
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations.NegationEquivariance
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem bifundamentalDoubletFirstRep_isQuaternionicUnitary : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := MonopoleEquations.QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary

def IntertwinesNegationSymmetries (T T' : FieldSpace →L[ℝ] DeformationTarget) : Prop := T ∘L fieldNegationSymmetry = deformationNegationSymmetry ∘L T'
def AnticommutesWithFieldNegation (X X' : FieldSpace →L[ℝ] FieldSpace) : Prop := X ∘L fieldNegationSymmetry = -(fieldNegationSymmetry ∘L X')

theorem IntertwinesNegationSymmetries.add {T T' S S' : FieldSpace →L[ℝ] DeformationTarget} (h : IntertwinesNegationSymmetries T T') (h' : IntertwinesNegationSymmetries S S') : IntertwinesNegationSymmetries (T + S) (T' + S') := by
  unfold IntertwinesNegationSymmetries at *; rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, h, h']
theorem IntertwinesNegationSymmetries.sub {T T' S S' : FieldSpace →L[ℝ] DeformationTarget} (h : IntertwinesNegationSymmetries T T') (h' : IntertwinesNegationSymmetries S S') : IntertwinesNegationSymmetries (T - S) (T' - S') := by
  unfold IntertwinesNegationSymmetries at *; rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, h, h']
theorem IntertwinesNegationSymmetries.smul {T T' : FieldSpace →L[ℝ] DeformationTarget} (c : ℝ) (h : IntertwinesNegationSymmetries T T') : IntertwinesNegationSymmetries (c • T) (c • T') := by
  unfold IntertwinesNegationSymmetries at *; rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, h]
theorem IntertwinesNegationSymmetries.sum_fin_two {T T' : Fin 2 → FieldSpace →L[ℝ] DeformationTarget} (h : ∀ j, IntertwinesNegationSymmetries (T j) (T' j)) : IntertwinesNegationSymmetries (∑ j, T j) (∑ j, T' j) := by
  simp only [Fin.sum_univ_two]; exact (h 0).add (h 1)
theorem AnticommutesWithFieldNegation.add {X X' Y Y' : FieldSpace →L[ℝ] FieldSpace} (h : AnticommutesWithFieldNegation X X') (h' : AnticommutesWithFieldNegation Y Y') : AnticommutesWithFieldNegation (X + Y) (X' + Y') := by
  unfold AnticommutesWithFieldNegation at *; rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, h, h', neg_add]

section
variable (hF : FieldComponentProperties) (hS : SymbolComplexStructureProperties)
include hS in
theorem intertwinesNegationSymmetries_symbol_comp (j : Fin 2) {X X' : FieldSpace →L[ℝ] FieldSpace} (h : AnticommutesWithFieldNegation X X') : IntertwinesNegationSymmetries (symbol j ∘L X) (symbol j ∘L X') := by
  obtain ⟨-, -, -, -, -, hg, -⟩ := hS
  unfold IntertwinesNegationSymmetries AnticommutesWithFieldNegation at *
  rw [ContinuousLinearMap.comp_assoc, h, ContinuousLinearMap.comp_neg, ← ContinuousLinearMap.comp_assoc,
    (hg j).1, ContinuousLinearMap.neg_comp, neg_neg, ContinuousLinearMap.comp_assoc]

include hF in
theorem anticommutesWithFieldNegation_fieldDiagonal_neg (a b c : ℝ) : AnticommutesWithFieldNegation (fieldDiagonal a b c) (fieldDiagonal (-a) (-b) (-c)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hdg, -, -, ⟨L, hL⟩, -⟩ := hF
  unfold AnticommutesWithFieldNegation
  have : fieldDiagonal (-a) (-b) (-c) = -fieldDiagonal a b c := by
    have e := hL (-(a, b, c)); simp only [Prod.fst_neg, Prod.snd_neg] at e
    rw [← e, map_neg, hL]
  rw [this, ContinuousLinearMap.comp_neg, neg_neg, (hdg a b c).1]

include hF hS in
theorem anticommutesWithFieldNegation_fieldInfinitesimalAction {ξ ξ' : GaugeAlgebra} (h : ξ = -gaugeNegationSymmetry ξ') : AnticommutesWithFieldNegation (fieldInfinitesimalAction ξ) (fieldInfinitesimalAction ξ') := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨L, hL⟩, -⟩ := hF
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hr, -⟩ := hS
  unfold AnticommutesWithFieldNegation
  have : fieldInfinitesimalAction ξ = -fieldInfinitesimalAction (gaugeNegationSymmetry ξ') := by rw [← hL, ← hL, h, map_neg]
  rw [this, ContinuousLinearMap.neg_comp, (hr ξ').2.2.2.2]

end
end MonopoleEquations.NegationEquivariance
