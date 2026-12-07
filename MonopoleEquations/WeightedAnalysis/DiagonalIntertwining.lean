import MonopoleEquations.WeightedAnalysis.NormalizingMap
open scoped Quaternion Topology RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations.NormalizingMapIntertwining
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex

theorem fieldDiagonal_apply_fieldDiagonal (α β γ α' β' γ' : ℝ) (u : FieldSpace) :
    fieldDiagonal α β γ (fieldDiagonal α' β' γ' u) = fieldDiagonal (α * α') (β * β') (γ * γ') u := by
  apply fieldSpace_ext
  · intro i; fin_cases i <;> simp [smul_smul]
  · simp [smul_smul]

theorem fieldDiagonal_comp_comm (α β γ α' β' γ' : ℝ) : fieldDiagonal α β γ ∘L fieldDiagonal α' β' γ' = fieldDiagonal α' β' γ' ∘L fieldDiagonal α β γ := by
  ext1 u; simp only [ContinuousLinearMap.comp_apply, fieldDiagonal_apply_fieldDiagonal, mul_comm]

theorem fieldDiagonal_const (a : ℝ) : fieldDiagonal a a a = a • (1 : FieldSpace →L[ℝ] FieldSpace) := by
  ext1 u; apply fieldSpace_ext
  · intro i; fin_cases i <;> simp
  · simp

theorem normalizingMap_const (a : ℝ) : normalizingMap a a a = a • (1 : DeformationTarget →L[ℝ] DeformationTarget) := by
  ext1 w; apply deformationTarget_ext
  · simp
  · intro k; fin_cases k <;> simp
  · simp

theorem fieldInfinitesimalAction_comp_fieldDiagonal (ξ : GaugeAlgebra) (α β γ : ℝ) : fieldInfinitesimalAction ξ ∘L fieldDiagonal α β γ = fieldDiagonal α β γ ∘L fieldInfinitesimalAction ξ := by
  ext1 u; apply fieldSpace_ext
  · intro i; fin_cases i <;> simp [fieldInfinitesimalAction]
  · simp [fieldInfinitesimalAction]

theorem normalizingMap_comp_symbol (α β γ : ℝ) (j : Fin 2) : normalizingMap α β γ ∘L symbol j = symbol j ∘L fieldDiagonal α β γ := by
  ext1 u; apply deformationTarget_ext
  · fin_cases j <;> simp [symbol]
  · intro k; fin_cases j <;> fin_cases k <;> simp [symbol]
  · fin_cases j <;> simp [symbol]

theorem normalizingMap_comp_deformationGaugeIncl (α β γ : ℝ) : normalizingMap α β γ ∘L deformationGaugeIncl = α • deformationGaugeIncl := by
  ext1 ξ; apply deformationTarget_ext
  · simp [deformationGaugeIncl]
  · intro k; fin_cases k <;> simp [deformationGaugeIncl]
  · simp [deformationGaugeIncl]

def IntertwinesDiagonal (α β γ : ℝ) (T : FieldSpace →L[ℝ] DeformationTarget) : Prop := normalizingMap α β γ ∘L T = T ∘L fieldDiagonal α β γ

theorem IntertwinesDiagonal.add {α β γ : ℝ} {T T' : FieldSpace →L[ℝ] DeformationTarget} (h : IntertwinesDiagonal α β γ T) (h' : IntertwinesDiagonal α β γ T') : IntertwinesDiagonal α β γ (T + T') := by
  unfold IntertwinesDiagonal at *; rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp, h, h']

theorem IntertwinesDiagonal.smul {α β γ : ℝ} {T : FieldSpace →L[ℝ] DeformationTarget} (h : IntertwinesDiagonal α β γ T) (c : ℝ) : IntertwinesDiagonal α β γ (c • T) := by
  unfold IntertwinesDiagonal at *; rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, h]

theorem IntertwinesDiagonal.sum {α β γ : ℝ} {T : Fin 2 → FieldSpace →L[ℝ] DeformationTarget} (h : ∀ j, IntertwinesDiagonal α β γ (T j)) : IntertwinesDiagonal α β γ (∑ j, T j) := by
  rw [Fin.sum_univ_two]; exact (h 0).add (h 1)

theorem IntertwinesDiagonal.symbol_comp {α β γ : ℝ} (j : Fin 2) {X : FieldSpace →L[ℝ] FieldSpace} (h : X ∘L fieldDiagonal α β γ = fieldDiagonal α β γ ∘L X) :
    IntertwinesDiagonal α β γ (symbol j ∘L X) := by
  unfold IntertwinesDiagonal
  rw [← ContinuousLinearMap.comp_assoc, normalizingMap_comp_symbol, ContinuousLinearMap.comp_assoc, ← h, ContinuousLinearMap.comp_assoc]

theorem intertwinesDiagonal_of_forall_apply {α β γ : ℝ} {T : FieldSpace →L[ℝ] DeformationTarget} (h : ∀ u, normalizingMap α β γ (T u) = T (fieldDiagonal α β γ u)) : IntertwinesDiagonal α β γ T := by
  ext1 u; exact h u

end MonopoleEquations.NormalizingMapIntertwining
