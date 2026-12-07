import MonopoleEquations.WeightedAnalysis.ModelCoefficientProperties
import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter
noncomputable section
namespace MonopoleEquations
namespace WarpedMetricAsymptotics
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

def symbolDiagonalSum (p : Fin 2 → Fin 3 → ℝ) : FieldSpace →L[ℝ] DeformationTarget := ∑ j, symbol j ∘L fieldDiagonal (p j 0) (p j 1) (p j 2)

theorem exists_clm_fieldDiagonal_eq_sum_smul (hA : FieldComponentProperties) : ∃ L : ℝ × ℝ × ℝ →L[ℝ] FieldSpace →L[ℝ] FieldSpace, ∀ a b c,
    fieldDiagonal a b c = a • L (1, 0, 0) + b • L (0, 1, 0) + c • L (0, 0, 1) := by
  obtain ⟨L, hL⟩ := hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨L, fun a b c => ?_⟩
  have e : ((a, b, c) : ℝ × ℝ × ℝ) = a • (1, 0, 0) + b • (0, 1, 0) + c • (0, 0, 1) := by
    ext <;> simp
  rw [show fieldDiagonal a b c = L (a, b, c) from (hL (a, b, c)).symm, e, map_add, map_add, map_smul,
    map_smul, map_smul]

theorem exists_clm_fieldDiagonal_eq (hA : FieldComponentProperties) : ∃ L : ℝ × ℝ × ℝ →L[ℝ] FieldSpace →L[ℝ] FieldSpace, ∀ a b c, fieldDiagonal a b c = L (a, b, c) := by
  obtain ⟨L, hL⟩ := hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨L, fun a b c => (hL (a, b, c)).symm⟩

theorem exists_clm_fieldInfinitesimalAction_eq (hA : FieldComponentProperties) : ∃ R : GaugeAlgebra →L[ℝ] FieldSpace →L[ℝ] FieldSpace, ∀ ξ, fieldInfinitesimalAction ξ = R ξ := by
  obtain ⟨R, hR⟩ := hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨R, fun ξ => (hR ξ).symm⟩

theorem norm_prod_three_le_sum_abs (a b c : ℝ) : ‖((a, b, c) : ℝ × ℝ × ℝ)‖ ≤ |a| + |b| + |c| := by
  simp only [Prod.norm_def, Real.norm_eq_abs]
  refine max_le (by linarith [abs_nonneg b, abs_nonneg c]) (max_le ?_ ?_) <;>
    linarith [abs_nonneg a, abs_nonneg b, abs_nonneg c]

theorem exists_norm_symbolDiagonalSum_le (hA : FieldComponentProperties) : ∃ K, 0 ≤ K ∧ ∀ p, ‖symbolDiagonalSum p‖ ≤ K * ∑ j, (|p j 0| + |p j 1| + |p j 2|) := by
  obtain ⟨L, hL⟩ := exists_clm_fieldDiagonal_eq hA
  refine ⟨(‖symbol 0‖ + ‖symbol 1‖) * ‖L‖, by positivity, fun p => ?_⟩
  unfold symbolDiagonalSum
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [hL]
  have hg : ‖symbol j‖ ≤ ‖symbol 0‖ + ‖symbol 1‖ := by
    fin_cases j <;> simp <;> linarith [norm_nonneg (symbol 0), norm_nonneg (symbol 1)]
  calc ‖symbol j ∘L L (p j 0, p j 1, p j 2)‖ ≤ ‖symbol j‖ * (‖L‖ * ‖((p j 0, p j 1, p j 2) : ℝ × ℝ × ℝ)‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (L.le_opNorm _) (norm_nonneg _))
    _ ≤ (‖symbol 0‖ + ‖symbol 1‖) * (‖L‖ * (|p j 0| + |p j 1| + |p j 2|)) := by
        gcongr
        exact norm_prod_three_le_sum_abs _ _ _
    _ = _ := by ring

theorem symbol_sum_sub_eq_symbolDiagonalSum (hA : FieldComponentProperties) (hS : SymbolComplexStructureProperties) (r e : ℝ) (Y : GaugeAlgebra) (a : Fin 2 → ℝ)
    (d n : Fin 2 → Fin 3 → ℝ) :
    r • ∑ j, symbol j ∘L (fieldInfinitesimalAction (a j • Y) + fieldDiagonal (d j 0) (d j 1) (d j 2)) -
      r • ∑ j, symbol j ∘L fieldDiagonal (n j 0) (n j 1) (n j 2) -
      symbol 0 ∘L ((-(r * a 1)) • (1 : FieldSpace →L[ℝ] FieldSpace) - (r * a 0) • fieldSymbolComplexStructure) ∘L
        (fieldDiagonal (e - 1) (-(1 / 10)) (-(1 / 2)) + fieldSymbolComplexStructure ∘L fieldInfinitesimalAction Y) =
    symbolDiagonalSum (fun j => ![r * d j 0 - r * n j 0 - ![-(r * a 1), r * a 0] j * (e - 1),
      r * d j 1 - r * n j 1 - ![-(r * a 1), r * a 0] j * (-(1 / 10)),
      r * d j 2 - r * n j 2 - ![-(r * a 1), r * a 0] j * (-(1 / 2))]) := by
  obtain ⟨L, hL⟩ := exists_clm_fieldDiagonal_eq_sum_smul hA
  obtain ⟨R, hR⟩ := exists_clm_fieldInfinitesimalAction_eq hA
  have hg1 : symbol 1 = -symbol 0 ∘L fieldSymbolComplexStructure := hS.2.2.2.1
  have hJJ : fieldSymbolComplexStructure ∘L fieldSymbolComplexStructure = -1 := hS.2.2.2.2.2.2.2.1
  have h0 : ∀ w, symbol 0 (fieldSymbolComplexStructure w) = -symbol 1 w := fun w => by rw [hg1]; simp
  have hJ : ∀ w, fieldSymbolComplexStructure (fieldSymbolComplexStructure w) = -w := fun w => by
    have := congrArg (fun T : FieldSpace →L[ℝ] FieldSpace => T w) hJJ; simpa using this
  have h1 : ∀ w, symbol 1 (fieldSymbolComplexStructure w) = symbol 0 w := fun w => by rw [hg1]; simp [hJ]
  ext v
  simp only [symbolDiagonalSum, hL, hR, Fin.sum_univ_two, map_smul, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.one_apply, map_add, map_sub, map_neg, h0, h1, hJ, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  module

end WarpedMetricAsymptotics
end MonopoleEquations
