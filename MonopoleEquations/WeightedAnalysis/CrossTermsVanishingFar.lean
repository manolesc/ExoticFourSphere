import MonopoleEquations.WeightedAnalysis.OutsideUnitDiskCoefficients
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

namespace DeformationCoefficientAlgebra

theorem inner_quaternionicSymbolAdjoint (hS : SymbolComplexStructureProperties) (a b : DeformationTarget) : ⟪quaternionicSymbolAdjoint a, quaternionicSymbolAdjoint b⟫ = ⟪a, b⟫ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h18, -⟩ := hS
  rw [← ContinuousLinearMap.adjoint_inner_right]
  have := congrArg (fun L : DeformationTarget →L[ℝ] DeformationTarget => L b) h18
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.one_apply] at this
  rw [this]

theorem adjoint_massTerm (hS : SymbolComplexStructureProperties) (hM : MassTermProperties) {D : CouplingPath} (hD : D.IsAdmissible) (w : DeformationTarget) :
    ContinuousLinearMap.adjoint (𝕜 := ℝ) D.massTerm w = quaternionicSymbolAdjoint (D.massTerm (quaternionicSymbolAdjoint w)) := by
  have hA : IsAdjointPair (quaternionicSymbolAdjoint ∘L D.massTerm) (quaternionicSymbolAdjoint ∘L D.massTerm) := (hM D hD).2.2.2.2.2.2.1
  apply ext_inner_left ℝ
  intro a
  rw [ContinuousLinearMap.adjoint_inner_right]
  have := hA a (quaternionicSymbolAdjoint w)
  simp only [ContinuousLinearMap.comp_apply] at this
  rw [← this, inner_quaternionicSymbolAdjoint hS]

theorem inner_coeff_massTerm_eq_zero (h : BasePointStabilizerIsLine) (hF : FieldComponentProperties) (D : CouplingPath) (T1 T3 : ℝ) (v : FieldSpace) :
    ⟪(T1 • coeffFirstAxis + T3 • coeffThirdAxis) v, D.massTerm v⟫ = 0 := by
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, inner_add_left,
    real_inner_smul_left, inner_coeffFirstAxis_massTerm_eq_zero h hF, inner_coeffThirdAxis_massTerm_eq_zero h hF, mul_zero, add_zero]

theorem inner_adjoint_coeff_adjoint_massTerm_eq_zero (h : BasePointStabilizerIsLine) (hF : FieldComponentProperties) (hS : SymbolComplexStructureProperties) (hM : MassTermProperties) {D : CouplingPath} (hD : D.IsAdmissible)
    (T1 T3 : ℝ) (w : DeformationTarget) :
    ⟪ContinuousLinearMap.adjoint (𝕜 := ℝ) (T1 • coeffFirstAxis + T3 • coeffThirdAxis) w,
      ContinuousLinearMap.adjoint (𝕜 := ℝ) D.massTerm w⟫ = 0 := by
  rw [ContinuousLinearMap.adjoint_inner_left, adjoint_massTerm hS hM hD, ← inner_quaternionicSymbolAdjoint hS w]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, map_add, map_smul,
    inner_add_right, real_inner_smul_right]
  have h1 := inner_quaternionicSymbolAdjoint_coeffFirstAxis_eq_neg hF (quaternionicSymbolAdjoint w) (quaternionicSymbolAdjoint (D.massTerm (quaternionicSymbolAdjoint w)))
  have h3 := inner_quaternionicSymbolAdjoint_coeffThirdAxis_symm hF (quaternionicSymbolAdjoint w) (quaternionicSymbolAdjoint (D.massTerm (quaternionicSymbolAdjoint w)))
  rw [inner_quaternionicSymbolAdjoint hS, inner_coeffFirstAxis_massTerm_eq_zero h hF] at h1
  rw [inner_quaternionicSymbolAdjoint hS, inner_coeffThirdAxis_massTerm_eq_zero h hF] at h3
  have e1 : ⟪quaternionicSymbolAdjoint w, quaternionicSymbolAdjoint (coeffFirstAxis (quaternionicSymbolAdjoint (D.massTerm (quaternionicSymbolAdjoint w))))⟫ = 0 := by linarith
  rw [e1, ← h3]; ring

end DeformationCoefficientAlgebra

theorem crossTermsVanishFar_holds [Fact FieldComponentProperties] [Fact SymbolComplexStructureProperties] [Fact MassTermProperties] [Fact SeedReferenceProperties] [Fact InterpolatedMetricFamilyProperties] [Fact BasePointStabilizerIsLine] :
    CrossTermsVanishFar := by
  intro D hD s z hz
  rw [DeformationCoefficientAlgebra.fiberDirectionPart_eq_of_mem_outsideUnitDisk (Fact.out : InterpolatedMetricFamilyProperties) (Fact.out : SeedReferenceProperties) hD s hz]
  exact ⟨DeformationCoefficientAlgebra.inner_coeff_massTerm_eq_zero Fact.out Fact.out D _ _,
    DeformationCoefficientAlgebra.inner_adjoint_coeff_adjoint_massTerm_eq_zero Fact.out Fact.out Fact.out Fact.out hD _ _⟩

instance instFactCrossTermsVanishFar
    [Fact FieldComponentProperties] [Fact SymbolComplexStructureProperties] [Fact MassTermProperties] [Fact SeedReferenceProperties] [Fact InterpolatedMetricFamilyProperties] [Fact BasePointStabilizerIsLine] :
    Fact CrossTermsVanishFar := ⟨crossTermsVanishFar_holds⟩

end MonopoleEquations
