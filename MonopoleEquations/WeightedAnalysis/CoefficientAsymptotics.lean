import MonopoleEquations.WeightedAnalysis.InnerDiskRotatedModelComparison
open scoped Quaternion Topology RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath WarpedMetricAsymptotics

theorem coefficientAsymptotics [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] [Fact WeightProperties] [Fact CoefficientsScaledBoundedEquivariant] [Fact FieldComponentProperties] [Fact SymbolComplexStructureProperties]
    [Fact InterpolatedMetricFamilyProperties] [Fact SeedReferenceProperties] : CoefficientAsymptotics := by
  intro D hD s ε hε
  have hG : ScaleFunctionsProperties := Fact.out
  obtain ⟨C1, h1⟩ := norm_sub_le_div_slowWeight_innerDisk hG Fact.out Fact.out Fact.out Fact.out Fact.out Fact.out Fact.out hD s
  obtain ⟨C2, h2⟩ := norm_sub_le_div_slowWeight_outsideUnitDisk hG Fact.out Fact.out Fact.out Fact.out Fact.out hD s
  set C := max (max C1 C2) 0
  refine ⟨C / ε, fun z hz hR => ?_⟩
  have hr := slowWeight_pos hG z
  have key : ∀ c, c ≤ C → c / slowWeight z ≤ ε := fun c hc => by
    rw [div_lt_iff₀ hε] at hR
    rw [div_le_iff₀ hr]
    nlinarith
  have hc1 : C1 ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hc2 : C2 ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨fun hT => ?_, fun hF => ?_⟩
  · obtain ⟨a, b, c⟩ := h1 z hz hT
    exact ⟨a.trans (key _ hc1), b.trans (key _ hc1), c.trans (key _ hc1)⟩
  · obtain ⟨a, b⟩ := h2 z hz hF
    exact ⟨a.trans (key _ hc2), b.trans (key _ hc2)⟩

instance instFactCoefficientAsymptotics
    [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] [Fact WeightProperties] [Fact CoefficientsScaledBoundedEquivariant] [Fact FieldComponentProperties] [Fact SymbolComplexStructureProperties]
    [Fact InterpolatedMetricFamilyProperties] [Fact SeedReferenceProperties] : Fact CoefficientAsymptotics := ⟨coefficientAsymptotics⟩

end MonopoleEquations
