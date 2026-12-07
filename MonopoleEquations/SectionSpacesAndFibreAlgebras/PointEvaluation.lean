import MonopoleEquations.SectionSpacesAndFibreAlgebras.PointEvaluationContinuity
noncomputable section
namespace MonopoleEquations

open CompactManifoldPointEvaluation in
theorem pointEvaluationProperties_of_compactInjective [Fact AtlasShrinkingExists] [Fact ChartJetNormBound] [Fact ContinuousExtensionProperties] [Fact InclusionProperties] [Fact CoordinateScaleCompactInjective] :
    PointEvaluationProperties := by
  intro X _ _ _ _ _ _ _ 𝒜 W _ _ _ κ hκ σ hco m hm
  obtain ⟨K⟩ := ((Fact.out : AtlasShrinkingExists) X 𝒜).2.1
  obtain ⟨C, hC0, hC⟩ := exists_norm_chart_apply_le_levelNorm hκ σ hco m hm K
  obtain ⟨hEn, -, hd, -⟩ := (Fact.out : ContinuousExtensionProperties) κ.smoothSections σ κ.smoothSections σ m m
  have := FiniteDimensional.complete ℝ W
  have hE := fun a x => pointEvaluation_apply_and_norm_le σ m a x C hC0 hEn hd (hC a x)
  have hspec : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ u, pointEvaluation σ m a x (σ.toCompletedLevel m u) = u.1 a x :=
    fun a x _ u => (hE a x).1 u
  have hev : ∀ a x, ‖pointEvaluation σ m a x‖ ≤ C := fun a x => (hE a x).2
  exact ⟨hspec, fun a _ _ _ => ⟨C, fun x _ => hev a x⟩, ⟨C, fun a x _ => hev a x⟩,
    fun y hy => eq_zero_of_pointEvaluation_eq_zero hκ σ hco m K C hC0 hev hspec y hy,
    fun y a => continuousOn_pointEvaluation σ m C hev hspec y a⟩

instance instFactPointEvaluationProperties
    [Fact AtlasShrinkingExists] [Fact ChartJetNormBound] [Fact ContinuousExtensionProperties] [Fact InclusionProperties] [Fact CoordinateScaleCompactInjective] :
    Fact PointEvaluationProperties := ⟨pointEvaluationProperties_of_compactInjective⟩

end MonopoleEquations
