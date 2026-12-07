import MonopoleEquations.ExponentialDecay.FluxTorusVectorBound
open scoped ContDiff Topology
open MeasureTheory Filter Metric Set
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations FluxCutoffIntegration

theorem solutionExponentsBounded_of_aPrioriBounds [Fact UniformAPrioriBounds] [Fact ExcessDensityBounds] [Fact FieldEquationsCoordFormulas] [Fact SeedReferenceProperties] [Fact InterpolatedMetricFamilyProperties] [Fact DbarIntegralIdentities] :
    SolutionExponentsBounded := by
  intro t₀ t' ht0 ht'
  obtain ⟨M, hM⟩ := (Fact.out : UniformAPrioriBounds) t₀ t' ht0 ht'
  obtain ⟨R₀, hR₀, hR⟩ := hM 1 one_pos
  obtain ⟨-, E, hE⟩ := (Fact.out : ExcessDensityBounds)
  refine ⟨max ((M + t₀ * E) / 2 / (2 * Real.pi)) ((M + t' * E) / 2 / (2 * Real.pi)), R₀, by linarith,
    fun R₁ hR₁ R₂ N e he => ?_⟩
  obtain ⟨ε, hε, -, hε'⟩ := hR R₁ hR₁ R₂ N e he
  refine ⟨ε, hε, fun τ y l c hg hl hN => ?_⟩
  obtain ⟨hA, -⟩ := hε' τ y l c hg hl hN
  obtain ⟨-, -, -, -, hEi, hEb⟩ := hE τ hg.mem_unitInterval
  have hπ : 0 < 2 * Real.pi := by positivity
  have key : ∀ b : Fin 2, |torusVector y (.inr b)| ≤ (M + doubletCouplings t₀ t' (.inr b) * E) / 2 / (2 * Real.pi) := by
    intro b
    rw [le_div_iff₀ hπ, mul_comm]
    exact two_pi_mul_abs_torusVector_inr_le ht0 ht' hg.mem_unitInterval hN.1.weightedConfiguration hA.integrableOn_defectVolumeDensity hA.integral_defectVolumeDensity_le hEi hEb b
  have k0 := key 0
  have k1 := key 1
  rw [torusVector_inr_zero, show doubletCouplings t₀ t' (.inr 0 : GaugeFactor 2 2) = t₀ from rfl] at k0
  rw [torusVector_inr_one, show doubletCouplings t₀ t' (.inr 1 : GaugeFactor 2 2) = t' from rfl] at k1
  exact ⟨k0.trans (le_max_left _ _), k1.trans (le_max_right _ _)⟩

instance instFactSolutionFluxIdentity
    [Fact UniformAPrioriBounds] [Fact ExcessDensityBounds] [Fact FieldEquationsCoordFormulas] [Fact SeedReferenceProperties] [Fact InterpolatedMetricFamilyProperties] [Fact DbarIntegralIdentities] : Fact SolutionExponentsBounded :=
  ⟨solutionExponentsBounded_of_aPrioriBounds⟩

end MonopoleEquations
