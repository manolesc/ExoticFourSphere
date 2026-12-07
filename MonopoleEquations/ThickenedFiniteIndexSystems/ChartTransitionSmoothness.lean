import MonopoleEquations.ThickenedFiniteIndexSystems.ChartTransitionContDiff
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations

theorem liftedChartTransitionsSmooth [Fact HasLocalSlices] [Fact OrbitDirectionsEquivariant] [Fact OrbitMapOpenSeparated] : LiftedChartTransitionsSmooth := by
  intro X Y L L' G _ _ _ _ _ _ _ _ _ _ _ _ _ 𝒢 hV r V V' ψ ψ' hc hc'
  classical
  have hQ : OrbitMapOpenSeparated := Fact.out
  have hO : OrbitDirectionsEquivariant := Fact.out
  have hS : HasLocalSlices := Fact.out
  let W := {v ∈ V | ∃ v' ∈ V', 𝒢.toOrbitSpace (v'.1, ψ' v') = 𝒢.toOrbitSpace (v.1, ψ v)}
  let τ : ℝ × RealCoordinateSpace r → ℝ × RealCoordinateSpace r := fun v => if h : v ∈ W then h.2.choose else v
  have hτ : ∀ v ∈ V, (∃ v' ∈ V', 𝒢.toOrbitSpace (v'.1, ψ' v') = 𝒢.toOrbitSpace (v.1, ψ v)) →
      τ v ∈ V' ∧ 𝒢.toOrbitSpace ((τ v).1, ψ' (τ v)) = 𝒢.toOrbitSpace (v.1, ψ v) := by
    intro v hv hW
    have h : v ∈ W := ⟨hv, hW⟩
    simp only [τ, dif_pos h]
    exact h.2.choose_spec
  have hτ1 : ∀ w, (τ w).1 = w.1 := by
    intro w
    by_cases h : w ∈ W
    · simp only [τ, dif_pos h]
      exact ((ChartTransitionSmoothness.toOrbitSpace_eq_iff hQ hV _ _).1 h.2.choose_spec.2.symm).1
    · simp only [τ, dif_neg h]
  refine ⟨τ, ChartTransitionSmoothness.isOpen_chart_overlap hQ hV hc hc', ?_, ?_⟩
  · intro v hv
    exact (ChartTransitionSmoothness.contDiffAt_chartTransition_and_det_ne_zero hQ hO hS hV hc hc' τ hτ1 hτ v hv.1 hv.2).1.contDiffWithinAt
  · intro v hv hW
    obtain ⟨-, h2, h3⟩ := ChartTransitionSmoothness.contDiffAt_chartTransition_and_det_ne_zero hQ hO hS hV hc hc' τ hτ1 hτ v hv hW
    obtain ⟨hτV, hτe⟩ := hτ v hv hW
    exact ⟨hτV, hτ1 v, hτe, h2, h3⟩

instance instFactChartTransitionCompatible [Fact HasLocalSlices] [Fact OrbitDirectionsEquivariant] [Fact OrbitMapOpenSeparated] :
    Fact LiftedChartTransitionsSmooth := ⟨liftedChartTransitionsSmooth⟩

end MonopoleEquations
