import MonopoleEquations.ThickenedFiniteIndexSystems.RegularPerturbationTrivialThickening
import MonopoleEquations.ThickenedFiniteIndexSystems.SubmersiveLocusOpen
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace ThickeningGenericity
open ParametrizedGaugeSystem RegularPerturbationExistence SurjectiveThickeningExistence

theorem exists_pos_lt_imp_mem_of_isCompact {α : Type} [TopologicalSpace α] (K U : Set α) (f : α → ℝ) (hK : IsCompact K)
    (hU : IsOpen U) (hf : Continuous f) (hnn : ∀ k, 0 ≤ f k) (h0 : ∀ k ∈ K, f k = 0 → k ∈ U) :
    ∃ ε₀ > 0, ∀ k ∈ K, f k < ε₀ → k ∈ U := by
  by_cases hne : (K \ U).Nonempty
  · obtain ⟨m, hm, hmin⟩ := (hK.diff hU).exists_isMinOn hne hf.continuousOn
    have hpos : 0 < f m := lt_of_le_of_ne (hnn m) (fun h => hm.2 (h0 m hm.1 h.symm))
    refine ⟨f m, hpos, fun k hk hlt => ?_⟩
    by_contra hkU
    exact absurd (isMinOn_iff.1 hmin k ⟨hk, hkU⟩) (not_le.2 hlt)
  · refine ⟨1, one_pos, fun k hk _ => ?_⟩
    by_contra hkU
    exact hne ⟨k, hk, hkU⟩

variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]

theorem isOpen_setOf_surjective_trivialThickening [Fact TrivialThickeningPreservesAdmissibility] [Fact OrbitDirectionsEquivariant] (𝒢 : ParametrizedGaugeSystem X Y L L' G) (hV : 𝒢.IsAdmissible) {N : ℕ}
    (σ : Fin N → ℝ → X → Y) (O : Set (ℝ × X)) (hO : 𝒢.IsOpenInvariant O) (hOΩ : O ⊆ 𝒢.domain)
    (hP : ∀ i, 𝒢.IsEquivariantPerturbation O (σ i)) (ε : ℝ) :
    IsOpen {w : ℝ × (X × RealCoordinateSpace N) | w ∈ (𝒢.trivialThickening σ O ε).domain ∧
      Function.Surjective ((𝒢.trivialThickening σ O ε).linearizedEquation w.1 w.2)} := by
  have hV' : (𝒢.trivialThickening σ O ε).IsAdmissible :=
    (((Fact.out : TrivialThickeningPreservesAdmissibility) X Y L L' G 𝒢 N σ O ε hO hOΩ hP).2 hV).1
  have hT := ((Fact.out : OrbitDirectionsEquivariant) (X × RealCoordinateSpace N) Y L L' G (𝒢.trivialThickening σ O ε) hV').2.2.2.1
  have hD : ContinuousOn (fun w : ℝ × (X × RealCoordinateSpace N) => (𝒢.trivialThickening σ O ε).linearizedEquation w.1 w.2)
      (𝒢.trivialThickening σ O ε).domain := by
    refine ((continuousOn_const (c := ContinuousLinearMap.fst ℝ Y L')).clm_comp hT).congr
      fun w _ => ?_
    simp [ParametrizedGaugeSystem.deformationOperator]
  have hop : IsOpen {S : (X × RealCoordinateSpace N) →L[ℝ] Y | Function.Surjective S} :=
    isOpen_iff_mem_nhds.2 fun S hS => eventually_surjective_nhds S hS
  exact hD.isOpen_inter_preimage hV'.isOpen_domain hop

theorem surjective_linearizedEquation_trivialThickening_zero (𝒢 : ParametrizedGaugeSystem X Y L L' G) (hV : 𝒢.IsAdmissible) {N : ℕ} (σ : Fin N → ℝ → X → Y)
    (O : Set (ℝ × X)) (hO : 𝒢.IsOpenInvariant O) (hOΩ : O ⊆ 𝒢.domain) (hP : ∀ i, 𝒢.IsEquivariantPerturbation O (σ i)) (ε t : ℝ) (x : X)
    (hx : (t, x) ∈ O)
    (hspan : ∀ y, ∃ (v : X) (l : RealCoordinateSpace N), 𝒢.linearizedEquation t x v - ∑ i, l i • σ i t x = y) :
    Function.Surjective ((𝒢.trivialThickening σ O ε).linearizedEquation t (x, 0)) := by
  intro y
  obtain ⟨v, μ, hv⟩ := hspan y
  refine ⟨(v, μ), ?_⟩
  rw [trivialThickening_linearizedEquation_zero 𝒢 σ O ε t x (differentiableAt_fieldEquation_of_mem_domain 𝒢 hV (hOΩ hx)) (fun i => differentiableAt_of_isEquivariantPerturbation 𝒢 hO (hP i) hx)]
  exact hv

end ThickeningGenericity
end MonopoleEquations
