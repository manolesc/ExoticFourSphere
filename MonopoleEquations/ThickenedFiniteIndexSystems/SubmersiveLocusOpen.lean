import MonopoleEquations.ThickenedFiniteIndexSystems.SubmersiveLocusSpanning
open scoped Topology ContDiff
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace SurjectiveThickeningExistence
open ParametrizedGaugeSystem

variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]

theorem isOpen_submersiveLocus_and_action_mem [Fact TrivialThickeningPreservesAdmissibility] [Fact OrbitDirectionsEquivariant] (𝒢 : ParametrizedGaugeSystem X Y L L' G) (hV : 𝒢.IsAdmissible) {N : ℕ}
    (σ : Fin N → ℝ → X → Y) (O : Set (ℝ × X)) (hO : 𝒢.IsOpenInvariant O) (hOΩ : O ⊆ 𝒢.domain)
    (hP : ∀ i, 𝒢.IsEquivariantPerturbation O (σ i)) : IsOpen (submersiveLocus 𝒢 σ O) ∧
      ∀ w ∈ submersiveLocus 𝒢 σ O, ∀ g, (w.1, (𝒢.action w.1 g w.2.1, w.2.2)) ∈ submersiveLocus 𝒢 σ O := by
  have hV' : (𝒢.trivialThickening σ O 1).IsAdmissible :=
    (((Fact.out : TrivialThickeningPreservesAdmissibility) X Y L L' G 𝒢 N σ O 1 hO hOΩ hP).2 hV).1
  have hT := ((Fact.out : OrbitDirectionsEquivariant) (X × RealCoordinateSpace N) Y L L' G (𝒢.trivialThickening σ O 1) hV').2.2.2.1
  constructor
  · have hD : ContinuousOn (fun w : ℝ × (X × RealCoordinateSpace N) => (𝒢.trivialThickening σ O 1).linearizedEquation w.1 w.2)
        (𝒢.trivialThickening σ O 1).domain := by
      refine ((continuousOn_const (c := ContinuousLinearMap.fst ℝ Y L')).clm_comp hT).congr
        fun w _ => ?_
      simp [ParametrizedGaugeSystem.deformationOperator]
    have hop : IsOpen {S : (X × RealCoordinateSpace N) →L[ℝ] Y | Function.Surjective S} :=
      isOpen_iff_mem_nhds.2 fun S hS => eventually_surjective_nhds S hS
    exact hD.isOpen_inter_preimage hV'.isOpen_domain hop
  · rintro w ⟨hw, hs⟩ g
    exact ⟨hV'.act_mem_domain w.1 w.2 g hw, surjective_linearizedEquation_action_of_surjective (𝒢.trivialThickening σ O 1) hV' hw g hs⟩

theorem differentiableAt_fieldEquation_of_mem_domain (𝒢 : ParametrizedGaugeSystem X Y L L' G) (hV : 𝒢.IsAdmissible) {t : ℝ} {x : X} (h : (t, x) ∈ 𝒢.domain) :
    DifferentiableAt ℝ (𝒢.fieldEquation t) x :=
  differentiableAt_slice_of_contDiffOn hV.isOpen_domain hV.contDiffOn_equation h

theorem differentiableAt_of_isEquivariantPerturbation (𝒢 : ParametrizedGaugeSystem X Y L L' G) {O : Set (ℝ × X)} {σ : ℝ → X → Y} (hO : 𝒢.IsOpenInvariant O)
    (hP : 𝒢.IsEquivariantPerturbation O σ) {t : ℝ} {x : X} (h : (t, x) ∈ O) : DifferentiableAt ℝ (σ t) x :=
  differentiableAt_slice_of_contDiffOn hO.1 hP.contDiffOn h

end SurjectiveThickeningExistence
end MonopoleEquations
