import MonopoleEquations.WeightedAnalysis.RegularityAtRegularValues
open scoped Topology ContDiff
open Filter Set MeasureTheory
noncomputable section
namespace MonopoleEquations
open ParametrizedGaugeSystem

namespace GenericRegularity
variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]

theorem ae_isRegularAt_withFieldEquation_sub_sum [Fact TrivialThickeningPreservesAdmissibility] [Fact OrbitDirectionsEquivariant] [Fact OperationsPreserveAdmissibility] [Fact OrbitMapOpenSeparated] [Fact BasisSignWellDefined] [Fact HasLiftedCharts]
    (𝒢 : ParametrizedGaugeSystem X Y L L' G) (R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0) (hR : 𝒢.IsOrientedIndexZero R)
    (hsc : SecondCountableTopology X) (t ε : ℝ) (n : ℕ) (σ : Fin n → ℝ → X → Y) (O : Set (ℝ × X))
    (hO : 𝒢.IsOpenInvariant O) (hOΩ : O ⊆ 𝒢.domain) (hP : ∀ j, 𝒢.IsEquivariantPerturbation O (σ j)) (hε : 0 < ε)
    (hseq : ∀ (x : ℕ → X) (l : ℕ → RealCoordinateSpace n) (l₀ : RealCoordinateSpace n), (∀ i, (t, x i) ∈ O ∧ ‖l i‖ < ε ∧
      𝒢.fieldEquation t (x i) = ∑ j, l i j • σ j t (x i)) → Tendsto l atTop (𝓝 l₀) → ‖l₀‖ < ε →
      ∃ (φ : ℕ → ℕ) (g : ℕ → G) (x₀ : X), StrictMono φ ∧ (t, x₀) ∈ O ∧
        Tendsto (fun i => 𝒢.action t (g i) (x (φ i))) atTop (𝓝 x₀))
    (hspan : ∀ x, (t, x) ∈ O → 𝒢.fieldEquation t x = 0 → ∀ y, ∃ (v : X) (c : RealCoordinateSpace n),
      y = 𝒢.linearizedEquation t x v + ∑ j, c j • σ j t x) :
    ∃ ε' > 0, ∀ᵐ l : RealCoordinateSpace n, ‖l‖ < ε' →
      (𝒢.withFieldEquation (fun t x => 𝒢.fieldEquation t x - ∑ j, l j • σ j t x) O).IsRegularAt t := by
  have hV := hR.isAdmissible
  have hTV := (Fact.out : TrivialThickeningPreservesAdmissibility) X Y L L' G 𝒢 n σ O ε hO hOΩ hP
  have h𝒯V : (𝒢.trivialThickening σ O ε).IsAdmissible := (hTV.2 hV).1
  have h𝒯O : (𝒢.trivialThickening σ O ε).InvariantOrientation n (trivialThickeningOrientation R n) := ((hTV.2 hV).2.2 R hR.invariantOrientation).1
  obtain ⟨ε₁, hε₁, hε₁ε, hsurj⟩ := exists_surjective_trivialThickening_linearized 𝒢 σ hV hO hOΩ hP t ε hε hseq hspan
  have : SecondCountableTopology (ℝ × (X × RealCoordinateSpace n)) := inferInstance
  obtain ⟨ι, hι, V, ψ, hch, hcov⟩ := exists_countable_isLiftedChart_cover (𝒢.trivialThickening σ O ε) h𝒯V h𝒯O
    {z | z ∈ (𝒢.trivialThickening σ O ε).zeroSet ∧ z.1 = t ∧ ‖z.2.2‖ < ε₁} (fun z hz => hz.1)
    (fun z hz => by
      obtain ⟨hz1, hz2, hz3⟩ := hz
      rcases z with ⟨t', x, l⟩
      have hz2' : t' = t := hz2
      subst hz2'
      exact hsurj x l hz1.1.1 hz3 (sub_eq_zero.1 hz1.2))
  have hnull := volume_image_fibre_critical_eq_zero V ψ (fun j => (hch j).isOpen) (fun j => (hch j).contDiffOn) t
  refine ⟨ε₁, hε₁, ae_iff.2 (measure_mono_null ?_ hnull)⟩
  intro l hl
  by_contra hnot
  exact hl fun hlt => isRegularAt_of_not_mem_criticalValues 𝒢 σ hV hO hOΩ hP t ε ε₁ hε₁ε hseq hsurj V ψ hch
    (fun z hz hzt hzn => hcov z ⟨hz, hzt, hzn⟩) l hlt hnot
end GenericRegularity

theorem genericPerturbation_regular [Fact TrivialThickeningPreservesAdmissibility] [Fact OrbitDirectionsEquivariant] [Fact OperationsPreserveAdmissibility] [Fact OrbitMapOpenSeparated] [Fact BasisSignWellDefined]
    [Fact HasLiftedCharts] : AeSmallPerturbationRegular := by
  intro X Y L L' G _ _ _ _ _ _ _ _ _ _ _ _ _ 𝒢 R hR hsc t ε n σ O hO hOΩ hP hε hseq hspan
  exact GenericRegularity.ae_isRegularAt_withFieldEquation_sub_sum 𝒢 R hR hsc t ε n σ O hO hOΩ hP hε hseq hspan

instance instFactGenericRegularity
    [Fact TrivialThickeningPreservesAdmissibility] [Fact OrbitDirectionsEquivariant] [Fact OperationsPreserveAdmissibility] [Fact OrbitMapOpenSeparated] [Fact BasisSignWellDefined] [Fact HasLiftedCharts] :
    Fact AeSmallPerturbationRegular := ⟨genericPerturbation_regular⟩

end MonopoleEquations
