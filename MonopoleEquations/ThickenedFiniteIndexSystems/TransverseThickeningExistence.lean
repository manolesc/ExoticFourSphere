import MonopoleEquations.ThickenedFiniteIndexSystems.SurjectiveThickeningNearZeroSet
open scoped Topology ContDiff
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace SurjectiveThickeningExistence
open ParametrizedGaugeSystem

variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup L'] [NormedSpace ℝ L']
  [Group G]

theorem mem_trivialThickening_zeroSetOn_congr_radius (𝒢 : ParametrizedGaugeSystem X Y L L' G) {N : ℕ} (σ : Fin N → ℝ → X → Y) (O : Set (ℝ × X)) (S : Set ℝ)
    {e₁ e₂ ε' : ℝ} (z : ℝ × X × RealCoordinateSpace N) (hz : ‖z.2.2‖ ≤ ε') (h₁ : ε' < e₁) (h₂ : ε' < e₂) :
    z ∈ (𝒢.trivialThickening σ O e₁).zeroSetOn S ↔ z ∈ (𝒢.trivialThickening σ O e₂).zeroSetOn S := by
  simp only [ParametrizedGaugeSystem.zeroSetOn, ParametrizedGaugeSystem.zeroSet, Set.mem_ofPred_eq]
  constructor <;> rintro ⟨⟨⟨h1, -⟩, h2⟩, h3⟩ <;> exact ⟨⟨⟨h1, by linarith⟩, h2⟩, h3⟩

end SurjectiveThickeningExistence
open SurjectiveThickeningExistence

theorem existsTransverseTrivialThickening_of_cutoffPerturbation [Fact ExistsEquivariantCutoffPerturbation] [Fact TrivialThickeningPreservesAdmissibility] [Fact TrivialThickeningZeroSetCompactModGauge] [Fact OrbitZeroSetCompactIffCompactLift] [Fact OperationsPreserveAdmissibility]
    [Fact OrbitDirectionsEquivariant] : ExistsTransverseTrivialThickening := by
  intro X Y L L' G _ _ _ _ _ _ _ _ _ _ _ _ _ 𝒢 hV hA S W hS hZq hW
  obtain ⟨N, σ, O₀, ε₀, hN, hε₀, hO₀, hO₀Ω, hZO₀, hP₀, hsupp, hsurj⟩ :=
    exists_trivialThickening_surjective_near_zeroSetOn 𝒢 hV hA S W hS hZq hW
  have hWV : 𝒢.IsWeaklyAdmissible := ((Fact.out : OperationsPreserveAdmissibility) X Y L L' G 𝒢 hV).1
  obtain ⟨O, ε, hε, hO, hOO₀, hZO, hK⟩ :=
    (Fact.out : TrivialThickeningZeroSetCompactModGauge) X Y L L' G 𝒢 hWV S N σ O₀ hS hZq hO₀ hO₀Ω hZO₀ hP₀
  refine ⟨N, σ, O, min ε ε₀, hN, lt_min hε hε₀, hO, hOO₀.trans hO₀Ω, hZO,
    fun i => isEquivariantPerturbation_mono (hP₀ i) hOO₀, fun i z hz => hsupp i z (hOO₀ hz), ?_, ?_⟩
  · rintro ⟨t, x, l⟩ ⟨hx, hl⟩
    exact hsurj (t, x) (hOO₀ hx) l (lt_of_lt_of_le hl (min_le_right _ _))
  · intro ε' hε'
    have hε'' : ε' < ε := lt_of_lt_of_le hε' (min_le_left _ _)
    obtain ⟨K, hKc, hKsub, hKcov⟩ := hK ε' hε''
    refine ⟨K, hKc, fun z hz => ?_, fun z hz hl => hKcov z ((mem_trivialThickening_zeroSetOn_congr_radius 𝒢 σ O S z hl hε' hε'').1 hz) hl⟩
    obtain ⟨h1, h2⟩ := hKsub hz
    exact ⟨(mem_trivialThickening_zeroSetOn_congr_radius 𝒢 σ O S z h2 hε'' hε').1 h1, h2⟩

instance instFactExistsTransverseTrivialThickening
    [Fact ExistsEquivariantCutoffPerturbation] [Fact TrivialThickeningPreservesAdmissibility] [Fact TrivialThickeningZeroSetCompactModGauge] [Fact OrbitZeroSetCompactIffCompactLift] [Fact OperationsPreserveAdmissibility] [Fact OrbitDirectionsEquivariant] :
    Fact ExistsTransverseTrivialThickening := ⟨existsTransverseTrivialThickening_of_cutoffPerturbation⟩

end MonopoleEquations
