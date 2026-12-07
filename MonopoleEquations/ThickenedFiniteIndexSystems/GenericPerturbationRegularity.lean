import MonopoleEquations.ThickenedFiniteIndexSystems.SurjectiveThickeningOpenness
import MonopoleEquations.ThickenedFiniteIndexSystems.RegularValueCompactZeroSet
import MonopoleEquations.ThickenedFiniteIndexSystems.EquivariantKernelSection
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace ThickeningGenericity
open ParametrizedGaugeSystem RegularPerturbationExistence SurjectiveThickeningExistence

variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]

theorem exists_regular_small_perturbation_of_spanning [Fact TrivialThickeningZeroSetCompactModGauge] [Fact TrivialThickeningPreservesAdmissibility] [Fact OperationsPreserveAdmissibility] [Fact BasisSignWellDefined] [Fact HasLiftedCharts]
    [Fact OrbitMapOpenSeparated] [Fact OrbitDirectionsEquivariant] (𝒢 : ParametrizedGaugeSystem X Y L L' G) (hVal : 𝒢.IsAdmissible)
    (R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0) (hR : 𝒢.InvariantOrientation 0 R) (a : ℝ) (M : ℕ) (σ : Fin M → ℝ → X → Y)
    (O : Set (ℝ × X)) (hcpt : IsCompact (𝒢.orbitZeroSetOn {a})) (hO : 𝒢.IsOpenInvariant O) (hOΩ : O ⊆ 𝒢.domain)
    (hZO : 𝒢.zeroSetOn {a} ⊆ O) (hP : ∀ i, 𝒢.IsEquivariantPerturbation O (σ i))
    (hspan : ∀ x, (a, x) ∈ 𝒢.zeroSet → ∀ y, ∃ (v : X) (l : RealCoordinateSpace M), 𝒢.linearizedEquation a x v - ∑ i, l i • σ i a x = y) :
    ∃ (O' : Set X) (ε₀ : ℝ) (C : Set (X × RealCoordinateSpace M)), IsOpen O' ∧ (∀ x g, x ∈ O' → 𝒢.action a g x ∈ O') ∧
      (∀ x ∈ O', (a, x) ∈ O) ∧ (∀ x, (a, x) ∈ 𝒢.zeroSet → x ∈ O') ∧ 0 < ε₀ ∧ IsCompact C ∧
      (∀ w ∈ C, w.1 ∈ O' ∧ 𝒢.fieldEquation a w.1 = ∑ i, w.2 i • σ i a w.1) ∧
      (∀ x ∈ O', ∀ l : RealCoordinateSpace M, ‖l‖ ≤ ε₀ → 𝒢.fieldEquation a x = ∑ i, l i • σ i a x → ∃ g, (𝒢.action a g x, l) ∈ C) ∧
      ∀ ε > 0, ∃ l : RealCoordinateSpace M, ‖l‖ < ε ∧
        IsCompact ((𝒢.linearPerturbationAt a (fun x => -∑ i, l i • σ i a x) O').orbitZeroSetOn (Icc 0 1)) ∧
        (𝒢.linearPerturbationAt a (fun x => -∑ i, l i • σ i a x) O').IsRegularAt 1 := by
  have hWV : 𝒢.IsWeaklyAdmissible := ((Fact.out : OperationsPreserveAdmissibility) X Y L L' G 𝒢 hVal).1
  obtain ⟨O1, ε, hε, hO1, hO1O, hZO1, hK⟩ :=
    (Fact.out : TrivialThickeningZeroSetCompactModGauge) X Y L L' G 𝒢 hWV {a} M σ O isCompact_singleton hcpt hO hOΩ hZO hP
  have hO1Ω : O1 ⊆ 𝒢.domain := hO1O.trans hOΩ
  have hP1 : ∀ i, 𝒢.IsEquivariantPerturbation O1 (σ i) := fun i => isEquivariantPerturbation_mono (hP i) hO1O
  have hTV := (Fact.out : TrivialThickeningPreservesAdmissibility) X Y L L' G 𝒢 M σ O1 ε hO1 hO1Ω hP1
  have h𝒯V : (𝒢.trivialThickening σ O1 ε).IsAdmissible := (hTV.2 hVal).1
  have h𝒯O : (𝒢.trivialThickening σ O1 ε).InvariantOrientation M (trivialThickeningOrientation R M) := ((hTV.2 hVal).2.2 R hR).1
  obtain ⟨K, hKc, hKsub, hKcov⟩ := hK (ε / 2) (by linarith)
  have hUo := isOpen_setOf_surjective_trivialThickening 𝒢 hVal σ O1 hO1 hO1Ω hP1 ε
  have h0 : ∀ k ∈ K, ‖k.2.2‖ = 0 → k ∈ {w : ℝ × (X × RealCoordinateSpace M) | w ∈ (𝒢.trivialThickening σ O1 ε).domain ∧
      Function.Surjective ((𝒢.trivialThickening σ O1 ε).linearizedEquation w.1 w.2)} := by
    rintro ⟨t, x, l⟩ hk hk0
    have hl : l = 0 := norm_eq_zero.1 hk0
    subst hl
    obtain ⟨⟨hkZ, hka⟩, -⟩ := hKsub hk
    have hta : t = a := hka
    subst hta
    have hxO1 : (t, x) ∈ O1 := hkZ.1.1
    have hF : 𝒢.fieldEquation t x = 0 := by
      have h2 := hkZ.2
      simpa [ParametrizedGaugeSystem.trivialThickening] using h2
    exact ⟨hkZ.1, surjective_linearizedEquation_trivialThickening_zero 𝒢 hVal σ O1 hO1 hO1Ω hP1 ε t x hxO1 (hspan x ⟨hO1Ω hxO1, hF⟩)⟩
  obtain ⟨ε0, hε0, hε0U⟩ := exists_pos_lt_imp_mem_of_isCompact K _ (fun k : ℝ × X × RealCoordinateSpace M => ‖k.2.2‖) hKc hUo (by fun_prop)
    (fun _ => norm_nonneg _) h0
  set δ := min (ε0 / 2) (ε / 4) with hδdef
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have hδε0 : δ < ε0 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδε2 : δ ≤ ε / 2 := (min_le_right _ _).trans (by linarith)
  have hδε : δ < ε := by linarith
  have hsurjT : ∀ z ∈ (𝒢.trivialThickening σ O1 ε).zeroSet, z.1 = a → ‖z.2.2‖ ≤ δ →
      Function.Surjective ((𝒢.trivialThickening σ O1 ε).linearizedEquation z.1 z.2) := by
    intro z hz hza hn
    obtain ⟨g, hg⟩ := hKcov z ⟨hz, hza⟩ (hn.trans hδε2)
    have hU := hε0U _ hg (lt_of_le_of_lt hn hδε0)
    exact surjective_linearizedEquation_of_surjective_at_action (𝒢.trivialThickening σ O1 ε) h𝒯V hz.1 g hU.2
  set K' := K ∩ {k : ℝ × X × RealCoordinateSpace M | ‖k.2.2‖ ≤ δ} with hK'def
  have hK'c : IsCompact K' := hKc.inter_right (isClosed_le (by fun_prop) continuous_const)
  have hK'sub : K' ⊆ {z ∈ (𝒢.trivialThickening σ O1 ε).zeroSetOn {a} | ‖z.2.2‖ ≤ δ} :=
    fun k hk => ⟨(hKsub hk.1).1, hk.2⟩
  have hK'cov : ∀ z ∈ (𝒢.trivialThickening σ O1 ε).zeroSetOn {a}, ‖z.2.2‖ ≤ δ →
      ∃ g, (z.1, 𝒢.action z.1 g z.2.1, z.2.2) ∈ K' := by
    intro z hz hn
    obtain ⟨g, hg⟩ := hKcov z hz (hn.trans hδε2)
    exact ⟨g, hg, hn⟩
  obtain ⟨ι, _, V, ψ, hch, hcov⟩ := exists_finite_liftedChart_cover (𝒢.trivialThickening σ O1 ε) h𝒯V h𝒯O K' hK'c
    (fun z hz => (hK'sub hz).1.1)
    (fun z hz => hsurjT z (hK'sub hz).1.1 (hK'sub hz).1.2 (hK'sub hz).2)
  refine ⟨{x | (a, x) ∈ O1}, δ, (fun k : ℝ × X × RealCoordinateSpace M => k.2) '' K',
    hO1.1.preimage (continuous_const.prodMk continuous_id), fun x g hx => hO1.2 a x g hx,
    fun x hx => hO1O hx, fun x hx => hZO1 ⟨hx, rfl⟩, hδ, hK'c.image continuous_snd, ?_, ?_, ?_⟩
  · rintro _ ⟨⟨t, x, l⟩, hk, rfl⟩
    obtain ⟨⟨hkZ, hka⟩, -⟩ := hK'sub hk
    have hta : t = a := hka
    subst hta
    refine ⟨hkZ.1.1, ?_⟩
    have h2 : 𝒢.fieldEquation t x - ∑ i, l i • σ i t x = 0 := hkZ.2
    exact sub_eq_zero.1 h2
  · intro x hx l hl hF
    have hz : (a, x, l) ∈ (𝒢.trivialThickening σ O1 ε).zeroSetOn {a} := by
      refine ⟨⟨⟨hx, by show ‖l‖ < ε; linarith⟩, ?_⟩, rfl⟩
      show 𝒢.fieldEquation a x - ∑ i, l i • σ i a x = 0
      rw [hF, sub_self]
    obtain ⟨g, hg⟩ := hK'cov _ hz hl
    exact ⟨g, _, hg, rfl⟩
  · intro ε' hε'
    obtain ⟨l, hl, hreg⟩ := exists_small_regular_value_of_finite_charts V ψ (fun j => (hch j).isOpen) (fun j => (hch j).contDiffOn) a
      (min ε' δ) (lt_min hε' hδ)
    exact ⟨l, lt_of_lt_of_le hl (min_le_left _ _),
      isCompact_and_isRegularAt_of_regular_value 𝒢 hVal σ O1 hO1 hO1Ω hP1 ε δ hδε h𝒯V a K' hK'c hK'sub hK'cov hsurjT V ψ hch hcov l
        (lt_of_lt_of_le hl (min_le_right _ _)) hreg _ (fun _ => Iff.rfl) _ rfl⟩

end ThickeningGenericity

theorem genericPerturbationRegular_holds [Fact TrivialThickeningZeroSetCompactModGauge] [Fact TrivialThickeningPreservesAdmissibility] [Fact OperationsPreserveAdmissibility] [Fact BasisSignWellDefined] [Fact HasLiftedCharts]
    [Fact OrbitMapOpenSeparated] [Fact OrbitDirectionsEquivariant] : SmallPerturbationRegularWithCompactZeros := by
  intro X Y L L' G _ _ _ _ _ _ _ _ _ _ _ _ _ 𝒢 hV R hR a M σ O hcpt hO hOΩ hZO hP hspan
  exact ThickeningGenericity.exists_regular_small_perturbation_of_spanning 𝒢 hV R hR a M σ O hcpt hO hOΩ hZO hP hspan

instance instFactDegreeGenericCount
    [Fact TrivialThickeningZeroSetCompactModGauge] [Fact TrivialThickeningPreservesAdmissibility] [Fact OperationsPreserveAdmissibility] [Fact BasisSignWellDefined] [Fact HasLiftedCharts] [Fact OrbitMapOpenSeparated]
    [Fact OrbitDirectionsEquivariant] : Fact SmallPerturbationRegularWithCompactZeros := ⟨genericPerturbationRegular_holds⟩

end MonopoleEquations
