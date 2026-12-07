import MonopoleEquations.ThickenedFiniteIndexSystems.TrivialThickeningSaturation
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace ThickeningZeroSetCompactness
open ParametrizedGaugeSystem

theorem exists_isCompact_lift_small_zeroSetOn_trivialThickening (X Y L L' G : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
    [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]
    (𝒢 : ParametrizedGaugeSystem X Y L L' G) (hTV : TrivialThickeningPreservesAdmissibility) (hLP : LocallyProperModGauge) (hCU : OrbitZeroSetCompactIffCompactLift) (hW : 𝒢.IsWeaklyAdmissible)
    (S : Set ℝ) (N : ℕ) (σ : Fin N → ℝ → X → Y) (O₀ : Set (ℝ × X))
    (hS : IsCompact S) (hZq : IsCompact (𝒢.orbitZeroSetOn S)) (hO₀ : 𝒢.IsOpenInvariant O₀) (hO₀Ω : O₀ ⊆ 𝒢.domain)
    (hZO : 𝒢.zeroSetOn S ⊆ O₀) (hσ : ∀ i, 𝒢.IsEquivariantPerturbation O₀ (σ i)) :
    ∃ (O : Set (ℝ × X)) (ε : ℝ), 0 < ε ∧ 𝒢.IsOpenInvariant O ∧ O ⊆ O₀ ∧ 𝒢.zeroSetOn S ⊆ O ∧ ∀ ε' < ε,
      ∃ K : Set (ℝ × X × RealCoordinateSpace N), IsCompact K ∧ K ⊆ {z ∈ (𝒢.trivialThickening σ O ε).zeroSetOn S | ‖z.2.2‖ ≤ ε'} ∧
        ∀ z ∈ (𝒢.trivialThickening σ O ε).zeroSetOn S, ‖z.2.2‖ ≤ ε' → ∃ g, (z.1, 𝒢.action z.1 g z.2.1, z.2.2) ∈ K := by
  set 𝒯 := 𝒢.trivialThickening σ O₀ 1 with h𝒯
  have hTW : 𝒯.IsWeaklyAdmissible := (hTV X Y L L' G 𝒢 N σ O₀ 1 hO₀ hO₀Ω hσ).1 hW
  obtain ⟨K0, hK0c, hK0Z, hK0rep⟩ := (hCU X Y L L' G 𝒢 hW S hS).1.1 hZq
  have hloc : ∀ j : K0, ∃ (Nj Cj : Set (ℝ × X × RealCoordinateSpace N)) (δ : ℝ), 0 < δ ∧
      Metric.ball ((j.1.1, j.1.2, 0) : ℝ × X × RealCoordinateSpace N) δ ⊆ Nj ∧ IsClosed Cj ∧ Cj ⊆ 𝒯.domain ∧
      (∀ z ∈ Nj, ∃ g, (z.1, 𝒯.action z.1 g z.2) ∈ Cj) ∧
      (∀ (z : ℕ → ℝ × X × RealCoordinateSpace N) (y : Y), (∀ n, z n ∈ Cj) →
        Tendsto (fun n => 𝒯.fieldEquation (z n).1 (z n).2) atTop (𝓝 y) →
        ∃ (φ : ℕ → ℕ) (z' : ℝ × X × RealCoordinateSpace N), StrictMono φ ∧ Tendsto (z ∘ φ) atTop (𝓝 z')) := by
    intro j
    have hz₀ : ((j.1.1, j.1.2, 0) : ℝ × X × RealCoordinateSpace N) ∈ 𝒯.domain := by
      rw [h𝒯, mem_trivialThickening_domain_iff]
      exact ⟨hZO (hK0Z j.2), by simp⟩
    obtain ⟨Nj, Cj, Kb, hNo, hz₀N, -, hCc, hCsub, hrep, -, hseq⟩ :=
      hLP (X × RealCoordinateSpace N) Y L L' G 𝒯 hTW _ hz₀ univ univ_mem
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 hNo _ hz₀N
    refine ⟨Nj, Cj, δ, hδ, hb, hCc, fun z hz => (hCsub hz).2, fun z hz => ?_, hseq⟩
    obtain ⟨g, hg, -⟩ := hrep z hz
    exact ⟨g, hg⟩
  choose Nf Cf δf hδ hball hCc hCsub hrep hseq using hloc
  obtain ⟨t, ht⟩ := hK0c.elim_nhds_subcover' (fun z hz => Metric.ball z (δf ⟨z, hz⟩))
    (fun z hz => Metric.ball_mem_nhds z (hδ ⟨z, hz⟩))
  set U : Set (ℝ × X) := ⋃ j ∈ t, Metric.ball (j : ℝ × X) (δf j) with hU
  have hUo : IsOpen U := isOpen_biUnion fun j _ => Metric.isOpen_ball
  set O : Set (ℝ × X) := O₀ ∩ saturation 𝒢 U with hOdef
  have hOinv : 𝒢.IsOpenInvariant O := ⟨hO₀.1.inter (isOpen_saturation 𝒢 hW hUo),
    fun t' x g h => ⟨hO₀.2 t' x g h.1, action_mem_saturation 𝒢 hW U t' x g h.2⟩⟩
  have hZOO : 𝒢.zeroSetOn S ⊆ O := by
    intro z hz
    refine ⟨hZO hz, ?_⟩
    obtain ⟨g, hg⟩ := hK0rep z hz
    exact ⟨g, ht hg⟩
  have hFc : ContinuousOn (fun z : ℝ × X × RealCoordinateSpace N => 𝒯.fieldEquation z.1 z.2) 𝒯.domain := hTW.contDiffOn_fieldEquation.continuousOn
  set Zc : K0 → Set (ℝ × X × RealCoordinateSpace N) := fun j =>
    Cf j ∩ (fun z : ℝ × X × RealCoordinateSpace N => 𝒯.fieldEquation z.1 z.2) ⁻¹' {0} ∩ Prod.fst ⁻¹' S
  have hZcl : ∀ j, IsClosed (Zc j) := fun j =>
    ((hFc.mono (hCsub j)).preimage_isClosed_of_isClosed (hCc j) isClosed_singleton).inter
      (hS.isClosed.preimage continuous_fst)
  have hp : Continuous fun z : ℝ × X × RealCoordinateSpace N => (z.1, z.2.1) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hεj : ∀ j : K0, ∃ e > 0, ∀ z ∈ Zc j, ‖z.2.2‖ < e → (z.1, z.2.1) ∈ O := by
    intro j
    by_contra hne
    push Not at hne
    choose zs hzs hzl hzO using fun n : ℕ => hne (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
    obtain ⟨φ, z', hφ, hlim⟩ := hseq j zs 0 (fun n => (hzs n).1.1)
      (tendsto_const_nhds.congr fun n => ((hzs n).1.2 : _ = _).symm)
    have hz' : z' ∈ Zc j := (hZcl j).mem_of_tendsto hlim (Eventually.of_forall fun n => hzs (φ n))
    have hn1 : Tendsto (fun n => ‖(zs (φ n)).2.2‖) atTop (𝓝 ‖z'.2.2‖) :=
      ((continuous_norm.comp (continuous_snd.comp continuous_snd)).tendsto z').comp hlim
    have hn0 : Tendsto (fun n => ‖(zs (φ n)).2.2‖) atTop (𝓝 0) :=
      squeeze_zero (fun n => norm_nonneg _) (fun n => (hzl (φ n)).le)
        ((tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ.tendsto_atTop)
    have hl0 : z'.2.2 = 0 := norm_eq_zero.1 (tendsto_nhds_unique hn1 hn0)
    have hzZ : (z'.1, z'.2.1) ∈ 𝒢.zeroSetOn S := by
      have hΩ := (mem_trivialThickening_domain_iff 𝒢 σ O₀ 1 z').1 (hCsub j hz'.1.1)
      have hF : 𝒯.fieldEquation z'.1 z'.2 = 0 := hz'.1.2
      rw [h𝒯, trivialThickening_fieldEquation, hl0] at hF
      simp at hF
      exact ⟨⟨hO₀Ω hΩ.1, hF⟩, hz'.2⟩
    obtain ⟨n, hn⟩ := (((hp.tendsto z').comp hlim).eventually (hOinv.1.mem_nhds (hZOO hzZ))).exists
    exact hzO (φ n) hn
  choose εf hεf hεO using hεj
  obtain ⟨ε, hε, hε1, hεle⟩ := exists_pos_le_one_forall_le t (fun j => min (δf j) (εf j))
    (fun j _ => lt_min (hδ j) (hεf j))
  refine ⟨O, ε, hε, hOinv, inter_subset_left, hZOO, fun ε' hε' => ?_⟩
  refine ⟨⋃ j ∈ t, Zc j ∩ {z | ‖z.2.2‖ ≤ ε'}, ?_, ?_, ?_⟩
  · refine t.isCompact_biUnion fun j _ => ?_
    have hcl : IsClosed (Zc j ∩ {z : ℝ × X × RealCoordinateSpace N | ‖z.2.2‖ ≤ ε'}) :=
      (hZcl j).inter (isClosed_le (continuous_norm.comp (continuous_snd.comp continuous_snd))
        continuous_const)
    refine IsSeqCompact.isCompact ?_
    intro zs hzs
    obtain ⟨φ, z', hφ, hlim⟩ := hseq j zs 0 (fun n => (hzs n).1.1.1)
      (tendsto_const_nhds.congr fun n => ((hzs n).1.1.2 : _ = _).symm)
    exact ⟨z', hcl.mem_of_tendsto hlim (Eventually.of_forall fun n => hzs (φ n)), φ, hφ, hlim⟩
  · intro z hz
    obtain ⟨j, hj, hzj, hzl⟩ := mem_iUnion₂.1 hz
    have hlt : ‖z.2.2‖ < ε := lt_of_le_of_lt hzl hε'
    refine ⟨(mem_trivialThickening_zeroSetOn_iff 𝒢 σ O ε S z).2 ⟨⟨hεO j z hzj
      (lt_of_lt_of_le hlt ((hεle j hj).trans (min_le_right _ _))), hlt⟩, hzj.1.2, hzj.2⟩, hzl⟩
  · intro z hz hzl
    obtain ⟨⟨hzO, hzε⟩, hF, hS'⟩ := (mem_trivialThickening_zeroSetOn_iff 𝒢 σ O ε S z).1 hz
    obtain ⟨g, hgU⟩ := hzO.2
    obtain ⟨j, hj, hjb⟩ := mem_iUnion₂.1 hgU
    have hb := mk_mem_ball_zero_of_mem_ball_of_norm_lt (l := z.2.2) hjb
      (lt_of_lt_of_le hzε ((hεle j hj).trans (min_le_left _ _)))
    obtain ⟨h, hh⟩ := hrep j _ (hball j hb)
    refine ⟨h * g, mem_iUnion₂.2 ⟨j, hj, ⟨⟨?_, ?_⟩, hS'⟩, hzl⟩⟩
    · rw [hW.action_mul]; exact hh
    · have hΩ : z ∈ 𝒯.domain := (mem_trivialThickening_domain_iff 𝒢 σ O₀ 1 z).2 ⟨hzO.1, lt_of_lt_of_le hzε hε1⟩
      have he := hTW.fieldEquation_action z.1 z.2 (h * g) hΩ
      have hF' : 𝒯.fieldEquation z.1 z.2 = 0 := hF
      rw [hF', map_zero] at he
      exact he

end ThickeningZeroSetCompactness

theorem trivialThickeningZeroSetCompactModGauge_of_locallyProper [Fact TrivialThickeningPreservesAdmissibility] [Fact LocallyProperModGauge] [Fact OrbitZeroSetCompactIffCompactLift] : TrivialThickeningZeroSetCompactModGauge := by
  intro X Y L L' G _ _ _ _ _ _ _ _ _ _ _ _ _ 𝒢 hW S N σ O₀ hS hZq hO₀ hO₀Ω hZO hσ
  exact ThickeningZeroSetCompactness.exists_isCompact_lift_small_zeroSetOn_trivialThickening X Y L L' G 𝒢 (Fact.out : TrivialThickeningPreservesAdmissibility) (Fact.out : LocallyProperModGauge) (Fact.out : OrbitZeroSetCompactIffCompactLift)
    hW S N σ O₀ hS hZq hO₀ hO₀Ω hZO hσ

instance instFactTrivialThickeningZeroSetCompactModGauge [Fact TrivialThickeningPreservesAdmissibility] [Fact LocallyProperModGauge]
    [Fact OrbitZeroSetCompactIffCompactLift] : Fact TrivialThickeningZeroSetCompactModGauge := ⟨trivialThickeningZeroSetCompactModGauge_of_locallyProper⟩

end MonopoleEquations
