import MonopoleEquations.WeightedAnalysis.AlgebraicWellPosedness
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace PerturbedZeroCompactness
variable {SX SY SL SW SA ST : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SW] [Module ℝ SW] [AddCommGroup SA] [Module ℝ SA]
  [AddCommGroup ST] [Module ℝ ST] {𝒮 : ScaledGaugeSliceSystem SX SY SL SW SA ST}

lemma isPerturbedZero_gaugeAct (hV : 𝒮.IsWellPosed) {n : ℕ} {N : Fin n → ℝ → SX → SY}
    {DN : Fin n → ℝ → SX → SX →ₗ[ℝ] SY} {O : Set SX}
    (hN : ∀ j, 𝒮.IsEquivariantPerturbation (N j) (DN j)) (hO : 𝒮.IsInvariantOpenDomain O) {t : ℝ} {l : RealCoordinateSpace n} {u : SX}
    (hu : 𝒮.IsPerturbedZero N O t l u) {g : SA} (hg : g ∈ 𝒮.gaugeGroup) : 𝒮.IsPerturbedZero N O t l (𝒮.gaugeAct t g u) := by
  refine ⟨hO.gaugeAct_mem t g hg u hu.1, ?_⟩
  rw [hV.equation_act t g hg u, hu.2, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, (hN j).map_gaugeAct t g hg u]

lemma exists_tendsto_toCompletedLevel_of_levelNorm_le (hE : ContinuousExtensionProperties) (hI : InclusionProperties) {S : Type} [AddCommGroup S] [Module ℝ S]
    (σ : InnerProductScale S) (hg : σ.IsAdmissible) (v : ℕ → S) (C : ℕ → ℝ) (hC : ∀ i k, σ.levelNorm k (v i) ≤ C k) (k : ℕ) :
    ∃ (ψ : ℕ → ℕ) (u₀ : S), StrictMono ψ ∧
      Tendsto (fun i => σ.toCompletedLevel k (v (ψ i))) atTop (𝓝 (σ.toCompletedLevel k u₀)) := by
  obtain ⟨ψ, hψ, hc⟩ := hg.hasCompactEmbedding k v (C (k + 1)) (fun i => hC i (k + 1))
  have hcs : CauchySeq (fun i => σ.toCompletedLevel k (v (ψ i))) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨M, hM⟩ := hc ε hε
    refine ⟨M, fun m hm n hn => ?_⟩
    rw [dist_eq_norm, ← map_sub, (hE S σ S σ k k).1]
    exact hM m hm n hn
  obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hcs
  have hex : ∀ m, k ≤ m → ∃ y : σ.CompletedLevel m, σ.inclusion m k y = x₀ := by
    intro m hm
    have hcl := (hI S σ).2.2.2 m k (C m) hm
    have hmem : x₀ ∈ σ.inclusion m k '' Metric.closedBall 0 (C m) := by
      refine hcl.mem_of_tendsto hx₀ (Eventually.of_forall fun i => ?_)
      refine ⟨σ.toCompletedLevel m (v (ψ i)), ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right, (hE S σ S σ m m).1]
        exact hC _ m
      · exact ((hE S σ S σ m k).2.2.2.2.2.1 hm).1 _
    obtain ⟨y, -, hy⟩ := hmem
    exact ⟨y, hy⟩
  obtain ⟨s, hs⟩ := (hI S σ).2.2.1 hg.hasInjectiveInclusion hg.isCompleteAllLevels k x₀ hex
  exact ⟨ψ, s, hψ, hs ▸ hx₀⟩

end PerturbedZeroCompactness
open PerturbedZeroCompactness

theorem perturbedZeroSeqCompact_holds [Fact SliceCompletionValues] [Fact SliceCompletionGlobalAxioms] [Fact PerturbationExtendsToCompletion] [Fact PerturbedZeroSmoothModGauge] [Fact ContinuousExtensionProperties]
    [Fact InclusionProperties] : PerturbedZeroSeqCompact := by
  intro SX SY SL SW SA ST _ _ _ _ _ _ _ _ _ _ _ _ 𝒮 hV J G _ 𝒢 val hR hJ n N DN O hN hO hIrr S ε hSJ hC
    t l x t₀ l₀ hx ht₀ htt hll
  have hE : ContinuousExtensionProperties := Fact.out
  have hI : InclusionProperties := Fact.out
  have hsmooth := (Fact.out : PerturbedZeroSmoothModGauge) _ _ _ _ _ _ 𝒮 hV J G 𝒢 val hR hJ n N DN O hN hO
  have hVal := (Fact.out : SliceCompletionValues) _ _ _ _ _ _ 𝒮 hV 7 le_rfl J G 𝒢 val hR
  have hPre := (Fact.out : SliceCompletionGlobalAxioms) _ _ _ _ _ _ 𝒮 hV 7 le_rfl J G 𝒢 val hR
  have hext := (Fact.out : PerturbationExtendsToCompletion) _ _ _ _ _ _ 𝒮 hV J G 𝒢 val hR hJ
  have hF := fun i => (hsmooth (l i) (t i)).2 (x i) (hx i).2.2
  choose γ u hγu hZu using hF
  have hZero : ∀ i, 𝒮.IsPerturbedZero N O (t i) (l i) (u i) := fun i =>
    (((hsmooth (l i) (t i)).1 (u i)).1 (hZu i)).2.2
  obtain ⟨φ, g, C, hφ, hg⟩ := hC.exists_subseq_gaugeAct_bounded t l u (fun i => ⟨(hx i).1, (hx i).2.1, hZero i⟩)
  set v : ℕ → SX := fun i => 𝒮.gaugeAct (t (φ i)) (g i) (u (φ i)) with hv
  have hvZ : ∀ i, 𝒮.IsPerturbedZero N O (t (φ i)) (l (φ i)) (v i) := fun i =>
    isPerturbedZero_gaugeAct hV hN hO (hZero (φ i)) (hg i).1
  obtain ⟨ψ, u₀, hψ, hlim⟩ := exists_tendsto_toCompletedLevel_of_levelNorm_le hE hI 𝒮.configScale hV.isAdmissible_config v C (fun i k => (hg i).2 k) (7 + 1)
  have hγ' : ∀ i, ∃ γ', val γ' = 𝒮.algebraScale.toCompletedLevel (7 + 2) (g i) := fun i => hVal.1 (g i) (hg i).1
  choose γ' hγ' using hγ'
  have hact : ∀ i, 𝒢.action (t (φ i)) (γ' i * γ (φ i)) (x (φ i)) = 𝒮.configScale.toCompletedLevel (7 + 1) (v i) := by
    intro i
    rw [hPre.action_mul, hγu, (hVal.2.1 _ _ (hγ' i)).2.1]
  refine ⟨φ ∘ ψ, fun i => γ' (ψ i) * γ (φ (ψ i)), 𝒮.configScale.toCompletedLevel (7 + 1) u₀, hφ.comp hψ, ?_, ?_⟩
  · rw [(hsmooth l₀ t₀).1 u₀]
    refine ⟨hSJ ht₀, hIrr t₀ u₀, ?_, ?_⟩
    · obtain ⟨δ, hδ, hmar⟩ := hC.exists_uniform_ball_subset
      obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 hlim δ hδ
      refine hmar (t (φ (ψ M))) (hx _).1 (l (φ (ψ M))) (hx _).2.1 (v (ψ M)) (hvZ _) u₀ ?_
      have h8 : 𝒮.configScale.levelNorm 8 (u₀ - v (ψ M)) =
          dist (𝒮.configScale.toCompletedLevel (7 + 1) (v (ψ M))) (𝒮.configScale.toCompletedLevel (7 + 1) u₀) := by
        rw [dist_comm, dist_eq_norm, ← map_sub]
        exact ((hE _ 𝒮.configScale _ 𝒮.configScale (7 + 1) (7 + 1)).1 _).symm
      rw [h8]
      exact hM M le_rfl
    · have hFι : ∀ s w, 𝒢.fieldEquation s (𝒮.configScale.toCompletedLevel (7 + 1) w) = 𝒮.equationScale.toCompletedLevel 7 (𝒮.equation s w) := fun s w =>
        (hVal.2.2.2.2 s w).1
      have hNι : ∀ j s w, 𝒮.completedPerturbation (N j) s (𝒮.configScale.toCompletedLevel (7 + 1) w) = 𝒮.equationScale.toCompletedLevel 7 (N j s w) := fun j s w =>
        (hext.1 (N j) (DN j) (hN j)).2.1 s w
      have hFc : Continuous fun z : ℝ × 𝒮.configScale.CompletedLevel (7 + 1) => 𝒢.fieldEquation z.1 z.2 := hPre.contDiff_fieldEquation.continuous
      have hpc : ∀ j, Continuous fun z : ℝ × 𝒮.configScale.CompletedLevel (7 + 1) => 𝒮.completedPerturbation (N j) z.1 z.2 := fun j =>
        continuousOn_univ.1 (hext.1 (N j) (DN j) (hN j)).1.contDiffOn.continuousOn
      let Φ : ℝ × RealCoordinateSpace n × 𝒮.configScale.CompletedLevel (7 + 1) → 𝒮.equationScale.CompletedLevel 7 := fun z =>
        𝒢.fieldEquation z.1 z.2.2 - ∑ j, z.2.1 j • 𝒮.completedPerturbation (N j) z.1 z.2.2
      have hΦc : Continuous Φ := by fun_prop
      have hΦι : ∀ s m w, Φ (s, m, 𝒮.configScale.toCompletedLevel (7 + 1) w) =
          𝒮.equationScale.toCompletedLevel 7 (𝒮.equation s w - ∑ j, m j • N j s w) := by
        intro s m w
        simp only [Φ, hFι, hNι, map_sub, map_sum, map_smul]
      have hT : Tendsto (fun i => (t (φ (ψ i)), l (φ (ψ i)), 𝒮.configScale.toCompletedLevel (7 + 1) (v (ψ i)))) atTop
          (𝓝 (t₀, l₀, 𝒮.configScale.toCompletedLevel (7 + 1) u₀)) :=
        (htt.comp (hφ.comp hψ).tendsto_atTop).prodMk_nhds
          ((hll.comp (hφ.comp hψ).tendsto_atTop).prodMk_nhds hlim)
      have h0 : Φ (t₀, l₀, 𝒮.configScale.toCompletedLevel (7 + 1) u₀) = 0 := by
        refine tendsto_nhds_unique (hΦc.continuousAt.tendsto.comp hT) ?_
        have h1 : ∀ i, Φ (t (φ (ψ i)), l (φ (ψ i)), 𝒮.configScale.toCompletedLevel (7 + 1) (v (ψ i))) = 0 := fun i => by
          rw [hΦι, (hvZ (ψ i)).2, sub_self, map_zero]
        simp only [Function.comp_def, h1]
        exact tendsto_const_nhds
      rw [hΦι] at h0
      exact sub_eq_zero.1 ((hE _ 𝒮.equationScale _ 𝒮.equationScale 7 7).2.2.2.1 (h0.trans (map_zero _).symm))
  · convert hlim using 1
    funext i
    exact hact (ψ i)

instance instFactPerturbedZeroSeqCompact
    [Fact SliceCompletionValues] [Fact SliceCompletionGlobalAxioms] [Fact PerturbationExtendsToCompletion] [Fact PerturbedZeroSmoothModGauge] [Fact ContinuousExtensionProperties]
    [Fact InclusionProperties] : Fact PerturbedZeroSeqCompact := ⟨perturbedZeroSeqCompact_holds⟩
end MonopoleEquations
