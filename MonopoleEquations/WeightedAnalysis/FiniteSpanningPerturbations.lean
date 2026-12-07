import MonopoleEquations.WeightedAnalysis.AlgebraicWellPosedness
open scoped Topology
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace ZeroSetCompactness
open ScaledGaugeSliceSystem ParametrizedGaugeSystem

theorem isEquivariantPerturbation_mono {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup L'] [NormedSpace ℝ L']
    [Group G] (𝒢 : ParametrizedGaugeSystem X Y L L' G) {O O' : Set (ℝ × X)} {σ : ℝ → X → Y} (h : 𝒢.IsEquivariantPerturbation O σ)
    (hO : O' ⊆ O) : 𝒢.IsEquivariantPerturbation O' σ :=
  ⟨h.contDiffOn.mono hO, fun t x g hx => h.apply_action_eq t x g (hO hx), fun t x hx => h.isFiniteRankLimit_fderiv t x (hO hx)⟩

variable {SX SY SL SW SA ST : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SW] [Module ℝ SW] [AddCommGroup SA] [Module ℝ SA]
  [AddCommGroup ST] [Module ℝ ST]

theorem isInvariantOpenDomain_univ (𝒮 : ScaledGaugeSliceSystem SX SY SL SW SA ST) : 𝒮.IsInvariantOpenDomain univ :=
  ⟨fun _ _ _ _ _ => mem_univ _, fun _ _ => ⟨1, one_pos, fun _ _ => mem_univ _⟩⟩

theorem isCompact_orbitZeroSetOn_singleton [Fact PerturbedZeroSeqCompact] [Fact OrbitZeroSetCompactIffCompactLift] [Fact OperationsPreserveAdmissibility] (𝒮 : ScaledGaugeSliceSystem SX SY SL SW SA ST) (hV : 𝒮.IsWellPosed)
    (hG0 : 𝒮.IsAdmissible) {J : Set ℝ} (hJ : IsOpen J) {G : Type} [Group G]
    (𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (7 + 1)) (𝒮.equationScale.CompletedLevel 7) (𝒮.infinitesimalScale.CompletedLevel (7 + 2)) (𝒮.sliceScale.CompletedLevel 7) G) (val : G → 𝒮.algebraScale.CompletedLevel (7 + 2))
    (hR : 𝒮.IsLevelCompletion 7 J 𝒢 val) (h𝒢 : 𝒢.IsAdmissible) (hsc : SecondCountableTopology (𝒮.configScale.CompletedLevel (7 + 1)))
    (t : ℝ) (ht : t ∈ J) (hc : 𝒮.IsUnperturbedZeroCompact {t}) : IsCompact (𝒢.orbitZeroSetOn {t}) := by
  have hW : 𝒢.IsWeaklyAdmissible := ((Fact.out : OperationsPreserveAdmissibility) _ _ _ _ _ 𝒢 h𝒢).1
  have hcu := ((Fact.out : OrbitZeroSetCompactIffCompactLift) _ _ _ _ _ 𝒢 hW {t} isCompact_singleton).2 hsc
  refine hcu.1 ?_
  intro z hz
  have hzt : ∀ i, (z i).1 = t := fun i => (hz i).2
  have hmem : ∀ i, ((fun _ : ℕ => t) i, (z i).2) ∈
      (𝒮.perturbedSystem (n := 0) (fun _ _ _ => 0) univ 𝒢 ((fun _ : ℕ => (0 : RealCoordinateSpace 0)) i)).zeroSet := by
    intro i
    have h1 : (t, (z i).2) = z i := Prod.ext (hzt i).symm rfl
    have h2 := (hz i).1
    rw [← h1] at h2
    refine ⟨⟨h2.1, 1, one_pos, fun _ _ => mem_univ _⟩, ?_⟩
    simpa [ScaledGaugeSliceSystem.perturbedSystem, ParametrizedGaugeSystem.withFieldEquation] using h2.2
  obtain ⟨φ, γ, x₀, hφ, hx₀, hlim⟩ := (Fact.out : PerturbedZeroSeqCompact) SX SY SL SW SA ST 𝒮 hV J G 𝒢 val hR hJ 0
    (fun _ _ _ => 0) (fun _ _ _ => 0) univ (fun j => j.elim0) (isInvariantOpenDomain_univ 𝒮) hG0.isIrreducible {t} 1
    (by simpa using ht) hc (fun _ => t) (fun _ => 0) (fun i => (z i).2) t 0
    (fun i => ⟨rfl, by simp, hmem i⟩) rfl tendsto_const_nhds tendsto_const_nhds
  refine ⟨φ, γ, (t, x₀), ⟨⟨hx₀.1.1, ?_⟩, rfl⟩, hφ, ?_⟩
  · simpa [ScaledGaugeSliceSystem.perturbedSystem, ParametrizedGaugeSystem.withFieldEquation] using hx₀.2
  · have hfun : (fun n => ((z (φ n)).1, 𝒢.action (z (φ n)).1 (γ n) (z (φ n)).2)) =
        fun n => (t, 𝒢.action t (γ n) (z (φ n)).2) := by
      funext n; rw [hzt]
    rw [hfun]
    exact tendsto_const_nhds.prodMk_nhds hlim
end ZeroSetCompactness
open ScaledGaugeSliceSystem ParametrizedGaugeSystem

theorem existsFiniteSpanningPerturbations_holds [Fact ExistsOrientedCompletion] [Fact SliceCompletionGaugeFixing] [Fact SliceCompletionValues] [Fact SliceCompletionSmoothGauge] [Fact PerturbationExtendsToCompletion]
    [Fact SpanningSmoothIffCompleted] [Fact FiniteSubfamilySpans] [Fact PerturbedZeroSeqCompact] [Fact OrbitZeroSetCompactIffCompactLift] [Fact OperationsPreserveAdmissibility] : ExistsFiniteSpanningPerturbations := by
  intro SX SY SL SW SA ST _ _ _ _ _ _ _ _ _ _ _ _ 𝒮 hG0 t ht hc α N DN hN hH
  obtain ⟨hV, hsc, G, iG, 𝒢, val, R, hR, hgood, -⟩ := (Fact.out : ExistsOrientedCompletion) SX SY SL SW SA ST 𝒮 hG0
  have hJ : IsOpen (Ioo (-1 : ℝ) 2) := isOpen_Ioo
  have htJ : t ∈ Ioo (-1 : ℝ) 2 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h𝒢 : 𝒢.IsAdmissible := hgood.isAdmissible
  have hcpt := ZeroSetCompactness.isCompact_orbitZeroSetOn_singleton 𝒮 hV hG0 hJ 𝒢 val hR h𝒢 hsc t htJ hc
  have hapi := (Fact.out : PerturbationExtendsToCompletion) SX SY SL SW SA ST 𝒮 hV (Ioo (-1) 2) G 𝒢 val hR hJ
  have hpert : ∀ a, 𝒢.IsEquivariantPerturbation 𝒢.domain (𝒮.completedPerturbation (N a)) := fun a =>
    ZeroSetCompactness.isEquivariantPerturbation_mono 𝒢 (hapi.1 _ _ (hN a)).1 (subset_univ _)
  have hval : ∀ a u, 𝒮.completedPerturbation (N a) t (𝒮.configScale.toCompletedLevel (7 + 1) u) = 𝒮.equationScale.toCompletedLevel 7 (N a t u) := fun a u =>
    (hapi.1 _ _ (hN a)).2.1 t u
  have hspanat := (Fact.out : SpanningSmoothIffCompleted) SX SY SL SW SA ST 𝒮 hV (Ioo (-1) 2) G 𝒢 val hR hJ t htJ
  have hloc : ∀ u, 𝒮.equation t u = 0 → ∃ (n : ℕ) (a : Fin n → α), ∀ y, ∃ (v : 𝒮.configScale.CompletedLevel (7 + 1)) (c : RealCoordinateSpace n),
      y = 𝒢.linearizedEquation t (𝒮.configScale.toCompletedLevel (7 + 1) u) v + ∑ j, c j • 𝒮.completedPerturbation (N (a j)) t (𝒮.configScale.toCompletedLevel (7 + 1) u) := by
    intro u hu
    have hirr := hG0.isIrreducible t u
    obtain ⟨n, a, hs⟩ := (hspanat u hu hirr).2 (hG0.isEllipticAt t u) α (fun a => N a t u) (hH u hu)
    refine ⟨n, a, ?_⟩
    have := ((hspanat u hu hirr).1 n (fun j => N (a j) t u)).1 hs
    simpa only [hval] using this
  have hfix := ((Fact.out : SliceCompletionGaugeFixing) SX SY SL SW SA ST 𝒮 hV 7 le_rfl (Ioo (-1) 2) G 𝒢 val hR).2
  obtain ⟨n, a, hfin⟩ := (Fact.out : FiniteSubfamilySpans) _ _ _ _ _ 𝒢 h𝒢 t α (fun a => 𝒮.completedPerturbation (N a)) hcpt hpert (by
    intro x hx
    obtain ⟨γ, u, hγ, hu, -⟩ := hfix (t, x) hx
    have hγ' : 𝒢.action t γ x = 𝒮.configScale.toCompletedLevel (7 + 1) u := hγ
    obtain ⟨n, a, hs⟩ := hloc u hu
    exact ⟨γ, n, a, by simpa only [hγ'] using hs⟩)
  refine ⟨n, a, ?_⟩
  intro u hu
  have hirr := hG0.isIrreducible t u
  have hvals := (Fact.out : SliceCompletionValues) SX SY SL SW SA ST 𝒮 hV 7 le_rfl (Ioo (-1) 2) G 𝒢 val hR
  have hgauge := (Fact.out : SliceCompletionSmoothGauge) SX SY SL SW SA ST 𝒮 hV 7 le_rfl (Ioo (-1) 2) G 𝒢 val hR
  have hZ : (t, 𝒮.configScale.toCompletedLevel (7 + 1) u) ∈ 𝒢.zeroSet := by
    refine ⟨(hgauge.2 t u).2 ⟨htJ, hirr⟩, ?_⟩
    show 𝒢.fieldEquation t (𝒮.configScale.toCompletedLevel (7 + 1) u) = 0
    rw [(hvals.2.2.2.2 t u).1, hu, map_zero]
  have hs := hfin _ hZ
  exact ((hspanat u hu hirr).1 n (fun j => N (a j) t u)).2 (by simpa only [hval] using hs)

instance instFactExistsFiniteSpanningPerturbations
    [Fact ExistsOrientedCompletion] [Fact SliceCompletionGaugeFixing] [Fact SliceCompletionValues] [Fact SliceCompletionSmoothGauge] [Fact PerturbationExtendsToCompletion]
    [Fact SpanningSmoothIffCompleted] [Fact FiniteSubfamilySpans] [Fact PerturbedZeroSeqCompact] [Fact OrbitZeroSetCompactIffCompactLift] [Fact OperationsPreserveAdmissibility] : Fact ExistsFiniteSpanningPerturbations := ⟨existsFiniteSpanningPerturbations_holds⟩
end MonopoleEquations
