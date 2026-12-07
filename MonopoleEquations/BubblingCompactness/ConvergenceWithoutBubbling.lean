import MonopoleEquations.BubblingCompactness.GluedGaugeTransform
open scoped ContDiff Topology Manifold
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace GaugeGluingOnRefinement
open SmoothLocalConvergenceGaugeFields

theorem eventually_eq_univ_of_forall_nhds {X : Type} [TopologicalSpace X] [CompactSpace X] {ι : Type} {l : Filter ι}
    {Ω : ι → Set X} (h : ∀ p : X, ∃ N ∈ 𝓝 p, ∀ᶠ n in l, N ⊆ Ω n) : ∀ᶠ n in l, Ω n = univ := by
  choose N hN hNev using h
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover N (fun p _ => hN p)
  have : ∀ᶠ n in l, ∀ p ∈ t, N p ⊆ Ω n := (Filter.eventually_all_finset t).2 fun p _ => hNev p
  refine this.mono fun n hn => eq_univ_of_forall fun q => ?_
  obtain ⟨p, hp, hq⟩ := mem_iUnion₂.1 (ht (mem_univ q))
  exact hn p hp hq

theorem isIsoFamily_of_eq_univ {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι : Type}
    {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}
    {l : Filter ι} {M : ι → CompatibleMetric B} {M' : CompatibleMetric B} {c : ι → Configuration 𝒜 r s V} {S : Set X} {𝒜' : FiniteAtlas X}
    {τ : Fin 𝒜'.numCharts → Fin 𝒜.numCharts} {B' : LiftedPrincipalBundle P 𝒜'} {u : Fin 𝒜'.numCharts → ι → RealFourSpace → GaugeAmbientAlgebra r s}
    {c' : Configuration 𝒜' r s V} {Ω : ι → Set X} (hL : IsGaugeLimitAwayFrom l M M' c S 𝒜' τ B' u c' Ω) {n : ι}
    (hn : Ω n = univ) : IsIsoFamily B B' τ (fun j => u j n) where
  isSmoothUnitaryOn j := by
    have h := hL.unitary_on n j
    have e : 𝒜'.chartTargetOver (Ω n) j = 𝒜'.chartTarget j := by rw [hn]; simp [FiniteAtlas.chartTargetOver]
    rwa [e] at h
  intertwines_transition j m x hx := hL.gauge_mul_transition_eq n j m x ⟨hx, hx.1, by rw [hn]; trivial⟩

end GaugeGluingOnRefinement

open GaugeGluingOnRefinement SmoothLocalConvergenceGaugeFields in
theorem globalConvergenceWithoutBubbling_holds [Fact GaugeInvariantsConverge] [Fact CurvatureGaugeCovariant] [Fact FieldStrengthPullbackNaturality] [Fact TendstoSmoothLocallyProperties]
    [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp] [Fact SmoothLocalCompactness] [Fact AtlasPropertiesHold] [Fact HasGaugeActionLaws] : GlobalConvergenceWithoutBubbling := by
  intro X _ _ _ _ _ _ _ r s V _ _ _ P 𝒜 B ι l M M' c hP 𝒜' τ B' u c' Ω hL
  have hr := hL.local_limits.refines
  have hψ : ∀ a b, ContDiffOn ℝ ∞ (𝒜.transition a b) (𝒜.overlap a b) := ((@Fact.out AtlasPropertiesHold _) 𝒜).contDiffOn_transition
  have hev : ∀ᶠ n in (l : Filter ι), Ω n = univ := eventually_eq_univ_of_forall_nhds fun p => hL.exists_nhds_eventually_subset p (by simp)
  obtain ⟨N, hN⟩ := hev.exists
  have hG : ∀ n, Ω n = univ → IsIsoFamily B B' τ (fun j => u j n) := fun n hn => isIsoFamily_of_eq_univ hL hn
  have hGN := hG N hN
  classical
  let g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s) := fun n =>
    if Ω n = univ then gluedGauge B 𝒜' τ (fun j => u j N) (fun j => u j n) else fun _ _ => 1
  have hg_eq : ∀ n, Ω n = univ → g n = gluedGauge B 𝒜' τ (fun j => u j N) (fun j => u j n) :=
    fun n hn => if_pos hn
  have hg : ∀ n, B.IsGaugeTransformation (g n) := by
    intro n
    by_cases hn : Ω n = univ
    · rw [hg_eq n hn]; exact isGaugeTransformation_gluedGauge hr hGN (hG n hn) hψ
    · have e : g n = fun _ _ => 1 := if_neg hn
      rw [e]
      exact ⟨fun a => contDiffOn_const, fun a x _ => one_mem _, fun a b x _ => by simp⟩
  have hcfg := hL.local_limits.globalCompactnessHypotheses.eventually_isSmoothConfiguration
  have hmet := hL.local_limits.globalCompactnessHypotheses.frame_tendstoSmoothLocally
  have hloc : ∀ a (j : Fin 𝒜'.numCharts),
      (∃ h, TendstoSmoothLocally (l : Filter ι) (chartTargetInterSource 𝒜 𝒜' a j)
        (fun n => gaugeTransform ((M n).frame a) (g n a) ((c n).potential a)) h) ∧
      (∃ h, TendstoSmoothLocally (l : Filter ι) (chartTargetInterSource 𝒜 𝒜' a j) (fun n x => P.groupAction (g n a x) ((c n).matterField a x)) h) := by
    intro a j
    have hunit : IsSmoothUnitaryOn (fun x => star (u j N x)) (𝒜'.chartTargetOver ∅ᶜ j) :=
      ⟨(contDiffOn_star (hGN.isSmoothUnitaryOn j).contDiffOn).mono inter_subset_left,
        fun y hy => Unitary.star_mem ((hGN.isSmoothUnitaryOn j).mem_unitary y hy.1)⟩
    have gi := ((Fact.out : GaugeInvariantsConverge) r s V P (fun _ => 0) hP ι l _ _ _ (hL.local_limits.convergesAfterGauge j)).2.2.2.1
      (fun x => star (u j N x)) hunit
    have hWo := isOpen_chartTargetInterSource (𝒜 := 𝒜) (𝒜' := 𝒜') a j
    have hWov : chartTargetInterSource 𝒜 𝒜' a j ⊆ 𝒜.overlap a (τ j) := fun y hy => mem_overlap_of_mem_chartTargetInterSource hr hy
    have hm : MapsTo (𝒜.transition a (τ j)) (chartTargetInterSource 𝒜 𝒜' a j) (𝒜'.chartTargetOver ∅ᶜ j) :=
      fun y hy => ⟨(transition_mem_chartTarget_and_symm_eq_of_mem hr hy).1, by simp⟩
    have hk : ContDiffOn ℝ ∞ (B.liftedTransition a (τ j)) (chartTargetInterSource 𝒜 𝒜' a j) := (B.contDiffOn_liftedTransition a (τ j)).mono hWov
    have he : TendstoSmoothLocally (l : Filter ι) (chartTargetInterSource 𝒜 𝒜' a j) (fun n => (M n).frame a) (M'.frame a) :=
      tendstoSmoothLocally_mono_of_isOpen (hmet a) (fun y hy => hy.1) hWo
    have hev2 := hev.and hcfg
    constructor
    · refine ⟨_, tendstoSmoothLocally_congr_eventually (tendstoSmoothLocally_transitionPotential hWo ((hψ a (τ j)).mono hWov) hm hk he gi.tendsto_potential)
        (hev2.mono fun n hn y hy => ?_)⟩
      show gaugeTransform ((M n).frame a) (g n a) ((c n).potential a) y = _
      rw [hg_eq n hn.1]; exact gaugeTransform_gluedGauge_eq_transitionPotential hr hGN (hG n hn.1) hψ (M n) hn.2 a j hy
    · refine ⟨_, tendstoSmoothLocally_congr_eventually (tendstoSmoothLocally_positiveAction_comp hP hWo ((hψ a (τ j)).mono hWov) hm hk gi.tendsto_spinor)
        (hev2.mono fun n hn y hy => ?_)⟩
      show P.groupAction (g n a y) ((c n).matterField a y) = _
      rw [hg_eq n hn.1]; exact groupAction_gluedGauge_eq_positiveAction hP hr hGN (hG n hn.1) (M n) hn.2 a j hy
  have hLA : ∀ a, LocallyUniformContDiffBounded (l : Filter ι) (𝒜.chartTarget a)
      (fun n => gaugeTransform ((M n).frame a) (g n a) ((c n).potential a)) := fun a =>
    locallyUniformContDiffBounded_of_forall_tendstoSmoothLocally fun x hx => ⟨chartTargetInterSource 𝒜 𝒜' a (𝒜'.chartIndex ((𝒜.chart a).symm x)), ⟨hx, mem_chart_chartIndex_source 𝒜' _⟩,
      (hloc a _).1⟩
  have hLΦ : ∀ a, LocallyUniformContDiffBounded (l : Filter ι) (𝒜.chartTarget a) (fun n x => P.groupAction (g n a x) ((c n).matterField a x)) :=
    fun a => locallyUniformContDiffBounded_of_forall_tendstoSmoothLocally fun x hx => ⟨chartTargetInterSource 𝒜 𝒜' a (𝒜'.chartIndex ((𝒜.chart a).symm x)),
      ⟨hx, mem_chart_chartIndex_source 𝒜' _⟩, (hloc a _).2⟩
  choose A0 hA0 using fun a => (Fact.out : SmoothLocalCompactness) ι RealFourSpace (CotangentTensor (InfinitesimalGaugeAlgebra r s)) l (𝒜.chartTarget a) _
    (isOpen_chartTarget 𝒜 a) (hLA a)
  choose Φ0 hΦ0 using fun a => (Fact.out : SmoothLocalCompactness) ι RealFourSpace V l (𝒜.chartTarget a) _ (isOpen_chartTarget 𝒜 a) (hLΦ a)
  have hgc : ∀ᶠ n in (l : Filter ι), (M n).IsSmoothConfiguration ((M n).applyGauge (g n) (c n)) :=
    hcfg.mono fun n hn => ((@Fact.out HasGaugeActionLaws _) (M n) (fun _ => 0) hP).isSmoothConfiguration_gaugeTransform (hg n) hn
  refine ⟨g, ⟨A0, Φ0⟩, hg, ⟨⟨fun a => (hA0 a).contDiffOn, fun a b x hx => ?_⟩,
    ⟨fun a => (hΦ0 a).contDiffOn, fun a b x hx => ?_⟩⟩, fun a => ?_⟩
  · have h1 := tendsto_of_tendstoSmoothLocally (hA0 a) x hx.1
    have h2 := tendsto_transitionPotential (k := B.liftedTransition a b) (e := fun n => (M n).frame a)
      (A := fun n => ((M n).applyGauge (g n) (c n)).potential b) (A' := A0 b)
      (tendsto_of_tendstoSmoothLocally (hmet a) x hx.1) (tendsto_of_tendstoSmoothLocally (hA0 b) _ (transition_mem_chartTarget 𝒜 hx))
    exact tendsto_nhds_unique h1 (h2.congr' (hgc.mono fun n hn => (hn.isConnection.eq_transitionPotential a b x hx).symm))
  · have h1 := tendsto_of_tendstoSmoothLocally (hΦ0 a) x hx.1
    have h2 := ((B.positiveActionCocycle a b x).continuous.tendsto _).comp (tendsto_of_tendstoSmoothLocally (hΦ0 b) _ (transition_mem_chartTarget 𝒜 hx))
    exact tendsto_nhds_unique h1 (h2.congr' (hgc.mono fun n hn => (hn.isSmoothSection.2 a b x hx).symm))
  · refine ⟨M'.frame_isSmoothOn a, fun x hx => ?_, fun x hx => ?_, hmet a, hA0 a, hΦ0 a⟩
    · obtain ⟨ε, hε, hεU⟩ := exists_closedBall_subset_of_isOpen (isOpen_chartTarget 𝒜 a) hx
      have hb : ball x ε ⊆ 𝒜.chartTarget a := ball_subset_closedBall.trans hεU
      exact ⟨ε, hε, hcfg.mono fun n hn => ⟨⟨isOpen_ball, ((M n).frame_isSmoothOn a).contDiffOn.mono hb,
        fun y hy => ((M n).frame_isSmoothOn a).isInvertible y (hb hy)⟩, (hn.isConnection.smooth a).mono hb, (hn.isSmoothSection.1 a).mono hb⟩⟩
    · obtain ⟨ε, hε, hεU⟩ := exists_closedBall_subset_of_isOpen (isOpen_chartTarget 𝒜 a) hx
      have hb : ball x ε ⊆ 𝒜.chartTarget a := ball_subset_closedBall.trans hεU
      exact ⟨ε, hε, Eventually.of_forall fun n => ⟨((hg n).smooth a).mono hb,
        fun y hy => (hg n).mem_unitary a y (hb hy)⟩⟩

instance instFactGlobalConvergenceWithoutBubbling
    [Fact GaugeInvariantsConverge] [Fact CurvatureGaugeCovariant] [Fact FieldStrengthPullbackNaturality] [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure]
    [Fact UniformContDiffBoundComp] [Fact SmoothLocalCompactness] [Fact AtlasPropertiesHold] [Fact HasGaugeActionLaws] : Fact GlobalConvergenceWithoutBubbling :=
  ⟨globalConvergenceWithoutBubbling_holds⟩

end MonopoleEquations
