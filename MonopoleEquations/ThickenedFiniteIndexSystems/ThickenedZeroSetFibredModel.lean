import MonopoleEquations.ThickenedFiniteIndexSystems.ThickenedChartEquivariance
open scoped Topology ContDiff RealInnerProductSpace
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace ThickenedChartEquivariance
variable {SX SY SA SW SP : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SA] [Module ℝ SA] [AddCommGroup SW] [Module ℝ SW] [AddCommGroup SP] [Module ℝ SP] {N : ℕ}
  (Θ : ThickeningData SX SY SA SW SP N)

def toExtendedLevel (k : ℕ) : (SW × RealCoordinateSpace N × RealCoordinateSpace N) →ₗ[ℝ] Θ.ExtendedLevel k := (Θ.sectionScale.toCompletedLevel (k + 1)).prodMap LinearMap.id

theorem toExtendedLevel_sum_smul (k : ℕ) {r : ℕ} (c : Fin r → ℝ) (χ : Fin r → SW × RealCoordinateSpace N × RealCoordinateSpace N) :
    Θ.toExtendedLevel k (∑ a, c a • χ a) = ∑ a, c a • Θ.toExtendedLevel k (χ a) := by
  change toExtendedLevel Θ k _ = ∑ a, c a • toExtendedLevel Θ k (χ a)
  simp only [map_sum, map_smul]

theorem toExtendedLevel_injective [Fact ContinuousExtensionProperties] (k : ℕ) : Function.Injective (Θ.toExtendedLevel k) := by
  intro a b h
  have hi := ((Fact.out : ContinuousExtensionProperties) SW Θ.sectionScale SW Θ.sectionScale (k + 1) (k + 1)).2.2.2.1
  exact Prod.ext (hi (congrArg Prod.fst h)) (congrArg (fun z : Θ.ExtendedLevel k => z.2) h)
end ThickenedChartEquivariance
open ThickenedChartEquivariance ThickeningData

set_option maxHeartbeats 800000 in
theorem thickenedZeroSetFibredModel_holds [Fact ThickenedZeroSetDescription] [Fact FramedChartsHaveSmoothLifts] [Fact ExistsFibredBundleSectionOfThickening] [Fact OrbitZeroSetCompactnessCriterion] [Fact ThickeningIsAdmissible] [Fact OrbitMapOpenSeparated]
    [Fact ExtendedZerosConvergeSmoothly] [Fact SecondCountableCompletedLevel] [Fact ContinuousExtensionProperties] [Fact ThickeningCompletionSmoothValues] [Fact LevelCompletionExtendsSmoothData] : ThickenedModelExists := by
  intro SX SY SL SA ST _ _ _ _ _ _ _ _ _ _ 𝒮 h𝒮 k hk J G _ 𝒢 val hR q σ κ hE SW SP _ _ _ _ N Θ hΘ O₀ O₁ ε r T
    hT ix hJ hO₀ hO₁ hsub hε hgood 𝒢' T' R hori hr
  obtain ⟨hv', -, hTv, hZ, hgau, -, hsm, -⟩ := (Fact.out : ThickenedZeroSetDescription) SX SY SL SA ST 𝒮 h𝒮 k hk J G 𝒢 val hR q σ κ hE
    SW SP N Θ hΘ O₀ O₁ ε r T hT ix hJ hO₀ hO₁ hsub hε hgood
  have hreg := (Fact.out : FramedChartsHaveSmoothLifts) SX SY SL SA ST 𝒮 h𝒮 k hk J G 𝒢 val hR q σ κ hE
    SW SP N Θ hΘ O₀ O₁ ε r T hT ix hJ hO₀ hO₁ hsub hε hgood
  have hconv := (Fact.out : ExtendedZerosConvergeSmoothly) SX SY SL SA ST 𝒮 h𝒮 k hk J G 𝒢 val hR q σ κ hE
    SW SP N Θ hΘ O₀ O₁ ε r T hT ix
  have hval := (Fact.out : ThickeningCompletionSmoothValues) SX SY SL SA ST 𝒮 h𝒮 k hk J G 𝒢 val hR SW SP N Θ hΘ O₀ ε r T hT
  obtain ⟨hγ, hγ', -⟩ := (Fact.out : LevelCompletionExtendsSmoothData) SX SY SL SA ST 𝒮 h𝒮 k hk J G 𝒢 val hR
  have hv : (T'.toGaugeSystem 𝒢').IsAdmissible := ((Fact.out : ThickeningIsAdmissible) _ _ _ _ G 𝒢' hv' _ _ T' r hTv).1
  haveI : SecondCountableTopology (𝒮.configScale.CompletedLevel (k + 1)) := (Fact.out : SecondCountableCompletedLevel) SX 𝒮.configScale h𝒮.config_isAdmissible.hasCompactEmbedding _
  haveI : SecondCountableTopology (Θ.sectionScale.CompletedLevel (k + 1)) := (Fact.out : SecondCountableCompletedLevel) SW Θ.sectionScale hΘ.domainScale_isAdmissible.hasCompactEmbedding _
  obtain ⟨hT2, hsc, -⟩ := (Fact.out : OrbitZeroSetCompactnessCriterion) _ _ _ _ G (T'.toGaugeSystem 𝒢') hv inferInstance (fun z hz => hz.1.2.2)
  refine ⟨hT2, hsc, ?_⟩
  let D : Set (ℝ × 𝒮.configScale.CompletedLevel (k + 1) × Θ.ExtendedLevel k) := {w | ∃ t u ξ, Θ.IsRegularRegionPoint 𝒮 σ κ ix k O₀ ε t u ξ ∧
    w = (t, 𝒮.configScale.toCompletedLevel (k + 1) u, Θ.toExtendedLevel k ξ)}
  have hW : ∀ w : ℝ × 𝒮.configScale.CompletedLevel (k + 1) × Θ.ExtendedLevel k, ∃ W : Set (ℝ × 𝒮.configScale.CompletedLevel (k + 1) × Θ.ExtendedLevel k), w ∈ D → W ∈ 𝓝 w ∧
      ∀ (V : Set (ℝ × RealCoordinateSpace r)) ψ (fr : ℝ × RealCoordinateSpace r → RealCoordinateSpace r →L[ℝ] Θ.ExtendedLevel k), T'.IsFramedChart 𝒢' w W V ψ fr →
      ∃ (c : SX) (γ : ℝ × RealCoordinateSpace r → G) (u : ℝ × RealCoordinateSpace r → SX) (ξ : ℝ × RealCoordinateSpace r → SW × RealCoordinateSpace N × RealCoordinateSpace N)
        (χ : ℝ × RealCoordinateSpace r → Fin r → SW × RealCoordinateSpace N × RealCoordinateSpace N),
        (∀ v ∈ V, (T'.toGaugeSystem 𝒢').action v.1 (γ v) (ψ v) = (𝒮.configScale.toCompletedLevel (k + 1) (u v), Θ.toExtendedLevel k (ξ v)) ∧
          (∀ a, T'.extensionAction (γ v) (fr v (EuclideanSpace.single a 1)) = Θ.toExtendedLevel k (χ v a)) ∧
          Θ.IsRegularRegionPoint 𝒮 σ κ ix k O₀ ε v.1 (u v) (ξ v) ∧ Θ.IsOrthonormalKernelFrame v.1 (u v) (χ v) ∧ 𝒮.sliceOperator v.1 c (u v - c) = 0) ∧
        ContDiffOn ℝ ∞ (fun v => (𝒮.configScale.toCompletedLevel (k + 1) (u v), Θ.toExtendedLevel k (ξ v), fun a => Θ.toExtendedLevel k (χ v a))) V := by
    intro w
    by_cases h : w ∈ D
    · obtain ⟨t, c, ξ, hc, rfl⟩ := h
      obtain ⟨W, hW, h⟩ := hreg t c ξ hc
      exact ⟨W, fun _ => ⟨hW, fun V ψ fr hf => ⟨c, h r V ψ fr hf⟩⟩⟩
    · exact ⟨univ, fun h' => absurd h' h⟩
  choose W hW using hW
  obtain ⟨K, cen, ψ, fr, hK⟩ := (Fact.out : ExistsFibredBundleSectionOfThickening) _ _ _ _ G 𝒢' hv' _ _ T' r hTv R hori hr D W
    (by rintro _ ⟨t, u, ξ, h, rfl⟩; exact (hZ t u ξ).2 h) (fun c hc => (hW c hc).1)
    (by
      intro w hw
      obtain ⟨γ, u, ξ, h⟩ := hgau w hw
      refine ⟨γ, w.1, u, ξ, (hZ _ _ _).1 ?_, Prod.ext rfl h⟩
      have h1 : (w.1, (T'.toGaugeSystem 𝒢').action w.1 γ w.2) ∈ (T'.toGaugeSystem 𝒢').zeroSet :=
        ⟨hv.act_mem_domain _ _ γ hw.1, by
          have := hv.equation_act w.1 w.2 γ hw.1
          rw [hw.2, map_zero] at this
          exact this⟩
      have h2 : (T'.toGaugeSystem 𝒢').action w.1 γ w.2 = _ := h
      rw [h2] at h1
      exact h1)
  refine ⟨K, D, W, cen, ψ, fr, hK, ?_⟩
  choose c γ u ξ χ hl hs using fun i => (hW (cen i) (hK.center_mem i)).2 _ _ _ (hK.framedChart i)
  have hl' : ∀ i, ∀ y ∈ (K.chart i).source,
      (T'.toGaugeSystem 𝒢').action (K.time y) (γ i (K.chart i y)) (ψ i (K.chart i y)) =
        (𝒮.configScale.toCompletedLevel (k + 1) (u i (K.chart i y)), Θ.toExtendedLevel k (ξ i (K.chart i y))) ∧
      (∀ a, T'.extensionAction (γ i (K.chart i y)) (fr i (K.chart i y) (EuclideanSpace.single a 1)) = Θ.toExtendedLevel k (χ i (K.chart i y) a)) ∧
      Θ.IsRegularRegionPoint 𝒮 σ κ ix k O₀ ε (K.time y) (u i (K.chart i y)) (ξ i (K.chart i y)) ∧
      Θ.IsOrthonormalKernelFrame (K.time y) (u i (K.chart i y)) (χ i (K.chart i y)) ∧ 𝒮.sliceOperator (K.time y) (c i) (u i (K.chart i y) - c i) = 0 := by
    intro i y hy
    have := hl i _ ((K.chart i).map_source hy)
    rwa [K.chart_fst_eq_time i y hy] at this
  refine ⟨fun i y => u i (K.chart i y), fun i y => ξ i (K.chart i y), fun i y => χ i (K.chart i y), ?_, ?_, ?_, ?_⟩
  · intro i y hy
    obtain ⟨h1, h2, h3, h4, -⟩ := hl' i y hy
    refine ⟨h3, h4, fun a => ?_⟩
    have h5 := extensionAction_eq_sum_localSection_smul hK hy (γ i (K.chart i y))
    have h6 : T'.extensionAction (γ i (K.chart i y)) (ψ i (K.chart i y)).2 = Θ.toExtendedLevel k (ξ i (K.chart i y)) := congrArg Prod.snd h1
    rw [h6] at h5
    simp only [h2] at h5
    have hip := fun ξ ξ' => ((hval (K.time y) 0).1 ξ).2.2 ξ'
    rw [← hip, h5]
    simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, hip, h4.2.1]
    simp
  · intro i j y hy
    obtain ⟨h1, h2, -⟩ := hl' i y hy.1
    obtain ⟨h1', h2', -⟩ := hl' j y hy.2
    obtain ⟨γ₀, e1, e2⟩ := exists_action_eq_and_extensionAction_frame_eq_sum hv hK hy.1 hy.2 (γ i (K.chart i y)) (γ j (K.chart j y))
    rw [h1, h1'] at e1
    obtain ⟨g, hg, hvg, hu, hξ⟩ := hsm _ _ _ _ _ _ e1
    refine ⟨g, hg, hu, hξ, fun a => toExtendedLevel_injective Θ k ?_⟩
    have e3 := e2 a
    simp only [h2, h2'] at e3
    rw [e3, toExtendedLevel_sum_smul]
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    exact (hval (K.time y) 0).2.2.2.1 g γ₀ _ hvg
  · intro i y hy
    have hφ : ContinuousWithinAt (K.chart i) (K.chart i).source y := (K.chart i).continuousOn y hy
    have hc : ContinuousWithinAt (fun y' => (𝒮.configScale.toCompletedLevel (k + 1) (u i (K.chart i y')), Θ.toExtendedLevel k (ξ i (K.chart i y')),
        fun a => Θ.toExtendedLevel k (χ i (K.chart i y') a))) (K.chart i).source y :=
      ContinuousWithinAt.comp ((hs i).continuousOn _ ((K.chart i).map_source hy)) hφ (K.chart i).mapsTo
    have ht : Tendsto K.time (𝓝[(K.chart i).source] y) (𝓝 (K.time y)) := by
      have := hφ.fst.tendsto
      rw [K.chart_fst_eq_time i y hy] at this
      exact this.congr' (eventually_mem_nhdsWithin.mono fun y' hy' => K.chart_fst_eq_time i y' hy')
    have hχ : ∀ a, ContinuousWithinAt (fun y' => Θ.toExtendedLevel k (χ i (K.chart i y') a)) (K.chart i).source y := fun a =>
      continuousWithinAt_pi.1 hc.snd.snd a
    obtain ⟨-, -, h3, h4, h5⟩ := hl' i y hy
    have key := fun a => hconv (c i) _ (𝓝[(K.chart i).source] y) K.time (fun y' => u i (K.chart i y'))
      (fun y' => ξ i (K.chart i y')) (fun y' => χ i (K.chart i y') a) (K.time y) (u i (K.chart i y)) (ξ i (K.chart i y))
      (χ i (K.chart i y) a) ht
      (eventually_mem_nhdsWithin.mono fun y' hy' =>
        ⟨(hl' i y' hy').2.2.1.2.1, (hl' i y' hy').2.2.2.1.1 a, (hl' i y' hy').2.2.2.2⟩)
      h3.2.1 (h4.1 a) h5 hc.fst hc.snd.fst (hχ a)
    exact ⟨(key ⟨0, hr⟩).1, hc.snd.fst.snd, fun a => ⟨(key a).2.2, (hχ a).snd⟩⟩
  · intro l g t₀ u₀ ξ₀ hev h0 ht hu hξ
    refine exists_tendsto_orbitZeroSet_of_tendsto hv l Prod.snd _ _ ((hZ _ _ _).2 h0) (ht.prodMk_nhds (hu.prodMk_nhds hξ))
      (hev.mono fun p hp => ?_)
    obtain ⟨γ₀, hγ₀⟩ := hγ _ hp.2
    have e := val_eq_toOrbitSpace_action_of_mem_chart_source hv hK hp.1 (γ₀ * γ p.1 (K.chart p.1 p.2))
    rw [hv.act_mul, (hl' _ _ hp.1).1] at e
    rw [e]
    congr 2
    exact Prod.ext ((hγ' _ _ hγ₀).2.1 _ _) ((hval (K.time p.2) 0).2.2.2.1 _ γ₀ _ hγ₀)

instance instFactThickenedFibredBundleSection
    [Fact ThickenedZeroSetDescription] [Fact FramedChartsHaveSmoothLifts] [Fact ExistsFibredBundleSectionOfThickening] [Fact OrbitZeroSetCompactnessCriterion] [Fact ThickeningIsAdmissible] [Fact OrbitMapOpenSeparated]
    [Fact ExtendedZerosConvergeSmoothly] [Fact SecondCountableCompletedLevel] [Fact ContinuousExtensionProperties] [Fact ThickeningCompletionSmoothValues] [Fact LevelCompletionExtendsSmoothData] : Fact ThickenedModelExists := ⟨thickenedZeroSetFibredModel_holds⟩
end MonopoleEquations
