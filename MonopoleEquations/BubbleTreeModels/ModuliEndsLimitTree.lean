import MonopoleEquations.BubbleTreeModels.LocalSectionNormSq
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ModuliLimitConvergence
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
variable [FiniteDimensional ℝ V] [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {B : LiftedPrincipalBundle P 𝒜} (hB : GaugeEquivalentOffFinite B B)
  (𝒟 : DeformationPath B)
include hB

open Classical in
lemma exists_isLimitTree_tendsto_of_tendsto_cocompact [Fact ThickeningSpaceGaugeNaturality] [Fact TendstoMoments] [Fact IntegralOfCompatibleFamily] [Fact HasSmoothSectionCalculus] [Fact HasAssociatedBundleCocycles] (hS : StandingHypotheses 𝒟)
    (p : ThickeningChoice 𝒜 r s V) {b ε ε₀ : ℝ} (hC : IsGoodThickening 𝒟 p b ε) (hε₀ : 0 < ε₀)
    (hTE : ∀ (ι : Type) (l : Ultrafilter ι) (k : ℕ) (z : ι → StabilizedConfiguration 𝒜 r s V p.numWords)
      (χ : ι → Fin k → ThickenedTargetSpace 𝒜 V p.numWords) (c : ℝ) (d : ℕ), c < ε ^ 2 →
      (∀ᶠ n in (l : Filter ι), MemThickenedRegion 𝒟 p b ε ⟨B, hB⟩ (z n) ∧ (z n).time ∈ Icc (0 : ℝ) 1 ∧ (z n).normSq 𝒟.metric ≤ c ∧
        p.IsOrthonormalSolutionBasis (𝒟.metric (z n).time) (z n).configuration (χ n) ∧ p.finrankSpan (𝒟.metric (z n).time) (z n).configuration = d) →
      ∃ (T : BubbleTree B p.numWords k) (S : Finset X) (g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)) (m : X → GaugeFactor r s → ℕ)
        (lam : Fin T.numVertices → ι → ℝ), T.IsAdmissible 𝒟 ε₀ ∧ T.IsNormalized ∧ MemThickenedRegion 𝒟 p b ε T.bundle T.configuration ∧
        IsSolutionFamilyLimit l 𝒟 p (fun _ => ⟨B, hB⟩) z T.bundle T.configuration S g m ∧ (∀ x, x ∈ S ↔ ∃ v, T.basePoint v = x) ∧
        (T.numVertices ≠ 0 → TopologicalChargeGT 𝒟 T.bundle T.configuration.time T.configuration.configuration.potential) ∧
        p.finrankSpan (T.bundle.metric 𝒟.metric T.configuration.time) T.configuration.configuration + ∑ v, (T.bubble v).codiffSelfDualKernelDim ≤ d ∧
        (∀ i, Tendsto (fun n => ThickeningChoice.spinorParameterInner (𝒟.metric (z n).time) ((z n).stabilizedSection 𝒟.metric) (χ n i)) l (𝓝 (T.stabilizedSectionCoords 𝒟.metric i))) ∧
        ∀ ch', T.IsChartAssignment ch' → ∃ zv gv, TendstoBubbleTree l hB 𝒟 p z χ (T.changeCharts ch') S g m zv lam gv)
    {k : ℕ} {Y : Type} [TopologicalSpace Y] (K : FibredBundleSection k Y) (z : K.chartIndexType → Y → StabilizedConfiguration 𝒜 r s V p.numWords)
    (χ : K.chartIndexType → Y → Fin k → ThickenedTargetSpace 𝒜 V p.numWords) (hK : IsFibredBundleSectionLift hB 𝒟 p b ε K z χ) (C : ChartCutoffs 𝒜) (H : InvariantProbabilityMeasures r s)
    (𝒰 : Ultrafilter (K.chartIndexType × Y)) (hcc : Tendsto Prod.snd (𝒰 : Filter (K.chartIndexType × Y)) (cocompact Y))
    (hev : ∀ᶠ q in (𝒰 : Filter (K.chartIndexType × Y)), q.2 ∈ (K.chart q.1).source ∧ K.time q.2 ∈ Icc (0 : ℝ) 1 ∧
      ‖K.localSection q.1 q.2‖ ≤ ε / 2) :
    ∃ T : BubbleTree B p.numWords k, IsLimitTree 𝒟 p b ε ε₀ T ∧ Tendsto (fun q : K.chartIndexType × Y => (K.time q.2, K.localSection q.1 q.2,
      fun α => (BubbleTree.ofStabilizedConfiguration ⟨B, hB⟩ (z q.1 q.2) (χ q.1 q.2)).momentFunctional 𝒟.metric C H ε₀ α)) (𝒰 : Filter (K.chartIndexType × Y))
      (𝓝 (T.configuration.time, T.stabilizedSectionCoords 𝒟.metric, fun α => T.momentFunctional 𝒟.metric C H ε₀ α)) := by
  have hε : 0 < ε := hC.isAdmissible_and_pos.2.2.1
  have hc : (ε / 2) ^ 2 < ε ^ 2 := by nlinarith
  have hev' : ∀ᶠ q in (𝒰 : Filter (K.chartIndexType × Y)), MemThickenedRegion 𝒟 p b ε ⟨B, hB⟩ (z q.1 q.2) ∧
      (z q.1 q.2).time ∈ Icc (0 : ℝ) 1 ∧ (z q.1 q.2).normSq 𝒟.metric ≤ (ε / 2) ^ 2 ∧
      p.IsOrthonormalSolutionBasis (𝒟.metric (z q.1 q.2).time) (z q.1 q.2).configuration (χ q.1 q.2) ∧
      p.finrankSpan (𝒟.metric (z q.1 q.2).time) (z q.1 q.2).configuration = k + p.extension.numConstraints - p.numWords := by
    filter_upwards [hev] with q hq
    obtain ⟨hR, ht, hF, hd, -⟩ := hK.memThickenedRegion q.1 q.2 hq.1
    refine ⟨hR, ht ▸ hq.2.1, ?_, ht ▸ hF, ?_⟩
    · rw [normSq_eq_norm_localSection_sq hB 𝒟 hS p hC.isAdmissible_and_pos.1 K z χ hK q.1 q.2 hq.1]
      exact pow_le_pow_left₀ (norm_nonneg _) hq.2.2 2
    · rw [ht]; omega
  obtain ⟨T, S, g, m, lam, hTok, hTn, hTreg, hTL, hSiff, hlev, hdim, hsec, hconv⟩ :=
    hTE (K.chartIndexType × Y) 𝒰 k (fun q => z q.1 q.2) (fun q => χ q.1 q.2) ((ε / 2) ^ 2) (k + p.extension.numConstraints - p.numWords) hc hev'
  have hsrc : ∀ᶠ q in (𝒰 : Filter (K.chartIndexType × Y)), q.2 ∈ (K.chart q.1).source := hev.mono fun q hq => hq.1
  have htT : Tendsto (fun q : K.chartIndexType × Y => K.time q.2) (𝒰 : Filter (K.chartIndexType × Y)) (𝓝 T.configuration.time) := by
    refine hTL.tendstoModGauge.tendsto_time.congr' ?_
    filter_upwards [hsrc] with q hq
    exact (hK.memThickenedRegion q.1 q.2 hq).2.1
  have hsT : Tendsto (fun q : K.chartIndexType × Y => K.localSection q.1 q.2) (𝒰 : Filter (K.chartIndexType × Y)) (𝓝 (T.stabilizedSectionCoords 𝒟.metric)) := by
    refine tendsto_of_forall_tendsto_apply fun j => (hsec j).congr' ?_
    filter_upwards [hsrc] with q hq
    obtain ⟨-, ht, -, -, hs⟩ := hK.memThickenedRegion q.1 q.2 hq
    rw [hs j, ht]
  let ch : Fin 𝒜.numCharts → Fin T.numVertices → Fin 𝒜.numCharts := fun a v => if T.basePoint v ∈ (𝒜.chart a).source then a else T.chartIndex v
  have hch : ∀ a, T.IsChartAssignment (ch a) ∧ ∀ v, T.basePoint v ∈ (𝒜.chart a).source → ch a v = a := by
    intro a
    refine ⟨fun v => ⟨?_, fun u hu => ?_⟩, fun v hv => if_pos hv⟩
    · by_cases h : T.basePoint v ∈ (𝒜.chart a).source
      · simp only [ch, if_pos h]; exact h
      · simp only [ch, if_neg h]; exact (hTok.basePoint_mem_chart_source v).1
    · obtain ⟨-, hpt, hchv, -⟩ := hTok.parent_lt_and_basePoint_eq v u hu
      simp only [ch, hpt, hchv]
  have hc' := fun a => hconv (ch a) (hch a).1
  have hall : TendstoBubbleTreeInAllCharts (P := P) (𝒰 : Filter (K.chartIndexType × Y)) hB 𝒟 p ε₀ (fun q => z q.1 q.2) (fun q => χ q.1 q.2)
      T S g m lam ch (fun a => (hc' a).choose) (fun a => (hc' a).choose_spec.choose) := by
    refine ⟨hε₀, hTok, ?_, ⟨b + 1, ?_⟩, hch, fun a => (hc' a).choose_spec.choose_spec⟩
    · filter_upwards [hev'] with q hq
      exact ofStabilizedConfiguration_isAdmissible hB 𝒟 p _ _ hq.1 hq.2.2.2.1
    · filter_upwards [hev'] with q hq
      exact hq.1.matterFieldNormLt
  have hmT : Tendsto (fun q : K.chartIndexType × Y => fun α => (BubbleTree.ofStabilizedConfiguration ⟨B, hB⟩ (z q.1 q.2) (χ q.1 q.2)).momentFunctional 𝒟.metric C H ε₀ α)
      (𝒰 : Filter (K.chartIndexType × Y)) (𝓝 fun α => T.momentFunctional 𝒟.metric C H ε₀ α) :=
    tendsto_pi_nhds.2 fun α => (@Fact.out TendstoMoments _) r s V X P 𝒜 B hB 𝒟 hS p ε₀ k C (K.chartIndexType × Y) 𝒰
      (fun q => z q.1 q.2) (fun q => χ q.1 q.2) T S g m lam ch _ _ hall H α
  have hne : T.numVertices ≠ 0 := by
    intro hn0
    have hSe : S = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => by
      obtain ⟨v, -⟩ := (hSiff x).1 hx
      have := v.2
      omega
    rw [hSe] at hTL
    obtain ⟨y, hy⟩ := hK.exists_tendsto_of_normSq_lt 𝒰 ((ε / 2) ^ 2) hc (hev.mono fun q hq =>
      ⟨hq.1, hq.2.1, pow_le_pow_left₀ (norm_nonneg _) hq.2.2 2⟩) T.bundle T.configuration g m hTL
    exact false_of_tendsto_cocompact_of_tendsto_nhds K 𝒰 Prod.snd hcc y hy
  refine ⟨T, ⟨hTok, ?_, hTn, hTreg, hne, hlev hne, ?_⟩, htT.prodMk_nhds (hsT.prodMk_nhds hmT)⟩
  · exact isClosed_Icc.mem_of_tendsto htT (hev.mono fun q hq => hq.2.1)
  · obtain ⟨q, hq⟩ := hsrc.exists
    have hd := (hK.memThickenedRegion q.1 q.2 hq).2.2.2.1
    omega

end ModuliLimitConvergence
end MonopoleEquations
