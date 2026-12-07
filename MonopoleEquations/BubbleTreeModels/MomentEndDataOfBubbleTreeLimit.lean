import MonopoleEquations.BubbleTreeModels.ModuliEndsLimitTree
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
open ModuliLimitConvergence

theorem existsMomentEndData_of_existsBubbleTreeLimit [Fact ExistsBubbleTreeLimit] [Fact TendstoMoments] [Fact TendstoTreeOfConvergesWithoutBubbles] [Fact MomentFunctionalIsoInvariance] [Fact MomentFunctionalEquivariance]
    [Fact ExistsFreeMomentFunctional] [Fact CountableDistControlledTreeCover] [Fact ExistsMomentRepresentation] [Fact ExistsInvariantMeasuresAndCutoffs] [Fact ThickeningSpaceGaugeNaturality] [Fact IntegralOfCompatibleFamily]
    [Fact HasSmoothSectionCalculus] [Fact HasAssociatedBundleCocycles] : ExistsMomentEndData := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ _ P 𝒜 B hB 𝒟 hS p b ε hC h0 h1 k Y _ _ K z χ hK
  obtain ⟨ε₀, hε₀, hTE⟩ := (@Fact.out ExistsBubbleTreeLimit _) r s V X P 𝒜 B hB 𝒟 hS p b ε hC
  have hHC := (@Fact.out ExistsInvariantMeasuresAndCutoffs _)
  let C : ChartCutoffs 𝒜 := Classical.choice (hHC.2 X 𝒜)
  let H : InvariantProbabilityMeasures r s := Classical.choice (hHC.1 r s).1
  have hMR := (@Fact.out ExistsMomentRepresentation _)
  let R : ∀ α : MomentFunctionalIndex 𝒜 r s V p.numWords, OrthogonalRep k (MomentSpaceUpToOrder k α.numSampleFunctionals α.momentOrder) := fun α => (hMR k α.numSampleFunctionals α.momentOrder).choose
  have hR : ∀ α g, (R α).toFun g = MomentSpaceUpToOrder.act g := fun α => (hMR k α.numSampleFunctionals α.momentOrder).choose_spec.1
  let ι := fun (α : MomentFunctionalIndex 𝒜 r s V p.numWords) (i : K.chartIndexType) (y : Y) =>
    (BubbleTree.ofStabilizedConfiguration ⟨B, hB⟩ (z i y) (χ i y)).momentFunctional 𝒟.metric C H ε₀ α
  let Λ : Set (ℝ × StandardInnerSpace k × ∀ α : MomentFunctionalIndex 𝒜 r s V p.numWords, MomentSpaceUpToOrder k α.numSampleFunctionals α.momentOrder) :=
    {l | ∃ T : BubbleTree B p.numWords k, IsLimitTree 𝒟 p b ε ε₀ T ∧ l = (T.configuration.time, T.stabilizedSectionCoords 𝒟.metric, fun α => T.momentFunctional 𝒟.metric C H ε₀ α)}
  refine ⟨fun α => α.numSampleFunctionals, fun α => α.momentOrder, R, ι, ε / 2, Λ, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro α i j y hy
    rw [hR]
    exact momentFunctional_ofStabilizedConfiguration_eq_act hB 𝒟 hS p hε₀ K z χ hK C H α i j y hy
  · exact fun α i => continuousOn_momentFunctional_ofStabilizedConfiguration hB 𝒟 hS p hε₀ K z χ hK C H α i
  · exact half_pos hC.isAdmissible_and_pos.2.2.1
  · intro 𝒰 hcc hev
    obtain ⟨T, hT, ht⟩ := exists_isLimitTree_tendsto_of_tendsto_cocompact hB 𝒟 hS p hC hε₀ hTE K z χ hK C H 𝒰 hcc hev
    exact ⟨_, ⟨T, hT, rfl⟩, ht⟩
  · rintro l ⟨T, hT, rfl⟩ hsec0
    have hsec0' : T.stabilizedSectionCoords 𝒟.metric = 0 := hsec0
    obtain ⟨hxi, hnsq⟩ := stabilizedSection_mem_thickeningSpace hB 𝒟 hS p hC.isAdmissible_and_pos.1 T.bundle T.configuration hT.isAdmissible.isSolution
    obtain ⟨c, hc, -⟩ := hT.isAdmissible.exists_eq_sum_components _ hxi (fun _ => 0) (fun v => zero_mem_chiralAdjointL2Kernel _)
    have hzero : ∀ i, ThickeningChoice.spinorParameterInner (T.bundle.metric 𝒟.metric T.configuration.time) (T.configuration.stabilizedSection (T.bundle.metric 𝒟.metric)) (T.baseComponent i) = 0 := fun i => by
      have := congrArg (fun v : StandardInnerSpace k => v i) hsec0'
      simpa [BubbleTree.stabilizedSectionCoords] using this
    have hn0 : T.configuration.normSq (T.bundle.metric 𝒟.metric) = 0 := by
      unfold StabilizedConfiguration.normSq
      have h2 : ThickeningChoice.spinorParameterInner (T.bundle.metric 𝒟.metric T.configuration.time) (T.configuration.stabilizedSection (T.bundle.metric 𝒟.metric)) (T.configuration.stabilizedSection (T.bundle.metric 𝒟.metric)) =
          ThickeningChoice.spinorParameterInner (T.bundle.metric 𝒟.metric T.configuration.time) (T.configuration.stabilizedSection (T.bundle.metric 𝒟.metric)) (∑ i, c i • T.baseComponent i) := by rw [← hc]
      rw [h2, spinorParameterInner_sum_smul_right hS.isAdmissible _ _ _ c hxi.1 (fun i => (hT.isAdmissible.component_mem i).1.1)]
      simp [hzero]
    have hsolx := hnsq hn0
    have hdom := hT.memThickenedRegion.mem_domain
    have hlev := hT.level_gt
    refine ⟨fun ht0 => ?_, fun ht1 => ?_, ?_⟩
    · have ht0' : T.configuration.time = 0 := ht0
      rw [ht0'] at hsolx hdom hlev
      exact h0 T.bundle T.configuration.configuration hsolx hdom hlev
    · have ht1' : T.configuration.time = 1 := ht1
      rw [ht1'] at hsolx hdom hlev
      exact h1 T.bundle T.configuration.configuration hsolx hdom hlev
    · have hfree := (hC.bounds_of_memThickenedRegion T.bundle T.configuration hT.memThickenedRegion hT.time_mem_Icc).2.1
      obtain ⟨α, hα⟩ := (@Fact.out ExistsFreeMomentFunctional _) r s V X P 𝒜 B hB 𝒟 hS p ε₀ k C H hε₀ T hT.isAdmissible hfree
      exact ⟨α, hα (R α) (hR α)⟩
  · obtain ⟨I, hI, d, A, T, hlip, hcov⟩ :=
      (@Fact.out CountableDistControlledTreeCover _) r s V X P 𝒜 B hB 𝒟 hS p ε₀ k C H hε₀ b ε hC
    refine ⟨I, hI, d, A, fun n x => (T n x).stabilizedSectionCoords 𝒟.metric, fun n x α => (T n x).momentFunctional 𝒟.metric C H ε₀ α,
      fun n => ⟨(hlip n).1, fun x hx => ((hlip n).2 x hx).1, fun α x hx => ((hlip n).2 x hx).2 α⟩, ?_⟩
    rintro l ⟨T', hT', rfl⟩
    obtain ⟨i, x, hx, g, hg, h1', h2'⟩ := hcov T' hT'
    exact ⟨i, x, hx, g, hg, h1', fun α => by rw [hR]; exact h2' α⟩

instance instFactTreeEndsGeometry
    [Fact ExistsBubbleTreeLimit] [Fact TendstoMoments] [Fact TendstoTreeOfConvergesWithoutBubbles] [Fact MomentFunctionalIsoInvariance] [Fact MomentFunctionalEquivariance]
    [Fact ExistsFreeMomentFunctional] [Fact CountableDistControlledTreeCover] [Fact ExistsMomentRepresentation] [Fact ExistsInvariantMeasuresAndCutoffs] [Fact ThickeningSpaceGaugeNaturality] [Fact IntegralOfCompatibleFamily]
    [Fact HasSmoothSectionCalculus] [Fact HasAssociatedBundleCocycles] : Fact ExistsMomentEndData := ⟨existsMomentEndData_of_existsBubbleTreeLimit⟩

end MonopoleEquations
