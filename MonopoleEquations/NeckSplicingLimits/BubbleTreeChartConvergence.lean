import MonopoleEquations.NeckSplicingLimits.BubbleTreeConvergenceData
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations

theorem bubbleTreeConvergenceInAllCharts_of_bubbleTree [Fact ChangeChartsPreservesTreeScales] [Fact ChangeChartsPreservesNodeMaps] [Fact BubbleTreeEnergyConvergence] [Fact BubbleTreeParallelTransportLimit] [Fact EnergyConcentratesAwayFromBubbleScales] :
    BubbleTreeConvergenceInAllCharts := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ _ P 𝒜 B hB 𝒟 hset p ι l k z T S g m zv lam gv h0 hN χ hχ ch' hch
  obtain ⟨R, hBub⟩ := (Fact.out : ChangeChartsPreservesTreeScales) r s V X P 𝒜 B hB 𝒟 hset p ι l k z T S g m zv lam gv h0 ch' hch
  have N' := (Fact.out : ChangeChartsPreservesNodeMaps) r s V X P 𝒜 B hB 𝒟 hset p ι l k z T S g m zv lam gv h0 ch' hch hN
  obtain ⟨-, hen, htot⟩ := (Fact.out : BubbleTreeEnergyConvergence) r s V X P 𝒜 B hB 𝒟 hset p ι l k z (T.changeCharts ch') S g m
    (T.changeChartsCentre ch' zv) lam (T.changeChartsGauge 𝒟 z ch' zv lam gv) R
  obtain ⟨hlink, hlink0⟩ := (Fact.out : BubbleTreeParallelTransportLimit) r s V X P 𝒜 B hB 𝒟 hset p ι l k z (T.changeCharts ch') S g m
    (T.changeChartsCentre ch' zv) lam (T.changeChartsGauge 𝒟 z ch' zv lam gv) R N'
  have hfar := (Fact.out : EnergyConcentratesAwayFromBubbleScales) r s V X P 𝒜 B hB 𝒟 hset p ι l k z (T.changeCharts ch') S g m
    (T.changeChartsCentre ch' zv) lam (T.changeChartsGauge 𝒟 z ch' zv lam gv) R
  refine ⟨T.changeChartsCentre ch' zv, T.changeChartsGauge 𝒟 z ch' zv lam gv, ?_⟩
  exact
    { tendsto_base := R.tendstoModGaugeOffFinite
      energy_atoms := R.energyConcentration
      mem_iff_exists_vertex := R.mem_iff_exists_basePoint
      scale_pos_and_tendsto := fun v => ⟨(R.isBlowUpSequenceAt v).scale_pos, (R.isBlowUpSequenceAt v).tendsto_scale_zero, (R.isBlowUpSequenceAt v).tendsto_center⟩
      child_scale_and_centre := R.scale_ratio_tendsto_zero
      gauge_unitNear := fun v => (R.tendstoRescaledPotentialAwayFrom v).eventuallyUnitaryLocally_gauge
      tendsto_rescaled_potential := fun v => (R.tendstoRescaledPotentialAwayFrom v).tendstoSmoothLocally_gaugeTransform
      tendsto_rescaled_energy := hen
      root_energy_eq_sum_multiplicities := htot
      exists_single_atom_of_far := hfar
      tendsto_base_sections := fun i => ⟨(hχ i).2.1, (hχ i).2.2.1⟩
      tendsto_bubble_sections := fun i v => hBub (fun n => (χ n i).1) (T.bubbleComponent i) (hχ i).1 (hχ i).2.2.2 v
      tendsto_neck_transport := hlink
      tendsto_root_neck_transport := hlink0 }

instance instFactInnerRegionConvergence
    [Fact ChangeChartsPreservesTreeScales] [Fact ChangeChartsPreservesNodeMaps] [Fact BubbleTreeEnergyConvergence] [Fact BubbleTreeParallelTransportLimit] [Fact EnergyConcentratesAwayFromBubbleScales] : Fact BubbleTreeConvergenceInAllCharts :=
  ⟨bubbleTreeConvergenceInAllCharts_of_bubbleTree⟩

end MonopoleEquations
