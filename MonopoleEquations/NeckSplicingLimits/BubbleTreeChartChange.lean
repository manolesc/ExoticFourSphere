import MonopoleEquations.NeckSplicingLimits.ChartChangeNeckGauge
import MonopoleEquations.NeckSplicingLimits.ChartChangeNeckRescaling
open scoped ContDiff Topology Manifold Quaternion
open Metric Filter Set
noncomputable section
namespace MonopoleEquations

theorem changeChartsPreservesTreeConvergence_holds [Fact RescaledConvergenceChartInvariant] [Fact ChangeChartsPreservesTreeScales] [Fact BubbleTreeCombinatorics] [Fact BubbleTreeNeckConvergence] [Fact NeckGaugeCoordinateChange]
    [Fact AtlasPropertiesHold] [Fact TendstoSmoothLocallyProperties] : ChangeChartsPreservesNodeMaps := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ _ P 𝒜 B hB 𝒟 hS p ι l k z T S g m zv lam gv hC ch' hch hN
  have hR := ((Fact.out : ChangeChartsPreservesTreeScales) r s V X P 𝒜 B hB 𝒟 hS p ι l k z T S g m zv lam gv hC ch' hch).1
  refine ⟨fun v => ?_, fun v u hvu => ?_, fun v hv => ?_⟩
  · show (if T.parent v = none then _ else T.gaugeIdentification v) ∈ unitary (GaugeAmbientAlgebra r s)
    split_ifs
    · exact mul_mem (Unitary.star_mem (ChartChangeRescaling.gaugeComponent_mem_unitary
        (T.bundle.1.liftedTransition_mem_unitary _ _ _ (ChartChangeRescaling.chartBasePoint_mem_overlap hC ch' hch v)))) (hN.gaugeIdentification_mem_unitary v)
    · exact hN.gaugeIdentification_mem_unitary v
  · have hvu' : T.parent v = some u := hvu
    have e : (T.changeCharts ch').gaugeIdentification v = T.gaugeIdentification v := by simp [BubbleTree.changeCharts, hvu']
    rw [e]
    exact ChartChangeRescaling.hasNeckAlmostFlatGauge_changeCharts_of_parent_eq_some hS hC ch' hch hN hR v u hvu'
  · have e : (T.changeCharts ch').gaugeIdentification v = star (SpinGaugeMonoid.gaugePart (T.bundle.1.liftedTransition (T.chartIndex v) (ch' v)) (T.chartBasePoint v)) * T.gaugeIdentification v := by
      show (if T.parent v = none then _ else T.gaugeIdentification v) = _
      rw [if_pos (show T.parent v = none from hv)]
      rfl
    rw [e]
    exact ChartChangeRescaling.hasNeckAlmostFlatGauge_changeCharts_of_parent_eq_none hS hC ch' hch hN hR v hv

instance instFactRechartingBubbleTree
    [Fact RescaledConvergenceChartInvariant] [Fact ChangeChartsPreservesTreeScales] [Fact BubbleTreeCombinatorics] [Fact BubbleTreeNeckConvergence] [Fact NeckGaugeCoordinateChange]
    [Fact AtlasPropertiesHold] [Fact TendstoSmoothLocallyProperties] : Fact ChangeChartsPreservesNodeMaps := ⟨changeChartsPreservesTreeConvergence_holds⟩

end MonopoleEquations
