import MonopoleEquations.ConnectionsAndCurvature.ConformalRescaleTopologicalCharge
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology ENNReal
open MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace ConformalMetric

theorem map_withDensity_comp {α β : Type} [MeasurableSpace α] [MeasurableSpace β] {m : Measure α}
    [SFinite m] {g : α → β} (hg : AEMeasurable g m) {h : β → ℝ≥0∞} (hh : Measurable h) :
    Measure.map g (m.withDensity (h ∘ g)) = (Measure.map g m).withDensity h := by
  ext1 s hs
  rw [withDensity_apply _ hs, Measure.restrict_map_of_aemeasurable hg hs,
    lintegral_map' hh.aemeasurable hg.restrict,
    Measure.map_apply_of_aemeasurable (hg.mono_ac (withDensity_absolutelyContinuous _ _)) hs,
    withDensity_apply' _ _]
  rfl

theorem withDensity_finset_sum {α ι : Type} [MeasurableSpace α] (S : Finset ι)
    (μ : ι → Measure α) (h : α → ℝ≥0∞) :
    (∑ i ∈ S, μ i).withDensity h = ∑ i ∈ S, (μ i).withDensity h := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, withDensity_add_measure, ih]

end ConformalMetric
end MonopoleEquations
