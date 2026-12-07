import MonopoleEquations.BubbleTreeModels.BubbleTreeConvergence
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BubbleTreeSeparation
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜} {hB : GaugeEquivalentOffFinite B B} {𝒟 : DeformationPath B} {p : ThickeningChoice 𝒜 r s V} {ε₀ : ℝ} {k : ℕ} {ι : Type}
  {l : Filter ι} {z : ι → StabilizedConfiguration 𝒜 r s V p.numWords} {χ : ι → Fin k → ThickenedTargetSpace 𝒜 V p.numWords} {T : BubbleTree B p.numWords k} {S : Finset X}
  {g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} {m : X → GaugeFactor r s → ℕ} {lam : Fin T.numVertices → ι → ℝ} {ch : Fin 𝒜.numCharts → Fin T.numVertices → Fin 𝒜.numCharts}
  {zv : Fin 𝒜.numCharts → Fin T.numVertices → ι → RealFourSpace} {gv : Fin 𝒜.numCharts → Fin T.numVertices → ι → RealFourSpace → GaugeAmbientAlgebra r s}

theorem basePoint_eq_of_descendsFrom (hT : T.IsAdmissible 𝒟 ε₀) {v c : Fin T.numVertices} (h : T.DescendsFrom v c) : T.basePoint v = T.basePoint c := by
  induction h with
  | refl => rfl
  | tail _ hbc ih => exact ih.trans (hT.parent_lt_and_basePoint_eq _ _ hbc).2.1

theorem chartChoice_eq_of_mem_source (H : TendstoBubbleTreeInAllCharts (P := P) l hB 𝒟 p ε₀ z χ T S g m lam ch zv gv) {a : Fin 𝒜.numCharts} {v : Fin T.numVertices}
    (hv : T.basePoint v ∈ (𝒜.chart a).source) : ch a v = a := (H.chartChoice_spec a).2 v hv

theorem tendsto_center_of_mem_source (H : TendstoBubbleTreeInAllCharts (P := P) l hB 𝒟 p ε₀ z χ T S g m lam ch zv gv) {a : Fin 𝒜.numCharts} {v : Fin T.numVertices}
    (hv : T.basePoint v ∈ (𝒜.chart a).source) : Tendsto (zv a v) l (𝓝 (𝒜.chart a (T.basePoint v))) := by
  have h := ((H.tendsto_changeCharts a).scale_pos_and_tendsto v).2.2
  have e := chartChoice_eq_of_mem_source H hv
  simpa [BubbleTree.changeCharts, e] using h

theorem tendsto_time (H : TendstoBubbleTreeInAllCharts (P := P) l hB 𝒟 p ε₀ z χ T S g m lam ch zv gv) (a : Fin 𝒜.numCharts) :
    Tendsto (fun n => (z n).time) l (𝓝 T.configuration.time) := (H.tendsto_changeCharts a).tendsto_base.tendsto_time

theorem tendsto_frame_center (H : TendstoBubbleTreeInAllCharts (P := P) l hB 𝒟 p ε₀ z χ T S g m lam ch zv gv) {a : Fin 𝒜.numCharts} {v : Fin T.numVertices}
    (hv : T.basePoint v ∈ (𝒜.chart a).source) : Tendsto (fun n => (𝒟.metric (z n).time).frame a (zv a v n)) l
      (𝓝 ((𝒟.metric T.configuration.time).frame a (𝒜.chart a (T.basePoint v)))) := by
  have hx : 𝒜.chart a (T.basePoint v) ∈ 𝒜.chartTarget a := (𝒜.chart a).map_source hv
  have hc : ContinuousAt (fun q : ℝ × RealFourSpace => (𝒟.metric q.1).frame a q.2) (T.configuration.time, 𝒜.chart a (T.basePoint v)) :=
    ((𝒟.isSmoothFamily_metric a).continuousOn).continuousAt
      ((isOpen_univ.prod (𝒜.chart a).open_target).mem_nhds ⟨mem_univ _, hx⟩)
  exact hc.tendsto.comp ((tendsto_time H a).prodMk_nhds (tendsto_center_of_mem_source H hv))

theorem frame_injective (a : Fin 𝒜.numCharts) (t : ℝ) {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) : Function.Injective ((𝒟.metric t).frame a x) := by
  obtain ⟨E, hE⟩ := ((𝒟.metric t).frame_isSmoothOn a).isInvertible x hx
  rw [← hE]; exact E.injective

theorem tendsto_scale_ratio_and_rescaling_of_parent (H : TendstoBubbleTreeInAllCharts (P := P) l hB 𝒟 p ε₀ z χ T S g m lam ch zv gv) {a : Fin 𝒜.numCharts} {v u : Fin T.numVertices}
    (hvu : T.parent v = some u) (hv : T.basePoint v ∈ (𝒜.chart a).source) :
    Tendsto (fun n => lam v n / lam u n) l (𝓝 0) ∧ ∃ y : ι → RealFourSpace, Tendsto y l (𝓝 (T.attachingPoint v)) ∧
      ∀ᶠ n in l, zv a v n = rescalingMap ((𝒟.metric (z n).time).frame a) (zv a u n) (lam u n) ((T.changeCharts (ch a)).spinFrame u) (y n) := by
  have h := (H.tendsto_changeCharts a).child_scale_and_centre v u hvu
  have e := chartChoice_eq_of_mem_source H hv
  have hn : T.parent v ≠ none := by simp [hvu]
  simpa [BubbleTree.changeCharts, e, hn] using h

end BubbleTreeSeparation
end MonopoleEquations
