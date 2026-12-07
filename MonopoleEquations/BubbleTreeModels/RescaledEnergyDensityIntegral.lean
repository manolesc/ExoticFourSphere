import MonopoleEquations.BubbleTreeModels.RescalingMap
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion Uniformity
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace EnergyMeasureConvergence

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X]
  [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜} {hB : GaugeEquivalentOffFinite B B} {𝒟 : DeformationPath B} {p : ThickeningChoice 𝒜 r s V} {ε₀ : ℝ} {k : ℕ} {ι : Type}
  {l : Filter ι} {z : ι → StabilizedConfiguration 𝒜 r s V p.numWords} {χ : ι → Fin k → ThickenedTargetSpace 𝒜 V p.numWords} {T : BubbleTree B p.numWords k} {S : Finset X}
  {g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} {m : X → GaugeFactor r s → ℕ} {lam : Fin T.numVertices → ι → ℝ} {ch : Fin 𝒜.numCharts → Fin T.numVertices → Fin 𝒜.numCharts}
  {zv : Fin 𝒜.numCharts → Fin T.numVertices → ι → RealFourSpace} {gv : Fin 𝒜.numCharts → Fin T.numVertices → ι → RealFourSpace → GaugeAmbientAlgebra r s} {C : ChartCutoffs 𝒜}

theorem norm_spinFrame_changeCharts_eq_one (H : TendstoBubbleTreeInAllCharts (P := P) l hB 𝒟 p ε₀ z χ T S g m lam ch zv gv) {a : Fin 𝒜.numCharts} {v : Fin T.numVertices}
    (hpt : T.basePoint v ∈ (𝒜.chart a).source) :
    ‖((T.changeCharts (ch a)).spinFrame v).1‖ = 1 ∧ ‖((T.changeCharts (ch a)).spinFrame v).2‖ = 1 ∧
      ((T.changeCharts (ch a)).spinFrame v).1 = (T.spinFrame v).1 * (T.chartTransition a v).1 ∧
      ((T.changeCharts (ch a)).spinFrame v).2 = (T.spinFrame v).2 * (T.chartTransition a v).2.1 := by
  have e : ch a v = a := (H.chartChoice_spec a).2 v hpt
  have hsrc := (H.tree_isAdmissible.basePoint_mem_chart_source v).1
  have hov : 𝒜.chart (T.chartIndex v) (T.basePoint v) ∈ 𝒜.overlap (T.chartIndex v) a :=
    ⟨(𝒜.chart _).map_source hsrc, by
      show (𝒜.chart (T.chartIndex v)).symm (𝒜.chart (T.chartIndex v) (T.basePoint v)) ∈ (𝒜.chart a).source
      rw [(𝒜.chart _).left_inv hsrc]; exact hpt⟩
  have hu := norm_eq_one_of_mem_unitary (T.bundle.1.liftedTransition_mem_unitary (T.chartIndex v) a _ hov)
  have hs := H.tree_isAdmissible.norm_spinFrame_eq_one_and_unitary v
  have h1 : ((T.changeCharts (ch a)).spinFrame v).1 = (T.spinFrame v).1 * (T.chartTransition a v).1 := by
    simp only [BubbleTree.changeCharts, BubbleTree.chartTransition, e]
  have h2 : ((T.changeCharts (ch a)).spinFrame v).2 = (T.spinFrame v).2 * (T.chartTransition a v).2.1 := by
    simp only [BubbleTree.changeCharts, BubbleTree.chartTransition, e]
  refine ⟨?_, ?_, h1, h2⟩
  · rw [h1, norm_mul, hs.1, one_mul]; exact hu.1
  · rw [h2, norm_mul, hs.2.1, one_mul]; exact hu.2

theorem tendsto_integral_mul_rescaled_energyDensity (H : TendstoBubbleTreeInAllCharts (P := P) l hB 𝒟 p ε₀ z χ T S g m lam ch zv gv) {a : Fin 𝒜.numCharts} {v : Fin T.numVertices}
    (hpt : T.basePoint v ∈ (𝒜.chart a).source) (Φ : RealFourSpace → ℝ) (hΦ : Continuous Φ) (hΦc : HasCompactSupport Φ) :
    Tendsto (fun n => ∫ y, Φ y * (lam v n ^ 4 * antiSelfDualEnergyDensity ((𝒟.metric (z n).time).frame a) ((z n).configuration.potential a)
      (rescalingMap ((𝒟.metric (z n).time).frame a) (zv a v n) (lam v n) ((T.changeCharts (ch a)).spinFrame v) y))) l
      (𝓝 ((∫ y, Φ y * (T.bubble v).energyDensity y) + ∑ c, if T.parent c = some v then T.descendantEnergy c * Φ (T.attachingPoint c) else 0)) := by
  classical
  have e : ch a v = a := (H.chartChoice_spec a).2 v hpt
  have h := (H.tendsto_changeCharts a).tendsto_rescaled_energy v Φ hΦ hΦc
  rw [show (T.changeCharts (ch a)).chartIndex v = a from e] at h
  convert h using 3
  · rfl
  refine Finset.sum_congr rfl (fun (c : Fin T.numVertices) _ => ?_)
  by_cases hc : T.parent c = some v
  · have hn : T.parent c ≠ none := by rw [hc]; simp
    simp only [BubbleTree.changeCharts, hc, hn, if_true, if_false]
    rfl
  · simp only [BubbleTree.changeCharts, hc, if_false]

end EnergyMeasureConvergence
end MonopoleEquations
