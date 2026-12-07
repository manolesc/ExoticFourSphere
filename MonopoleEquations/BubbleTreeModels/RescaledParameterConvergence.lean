import MonopoleEquations.BubbleTreeModels.NeckCutoffSupport
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace NeckTransitionConvergence
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

theorem tendsto_rescalingMap {ι : Type} {l : Filter ι} {U : Set RealFourSpace} {e : ι → Frame} {e' : Frame} (he : TendstoSmoothLocally l U e e')
    {w : ι → RealFourSpace} {w₀ : RealFourSpace} (hw₀ : w₀ ∈ U) (hw : Tendsto w l (𝓝 w₀)) {lm : ι → ℝ} (hl : Tendsto lm l (𝓝 0))
    (pq : ℍ × ℍ) {Y : ι → RealFourSpace} {Y₀ : RealFourSpace} (hY : Tendsto Y l (𝓝 Y₀)) :
    Tendsto (fun n => rescalingMap (e n) (w n) (lm n) pq (Y n)) l (𝓝 w₀) := by
  have h1 := tendsto_apply_of_tendsto (tendsto_apply_of_tendstoSmoothLocally he hw₀ hw)
    (((leftRightMulCLM (star pq.1) (star pq.2)).continuous.tendsto _).comp hY)
  have h2 := hl.smul h1
  rw [zero_smul] at h2
  simpa [rescalingMap] using hw.add h2

section
variable [MeasurableSpace X] {B : LiftedPrincipalBundle P 𝒜} {hB : GaugeEquivalentOffFinite B B} {𝒟 : DeformationPath B} {p : ThickeningChoice 𝒜 r s V}
  {ε₀ : ℝ} {k : ℕ} {C : ChartCutoffs 𝒜} {ι : Type} {l : Ultrafilter ι} {z : ι → StabilizedConfiguration 𝒜 r s V p.numWords}
  {χ : ι → Fin k → ThickenedTargetSpace 𝒜 V p.numWords} {T : BubbleTree B p.numWords k} {S : Finset X} {g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)}
  {m : X → GaugeFactor r s → ℕ} {lam : Fin T.numVertices → ι → ℝ} {ch : Fin 𝒜.numCharts → Fin T.numVertices → Fin 𝒜.numCharts}
  {zv : Fin 𝒜.numCharts → Fin T.numVertices → ι → RealFourSpace} {gv : Fin 𝒜.numCharts → Fin T.numVertices → ι → RealFourSpace → GaugeAmbientAlgebra r s}
  {σ : BubbleTreeShape 𝒜} {as : Fin σ.numNodes → Option (Fin T.numVertices)} {θ : ι → σ.ParameterSpace r s} {θ₀ : σ.ParameterSpace r s}

theorem tendsto_time (hAll : TendstoBubbleTreeInAllCharts (P := P) (l : Filter ι) hB 𝒟 p ε₀ z χ T S g m lam ch zv gv) (a : Fin 𝒜.numCharts) :
    Tendsto (fun n => (z n).time) (l : Filter ι) (𝓝 T.configuration.time) := (hAll.tendsto_changeCharts a).tendsto_base.tendsto_time

theorem tendstoSmoothLocally_frame (hAll : TendstoBubbleTreeInAllCharts (P := P) (l : Filter ι) hB 𝒟 p ε₀ z χ T S g m lam ch zv gv) (a : Fin 𝒜.numCharts) :
    TendstoSmoothLocally (l : Filter ι) (𝒜.chartTarget a) (fun n => (𝒟.metric (z n).time).frame a) ((𝒟.metric T.configuration.time).frame a) :=
  tendstoSmoothLocally_comp_tendsto (F := fun t x => (𝒟.metric t).frame a x) (𝒜.chart a).open_target (𝒟.isSmoothFamily_metric a) (tendsto_time hAll a)

theorem eventually_contDiffOn_potential (hAll : TendstoBubbleTreeInAllCharts (P := P) (l : Filter ι) hB 𝒟 p ε₀ z χ T S g m lam ch zv gv) (a : Fin 𝒜.numCharts) :
    ∀ᶠ n in (l : Filter ι), ContDiffOn ℝ ∞ ((z n).configuration.potential a) (𝒜.chartTarget a) := by
  filter_upwards [hAll.eventually_trivialTree_isAdmissible] with n hn
  exact hn.isSolution.isSmoothConfiguration.isConnection.smooth a

theorem contDiffOn_limit_potential (hAll : TendstoBubbleTreeInAllCharts (P := P) (l : Filter ι) hB 𝒟 p ε₀ z χ T S g m lam ch zv gv) (a : Fin 𝒜.numCharts) :
    ContDiffOn ℝ ∞ (T.configuration.configuration.potential a) (𝒜.chartTarget a) := hAll.tree_isAdmissible.isSolution.isSmoothConfiguration.isConnection.smooth a

theorem eventually_contDiffOn_coordinatePotential [Fact FieldStrengthPullbackNaturality] (hAll : TendstoBubbleTreeInAllCharts (P := P) (l : Filter ι) hB 𝒟 p ε₀ z χ T S g m lam ch zv gv)
    (a : Fin 𝒜.numCharts) : ∀ᶠ n in (l : Filter ι), ContDiffOn ℝ ∞ (coordinatePotential ((𝒟.metric (z n).time).frame a) ((z n).configuration.potential a)) (𝒜.chartTarget a) := by
  filter_upwards [eventually_contDiffOn_potential hAll a] with n hn
  exact contDiffOn_coordinatePotential ((𝒟.metric (z n).time).frame_isSmoothOn a) hn

theorem contDiffOn_limit_coordinatePotential [Fact FieldStrengthPullbackNaturality] (hAll : TendstoBubbleTreeInAllCharts (P := P) (l : Filter ι) hB 𝒟 p ε₀ z χ T S g m lam ch zv gv)
    (a : Fin 𝒜.numCharts) : ContDiffOn ℝ ∞ (coordinatePotential ((𝒟.metric T.configuration.time).frame a) (T.configuration.configuration.potential a)) (𝒜.chartTarget a) :=
  contDiffOn_coordinatePotential ((𝒟.metric T.configuration.time).frame_isSmoothOn a) (contDiffOn_limit_potential hAll a)

theorem tendsto_parameters_of_vertex_eq_none (hΘ : TendstoShapeParameters (l : Filter ι) 𝒟 z T g lam ch zv gv σ as θ θ₀) {j : Fin σ.numNodes} (h : as j = none) :
    0 < (θ₀.2 j).2.1 ∧ Tendsto (fun n => (((θ n).2 j).1, ((θ n).2 j).2.1, ((θ n).2 j).2.2.1)) (l : Filter ι)
      (𝓝 ((θ₀.2 j).1, (θ₀.2 j).2.1, (θ₀.2 j).2.2.1)) ∧
    Tendsto (fun n => g n (σ.chartIndex j) ((θ n).2 j).1 * ((θ n).2 j).2.2.2.1) (l : Filter ι) (𝓝 (θ₀.2 j).2.2.2.1) := by
  have := hΘ.2 j; rw [h] at this; exact this

theorem tendsto_rescaled_parameters_of_vertex_eq_some (hΘ : TendstoShapeParameters (l : Filter ι) 𝒟 z T g lam ch zv gv σ as θ θ₀) {j : Fin σ.numNodes} {v : Fin T.numVertices}
    (h : as j = some v) : T.basePoint v ∈ (𝒜.chart (σ.chartIndex j)).source ∧ 0 < (θ₀.2 j).2.1 ∧ ∃ Y : ι → RealFourSpace,
      (∀ᶠ n in (l : Filter ι), ((θ n).2 j).1 = rescalingMap ((𝒟.metric (z n).time).frame (σ.chartIndex j)) (zv (σ.chartIndex j) v n) (lam v n)
        ((T.changeCharts (ch (σ.chartIndex j))).spinFrame v) (Y n)) ∧
      Tendsto (fun n => (Y n, ((θ n).2 j).2.1 / lam v n, ((θ n).2 j).2.2.1)) (l : Filter ι)
        (𝓝 ((θ₀.2 j).1, (θ₀.2 j).2.1, (θ₀.2 j).2.2.1)) ∧
      Tendsto (fun n => gv (σ.chartIndex j) v n (Y n) * ((θ n).2 j).2.2.2.1) (l : Filter ι) (𝓝 (θ₀.2 j).2.2.2.1) := by
  have := hΘ.2 j; rw [h] at this; exact this

theorem tendsto_bubbleCenter (hAll : TendstoBubbleTreeInAllCharts (P := P) (l : Filter ι) hB 𝒟 p ε₀ z χ T S g m lam ch zv gv) {a : Fin 𝒜.numCharts}
    {v : Fin T.numVertices} (hv : T.basePoint v ∈ (𝒜.chart a).source) :
    Tendsto (zv a v) (l : Filter ι) (𝓝 (𝒜.chart a (T.basePoint v))) := by
  have := ((hAll.tendsto_changeCharts a).scale_pos_and_tendsto v).2.2
  have hc : (T.changeCharts (ch a)).chartIndex v = a := (hAll.chartChoice_spec a).2 v hv
  rw [hc] at this; exact this

theorem exists_tendsto_node_basePoint (hAll : TendstoBubbleTreeInAllCharts (P := P) (l : Filter ι) hB 𝒟 p ε₀ z χ T S g m lam ch zv gv)
    (hΘ : TendstoShapeParameters (l : Filter ι) 𝒟 z T g lam ch zv gv σ as θ θ₀) (hw : T.weightDensity 𝒟.metric C σ as θ₀ ε₀ ≠ 0)
    (j : Fin σ.numNodes) : ∃ q, C.innerCutoff (σ.chartIndex j) q ≠ 0 ∧ Tendsto (fun n => ((θ n).2 j).1) (l : Filter ι) (𝓝 q) := by
  rcases h : as j with _ | v
  · obtain ⟨-, h1, -⟩ := tendsto_parameters_of_vertex_eq_none hΘ h
    refine ⟨(θ₀.2 j).1, ?_, h1.fst_nhds⟩
    have := localModel_innerCutoff_ne_zero_of_weightDensity_ne_zero hw j; rw [h] at this; exact this
  · obtain ⟨hv, -, Y, hY, h1, -⟩ := tendsto_rescaled_parameters_of_vertex_eq_some hΘ h
    have hr := localModel_innerCutoff_ne_zero_of_weightDensity_ne_zero hw j; rw [h] at hr
    refine ⟨_, (basePoint_mem_source_of_localModel_innerCutoff_ne_zero hr).2, ?_⟩
    have hq := (mem_chartTarget_and_eventually_outerCutoff_eq_one (basePoint_mem_source_of_localModel_innerCutoff_ne_zero hr).2).1
    refine (tendsto_rescalingMap (tendstoSmoothLocally_frame hAll _) hq (tendsto_bubbleCenter hAll hv) ((hAll.tendsto_changeCharts (σ.chartIndex j)).scale_pos_and_tendsto v).2.1
      ((T.changeCharts (ch (σ.chartIndex j))).spinFrame v) h1.fst_nhds).congr' ?_
    filter_upwards [hY] with n hn; exact hn.symm

theorem exists_tendsto_parentBasePoint (hAll : TendstoBubbleTreeInAllCharts (P := P) (l : Filter ι) hB 𝒟 p ε₀ z χ T S g m lam ch zv gv) (hσ : σ.IsAdmissible)
    (hΘ : TendstoShapeParameters (l : Filter ι) 𝒟 z T g lam ch zv gv σ as θ θ₀) (hw : T.weightDensity 𝒟.metric C σ as θ₀ ε₀ ≠ 0)
    (i : Fin σ.numNodes) : ∃ q, C.innerCutoff (σ.chartIndex i) q ≠ 0 ∧ Tendsto (fun n => BubbleTree.parentBasePoint σ (θ n) i) (l : Filter ι) (𝓝 q) := by
  rcases h : σ.parent i with _ | j
  · have e : ∀ θ : σ.ParameterSpace r s, BubbleTree.parentBasePoint σ θ i = (θ.1 (σ.chartIndex i)).1 := fun θ => by simp [BubbleTree.parentBasePoint, h]
    simp only [e]
    obtain ⟨q, hq, -⟩ := exists_tendsto_node_basePoint hAll hΘ hw i
    exact ⟨_, innerCutoff_ne_zero_of_weightDensity_ne_zero hw _ ⟨q, (mem_chartTarget_and_eventually_outerCutoff_eq_one hq).1⟩, (hΘ.1 _).1⟩
  · have e : ∀ θ : σ.ParameterSpace r s, BubbleTree.parentBasePoint σ θ i = (θ.2 j).1 := fun θ => by simp [BubbleTree.parentBasePoint, h]
    simp only [e]
    rw [(hσ.2 i j h).2]
    exact exists_tendsto_node_basePoint hAll hΘ hw j
end

end NeckTransitionConvergence
end MonopoleEquations
