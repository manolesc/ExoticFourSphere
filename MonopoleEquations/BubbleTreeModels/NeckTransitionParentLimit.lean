import MonopoleEquations.BubbleTreeModels.NeckTransitionUnitaryLimits
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace NeckTransitionConvergence
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

section
variable [MeasurableSpace X] {B : LiftedPrincipalBundle P 𝒜} {hB : GaugeEquivalentOffFinite B B} {𝒟 : DeformationPath B} {p : ThickeningChoice 𝒜 r s V}
  {ε₀ : ℝ} {k : ℕ} {C : ChartCutoffs 𝒜} {ι : Type} {l : Ultrafilter ι} {z : ι → StabilizedConfiguration 𝒜 r s V p.numWords}
  {χ : ι → Fin k → ThickenedTargetSpace 𝒜 V p.numWords} {T : BubbleTree B p.numWords k} {S : Finset X} {g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)}
  {m : X → GaugeFactor r s → ℕ} {lam : Fin T.numVertices → ι → ℝ} {ch : Fin 𝒜.numCharts → Fin T.numVertices → Fin 𝒜.numCharts}
  {zv : Fin 𝒜.numCharts → Fin T.numVertices → ι → RealFourSpace} {gv : Fin 𝒜.numCharts → Fin T.numVertices → ι → RealFourSpace → GaugeAmbientAlgebra r s}
  {σ : BubbleTreeShape 𝒜} {as : Fin σ.numNodes → Option (Fin T.numVertices)} {θ : ι → σ.ParameterSpace r s} {θ₀ : σ.ParameterSpace r s}

theorem tendsto_parent_of_parentVertex_eq_none (hAll : TendstoBubbleTreeInAllCharts (P := P) (l : Filter ι) hB 𝒟 p ε₀ z χ T S g m lam ch zv gv) (hσ : σ.IsAdmissible)
    (hΘ : TendstoShapeParameters (l : Filter ι) 𝒟 z T g lam ch zv gv σ as θ θ₀) (hw : T.weightDensity 𝒟.metric C σ as θ₀ ε₀ ≠ 0)
    {i : Fin σ.numNodes} (h : T.parentVertex σ as i = none) :
    Tendsto (fun n => BubbleTree.parentBasePoint σ (θ n) i) (l : Filter ι) (𝓝 (BubbleTree.parentBasePoint σ θ₀ i)) ∧
    C.innerCutoff (σ.chartIndex i) (BubbleTree.parentBasePoint σ θ₀ i) ≠ 0 ∧
    Tendsto (fun n => BubbleTree.parentScale σ (θ n) i) (l : Filter ι) (𝓝 (BubbleTree.parentScale σ θ₀ i)) ∧ 0 < BubbleTree.parentScale σ θ₀ i ∧
    Tendsto (fun n => g n (σ.chartIndex i) (BubbleTree.parentBasePoint σ (θ n) i) * (BubbleTree.parentFrame σ (θ n) i).1) (l : Filter ι)
      (𝓝 (BubbleTree.parentFrame σ θ₀ i).1) := by
  rcases hj : σ.parent i with _ | j
  · have e1 : ∀ θ : σ.ParameterSpace r s, BubbleTree.parentBasePoint σ θ i = (θ.1 (σ.chartIndex i)).1 := fun θ => by simp [BubbleTree.parentBasePoint, hj]
    have e2 : ∀ θ : σ.ParameterSpace r s, BubbleTree.parentScale σ θ i = 1 := fun θ => by simp [BubbleTree.parentScale, hj]
    have e3 : ∀ θ : σ.ParameterSpace r s, BubbleTree.parentFrame σ θ i = (θ.1 (σ.chartIndex i)).2 := fun θ => by simp [BubbleTree.parentFrame, hj]
    simp only [e1, e2, e3]
    obtain ⟨q, hq, -⟩ := exists_tendsto_node_basePoint hAll hΘ hw i
    have hb := innerCutoff_ne_zero_of_weightDensity_ne_zero hw _ ⟨q, (mem_chartTarget_and_eventually_outerCutoff_eq_one hq).1⟩
    exact ⟨(hΘ.1 _).1, hb, tendsto_const_nhds, one_pos, (hΘ.1 _).2 (mem_chartTarget_and_eventually_outerCutoff_eq_one hb).1⟩
  · have e1 : ∀ θ : σ.ParameterSpace r s, BubbleTree.parentBasePoint σ θ i = (θ.2 j).1 := fun θ => by simp [BubbleTree.parentBasePoint, hj]
    have e2 : ∀ θ : σ.ParameterSpace r s, BubbleTree.parentScale σ θ i = (θ.2 j).2.1 := fun θ => by simp [BubbleTree.parentScale, hj]
    have e3 : ∀ θ : σ.ParameterSpace r s, BubbleTree.parentFrame σ θ i = (θ.2 j).2.2.2 := fun θ => by simp [BubbleTree.parentFrame, hj]
    have hn : as j = none := by simpa [BubbleTree.parentVertex, hj] using h
    simp only [e1, e2, e3]
    rw [(hσ.2 i j hj).2]
    obtain ⟨h0, h1, h2⟩ := tendsto_parameters_of_vertex_eq_none hΘ hn
    have hr := localModel_innerCutoff_ne_zero_of_weightDensity_ne_zero hw j
    rw [hn] at hr
    exact ⟨h1.fst_nhds, hr, h1.snd_nhds.fst_nhds, h0, h2⟩

theorem tendsto_parent_of_parentVertex_eq_some (hσ : σ.IsAdmissible) (hΘ : TendstoShapeParameters (l : Filter ι) 𝒟 z T g lam ch zv gv σ as θ θ₀)
    {i : Fin σ.numNodes} {u : Fin T.numVertices} (h : T.parentVertex σ as i = some u) :
    T.basePoint u ∈ (𝒜.chart (σ.chartIndex i)).source ∧ 0 < BubbleTree.parentScale σ θ₀ i ∧ ∃ Y' : ι → RealFourSpace,
      (∀ᶠ n in (l : Filter ι), BubbleTree.parentBasePoint σ (θ n) i = rescalingMap ((𝒟.metric (z n).time).frame (σ.chartIndex i)) (zv (σ.chartIndex i) u n)
        (lam u n) ((T.changeCharts (ch (σ.chartIndex i))).spinFrame u) (Y' n)) ∧
      Tendsto Y' (l : Filter ι) (𝓝 (BubbleTree.parentBasePoint σ θ₀ i)) ∧
      Tendsto (fun n => BubbleTree.parentScale σ (θ n) i / lam u n) (l : Filter ι) (𝓝 (BubbleTree.parentScale σ θ₀ i)) ∧
      Tendsto (fun n => gv (σ.chartIndex i) u n (Y' n) * (BubbleTree.parentFrame σ (θ n) i).1) (l : Filter ι)
        (𝓝 (BubbleTree.parentFrame σ θ₀ i).1) := by
  rcases hj : σ.parent i with _ | j
  · simp [BubbleTree.parentVertex, hj] at h
  · have e1 : ∀ θ : σ.ParameterSpace r s, BubbleTree.parentBasePoint σ θ i = (θ.2 j).1 := fun θ => by simp [BubbleTree.parentBasePoint, hj]
    have e2 : ∀ θ : σ.ParameterSpace r s, BubbleTree.parentScale σ θ i = (θ.2 j).2.1 := fun θ => by simp [BubbleTree.parentScale, hj]
    have e3 : ∀ θ : σ.ParameterSpace r s, BubbleTree.parentFrame σ θ i = (θ.2 j).2.2.2 := fun θ => by simp [BubbleTree.parentFrame, hj]
    have hn : as j = some u := by simpa [BubbleTree.parentVertex, hj] using h
    simp only [e1, e2, e3]
    rw [(hσ.2 i j hj).2]
    obtain ⟨hu, h0, Y', hY, h1, h2⟩ := tendsto_rescaled_parameters_of_vertex_eq_some hΘ hn
    exact ⟨hu, h0, Y', hY, h1.fst_nhds, h1.snd_nhds.fst_nhds, h2⟩
end

end NeckTransitionConvergence
end MonopoleEquations
