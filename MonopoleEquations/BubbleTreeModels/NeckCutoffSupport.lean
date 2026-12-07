import MonopoleEquations.BubbleTreeModels.LinkMapsAndOpenConullSets
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace NeckTransitionConvergence
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜} {N k : ℕ} (T : BubbleTree B N k) (M : ℝ → CompatibleMetric B) (C : ChartCutoffs 𝒜) (σ : BubbleTreeShape 𝒜)

theorem parentVertex_none (i : Fin σ.numNodes) : T.parentVertex σ (fun _ => none) i = none := by
  unfold BubbleTree.parentVertex; cases σ.parent i <;> rfl

theorem neckCrossingVertex_none (i : Fin σ.numNodes) : T.neckCrossingVertex σ (fun _ => none) i = none := by
  unfold BubbleTree.neckCrossingVertex; rw [parentVertex_none]; simp

theorem neckGaugeTransition_of_crossing_eq_none (as : Fin σ.numNodes → Option (Fin T.numVertices)) (θ : σ.ParameterSpace r s) (i : Fin σ.numNodes) (h : T.neckCrossingVertex σ as i = none)
    (z : RealFourSpace) : T.neckGaugeTransition M C σ as θ i z =
    linkAtScaledPoint (T.localModel M C (σ.chartIndex i) (as i)).potential (T.localModel M C (σ.chartIndex i) (as i)).frame (T.localModel M C (σ.chartIndex i) (as i)).outerCutoff
      (θ.2 i).1 (θ.2 i).2.1 ((θ.2 i).2.2.1.1.1 0) (θ.2 i).2.2.2.1 (BubbleTree.parentBasePoint σ θ i) (BubbleTree.parentFrame σ θ i).1
      (√(BubbleTree.parentScale σ θ i / (θ.2 i).2.1)) z := by
  unfold BubbleTree.neckGaugeTransition; rw [h]; rfl

theorem neckGaugeTransition_of_crossing_eq_some (as : Fin σ.numNodes → Option (Fin T.numVertices)) (θ : σ.ParameterSpace r s) (i : Fin σ.numNodes) {c : Fin T.numVertices}
    (h : T.neckCrossingVertex σ as i = some c) (z : RealFourSpace) : T.neckGaugeTransition M C σ as θ i z =
    star (θ.2 i).2.2.2.1 * (T.bubble c).transportFromInfinity (θ.2 i).1
      (‖z‖⁻¹ • (T.localModel M C (σ.chartIndex i) (as i)).frame 0 (leftRightMulCLM ((θ.2 i).2.2.1.1.1 0) 1 z)) *
      star (T.gaugeIdentificationInChart (σ.chartIndex i) c) *
      (T.localModel M C (σ.chartIndex i) (T.parentVertex σ as i)).radialGauge (BubbleTree.parentBasePoint σ θ i) (BubbleTree.parentFrame σ θ i) (T.attachingPointInChart (σ.chartIndex i) c) := by
  unfold BubbleTree.neckGaugeTransition; rw [h]

variable {T M C σ}
theorem isAdmissible_of_weightDensity_ne_zero {as : Fin σ.numNodes → Option (Fin T.numVertices)} {θ : σ.ParameterSpace r s} {ε₀ : ℝ} (h : T.weightDensity M C σ as θ ε₀ ≠ 0) :
    T.IsParentCompatible σ as := by
  unfold BubbleTree.weightDensity at h
  split_ifs at h with hA
  · exact hA
  · exact absurd rfl h

theorem localModel_innerCutoff_ne_zero_of_weightDensity_ne_zero {as : Fin σ.numNodes → Option (Fin T.numVertices)} {θ : σ.ParameterSpace r s} {ε₀ : ℝ} (h : T.weightDensity M C σ as θ ε₀ ≠ 0)
    (i : Fin σ.numNodes) : (T.localModel M C (σ.chartIndex i) (as i)).innerCutoff (θ.2 i).1 ≠ 0 := by
  unfold BubbleTree.weightDensity at h; split_ifs at h with hA
  · have h2 := (Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul h)) i (Finset.mem_univ _)
    exact left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
      (left_ne_zero_of_mul h2))))
  · exact absurd rfl h

theorem innerCutoff_ne_zero_of_weightDensity_ne_zero {as : Fin σ.numNodes → Option (Fin T.numVertices)} {θ : σ.ParameterSpace r s} {ε₀ : ℝ} (h : T.weightDensity M C σ as θ ε₀ ≠ 0)
    (a : Fin 𝒜.numCharts) (ha : ∃ x, x ∈ 𝒜.chartTarget a) : C.innerCutoff a (θ.1 a).1 ≠ 0 := by
  unfold BubbleTree.weightDensity at h; split_ifs at h with hA
  · have h2 := (Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul h)) a (Finset.mem_univ _)
    simpa [ha] using h2
  · exact absurd rfl h

theorem mem_chartTarget_and_eventually_outerCutoff_eq_one {a : Fin 𝒜.numCharts} {x : RealFourSpace} (h : C.innerCutoff a x ≠ 0) : x ∈ 𝒜.chartTarget a ∧ ∀ᶠ y in 𝓝 x, C.outerCutoff a y = 1 := by
  have h1 : ∀ᶠ y in 𝓝 x, C.outerCutoff a y = 1 :=
    nhds_le_nhdsSet (subset_tsupport _ h) (C.outerCutoff_eventually_eq_one a)
  refine ⟨(C.hasCompactSupport_outerCutoff a).2 (subset_tsupport _ ?_), h1⟩
  rw [Function.mem_support, h1.self_of_nhds]; exact one_ne_zero

theorem basePoint_mem_source_of_localModel_innerCutoff_ne_zero {a : Fin 𝒜.numCharts} {v : Fin T.numVertices} {y : RealFourSpace} (h : (T.localModel M C a (some v)).innerCutoff y ≠ 0) :
    T.basePoint v ∈ (𝒜.chart a).source ∧ C.innerCutoff a (𝒜.chart a (T.basePoint v)) ≠ 0 := by
  simp only [BubbleTree.localModel] at h
  split_ifs at h with hv
  · exact ⟨hv, h⟩
  · exact absurd rfl h

end NeckTransitionConvergence
end MonopoleEquations
