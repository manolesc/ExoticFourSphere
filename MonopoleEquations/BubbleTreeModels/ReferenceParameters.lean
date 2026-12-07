import MonopoleEquations.BubbleTreeModels.EnergySpreadPositivity
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ChartTreeParameters
variable {r s k : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜} {p : ThickeningChoice 𝒜 r s V} {T : BubbleTree B p.numWords k} {𝒟 : DeformationPath B} {ε₀ : ℝ}
  (M : ℝ → CompatibleMetric B) (C : ChartCutoffs 𝒜)

def vertexChart {N : ℕ} (T : BubbleTree B N k) : Fin T.numVertices → Fin 𝒜.numCharts := fun v => (C.exists_mem_source_innerCutoff_pos (T.basePoint v)).choose
omit [MeasurableSpace X] in
theorem basePoint_mem_source_vertexChart_and_innerCutoff_pos {N : ℕ} (T : BubbleTree B N k) (v : Fin T.numVertices) :
    T.basePoint v ∈ (𝒜.chart (vertexChart C T v)).source ∧ 0 < C.innerCutoff (vertexChart C T v) (𝒜.chart (vertexChart C T v) (T.basePoint v)) :=
  (C.exists_mem_source_innerCutoff_pos (T.basePoint v)).choose_spec
theorem isChartAssignment_vertexChart (hT : T.IsAdmissible 𝒟 ε₀) : T.IsChartAssignment (vertexChart C T) := fun v =>
  ⟨(basePoint_mem_source_vertexChart_and_innerCutoff_pos C T v).1, fun u hu => by simp only [vertexChart, (hT.parent_lt_and_basePoint_eq v u hu).2.1]⟩

open Classical in
def chartBasePoint (C' : ChartCutoffs 𝒜) (a : Fin 𝒜.numCharts) : RealFourSpace := if h : ∃ x, x ∈ 𝒜.chartTarget a then (C'.exists_innerCutoff_pos a h).choose else 0
def referenceParameters (C' : ChartCutoffs 𝒜) (σ : BubbleTreeShape 𝒜) (y : Fin σ.numNodes → RealFourSpace) (l : Fin σ.numNodes → ℝ) : σ.ParameterSpace r s :=
  (fun a => (chartBasePoint C' a, 1), fun i => (y i, l i, 1, 1))

omit [MeasurableSpace X] in
theorem outerCutoff_eq_one_of_innerCutoff_pos {a : Fin 𝒜.numCharts} {x : RealFourSpace} (h : 0 < C.innerCutoff a x) : C.outerCutoff a x = 1 :=
  (C.outerCutoff_eventually_eq_one a).self_of_nhdsSet x (subset_tsupport _ h.ne')
omit [MeasurableSpace X] in
theorem mem_chartTarget_of_outerCutoff_ne_zero {a : Fin 𝒜.numCharts} {x : RealFourSpace} (h : C.outerCutoff a x ≠ 0) : x ∈ 𝒜.chartTarget a :=
  (C.hasCompactSupport_outerCutoff a).2 (subset_tsupport _ h)
omit [MeasurableSpace X] in
theorem chartPoint_mem_and_innerCutoff_pos (a : Fin 𝒜.numCharts) (h : ∃ x, x ∈ 𝒜.chartTarget a) : chartBasePoint C a ∈ 𝒜.chartTarget a ∧ 0 < C.innerCutoff a (chartBasePoint C a) := by
  have h1 : 0 < C.innerCutoff a (chartBasePoint C a) := by rw [chartBasePoint, dif_pos h]; exact (C.exists_innerCutoff_pos a h).choose_spec
  exact ⟨mem_chartTarget_of_outerCutoff_ne_zero C (by rw [outerCutoff_eq_one_of_innerCutoff_pos C h1]; exact one_ne_zero), h1⟩

section
variable {ch : Fin T.numVertices → Fin 𝒜.numCharts} {R : ℝ}
omit [MeasurableSpace X] in
theorem parentVertex_toShape (i : Fin T.numVertices) : T.parentVertex (T.toShape ch R) some i = T.parent i := by
  show (T.parent i).bind some = T.parent i
  cases T.parent i <;> rfl
theorem cross_toShape_eq_some (hT : T.IsAdmissible 𝒟 ε₀) (i : Fin T.numVertices) : T.neckCrossingVertex (T.toShape ch R) some i = some i := by
  unfold BubbleTree.neckCrossingVertex
  split_ifs with h
  · rw [parentVertex_toShape] at h
    exact absurd (hT.parent_lt_and_basePoint_eq i i h.symm).1 (lt_irrefl i)
  · exact if_neg h
theorem isAdmissible_toShape (hT : T.IsAdmissible 𝒟 ε₀) : T.IsParentCompatible (T.toShape ch R) some := fun i =>
  Or.inr ⟨i, rfl, (parentVertex_toShape i).symm⟩
theorem scaleRatio_toShape_eq_zero (hT : T.IsAdmissible 𝒟 ε₀) (θ : (T.toShape ch R).ParameterSpace r s) (i : Fin T.numVertices) :
    T.scaleRatio (T.toShape ch R) some θ i = 0 := by
  unfold BubbleTree.scaleRatio
  split_ifs with h
  · rw [parentVertex_toShape] at h
    exact absurd (hT.parent_lt_and_basePoint_eq i i h.symm).1 (lt_irrefl i)
  · rfl
theorem foot_toShape_eq_attachingPointInChart (hT : T.IsAdmissible 𝒟 ε₀) (θ : (T.toShape ch R).ParameterSpace r s) (i : Fin T.numVertices) :
    T.footPoint (T.toShape ch R) some θ i = T.attachingPointInChart (ch i) i := by
  unfold BubbleTree.footPoint
  rw [cross_toShape_eq_some hT]; rfl
theorem neckEnergy_toShape_referenceParameters (hT : T.IsAdmissible 𝒟 ε₀) (y : Fin T.numVertices → RealFourSpace) (l : Fin T.numVertices → ℝ) (i : Fin T.numVertices) :
    T.neckEnergy M C (T.toShape ch R) some (referenceParameters C (T.toShape ch R) y l) i =
      (T.localModel M C (ch i) (T.parent i)).localMass (T.attachingPointInChart (ch i) i) (((T.parent i).map l).getD 1 / R) -
        (T.localModel M C (ch i) (some i)).localMass (y i) (R * l i) := by
  unfold BubbleTree.neckEnergy
  rw [foot_toShape_eq_attachingPointInChart hT, parentVertex_toShape]
  rfl
end

end ChartTreeParameters
end MonopoleEquations
