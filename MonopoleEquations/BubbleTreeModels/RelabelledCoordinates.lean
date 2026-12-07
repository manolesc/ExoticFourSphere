import MonopoleEquations.BubbleTreeModels.VertexSimilarityTreeShape
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace TreeReconstruction
variable {r s : ℕ}
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜} {k : ℕ} [MeasurableSpace X] {p : ThickeningChoice 𝒜 r s V}

structure RelabelledCoordinatesAgree (𝒟 : DeformationPath B) (ε₀ : ℝ) (T : BubbleTree B p.numWords k) (C : ChartCutoffs 𝒜) (ch : Fin T.numVertices → Fin 𝒜.numCharts) (R : ℝ)
    (b : Fin T.numVertices → Fin T.numVertices) (θ θ₀ : (treeShape T ch R).ParameterSpace r s) : Prop where
  isAdmissible : T.IsAdmissible 𝒟 ε₀
  isChartAssignment : T.IsChartAssignment ch
  scale_pos : ∀ i, 0 < (θ.2 i).2.1
  scale_pos_reference : ∀ i, 0 < (θ₀.2 i).2.1
  some_ne_parentVertex : ∀ i, some (b i) ≠ T.parentVertex (treeShape T ch R) (fun i => some (b i)) i
  parent_relabel : ∀ i, T.parent (b i) = (T.parent i).map b
  basePoint_mem_source : ∀ i, T.basePoint (b i) ∈ (𝒜.chart (ch i)).source
  evalCoordinate_eq : ∀ c : FrameInvariantCoordinate (treeShape T ch R) r s V, c.IsAdmissible →
    T.evalCoordinate 𝒟.metric C (treeShape T ch R) (fun i => some (b i)) θ c = T.evalCoordinate 𝒟.metric C (treeShape T ch R) (fun i => some (id i)) θ₀ c

theorem parentVertex_ne_self {𝒟 : DeformationPath B} {ε₀ : ℝ} {T : BubbleTree B p.numWords k} (h : T.IsAdmissible 𝒟 ε₀) (ch : Fin T.numVertices → Fin 𝒜.numCharts) (R : ℝ)
    (i : Fin T.numVertices) : some (id i) ≠ T.parentVertex (treeShape T ch R) (fun i => some (id i)) i := by
  intro e
  simp only [BubbleTree.parentVertex, id] at e
  cases hp : T.parent i with
  | none => simp [hp] at e
  | some j =>
    simp only [hp, Option.bind_some, Option.some.injEq] at e
    exact (h.parent_lt_and_basePoint_eq i j hp).1.ne e.symm

def vertexSimilarity (T : BubbleTree B p.numWords k) (ch : Fin T.numVertices → Fin 𝒜.numCharts) (R : ℝ) (b : Fin T.numVertices → Fin T.numVertices)
    (θ θ₀ : (treeShape T ch R).ParameterSpace r s) (v : Fin T.numVertices) : RealFourSpace × ℝ × ℍ :=
  relativeSimilarity (θ.2 v).1 (θ₀.2 v).1 (θ.2 v).2.1 (θ₀.2 v).2.1 (vertexLeftSpin T (ch v) (b v) (θ.2 v)) (vertexLeftSpin T (ch v) v (θ₀.2 v))
def vertexGaugeChange (M : ℝ → CompatibleMetric B) (T : BubbleTree B p.numWords k) (C : ChartCutoffs 𝒜) (ch : Fin T.numVertices → Fin 𝒜.numCharts) (R : ℝ)
    (b : Fin T.numVertices → Fin T.numVertices) (θ θ₀ : (treeShape T ch R).ParameterSpace r s) (v : Fin T.numVertices) (y : RealFourSpace) : GaugeAmbientAlgebra r s :=
  (T.localModel M C (ch v) (some v)).radialGauge (θ₀.2 v).1 (θ₀.2 v).2.2.2 y *
    star ((T.localModel M C (ch v) (some (b v))).radialGauge (θ.2 v).1 (θ.2 v).2.2.2 (similarityMap (vertexSimilarity T ch R b θ θ₀ v) y))

namespace RelabelledCoordinatesAgree
variable {𝒟 : DeformationPath B} {ε₀ : ℝ} {T : BubbleTree B p.numWords k} {C : ChartCutoffs 𝒜} {ch : Fin T.numVertices → Fin 𝒜.numCharts} {R : ℝ}
  {b : Fin T.numVertices → Fin T.numVertices} {θ θ₀ : (treeShape T ch R).ParameterSpace r s} (D : RelabelledCoordinatesAgree 𝒟 ε₀ T C ch R b θ θ₀)
include D

theorem eq_self_of_parent_eq_none {v : Fin T.numVertices} (h : T.parent v = none) : b v = v := by
  have h' : T.parent (b v) = none := by rw [D.parent_relabel, h]; rfl
  have e : T.attachingPointInChart (ch v) (b v) = T.attachingPointInChart (ch v) v := by
    ext m
    have := D.evalCoordinate_eq (.position v m) trivial
    rwa [evalCoordinate_position_of_parent_eq_none T _ C ch R θ (D.some_ne_parentVertex v) h, evalCoordinate_position_of_parent_eq_none T _ C ch R θ₀ (parentVertex_ne_self D.isAdmissible ch R v) h] at this
  simp only [BubbleTree.attachingPointInChart, h, h', if_true] at e
  have e2 := (𝒜.chart (ch v)).injOn (D.basePoint_mem_source v) (D.isChartAssignment v).1 e
  by_contra hn
  exact (D.isAdmissible.siblings_separated _ _ hn (h'.trans h.symm)).1 h' e2

theorem basePoint_chartIndex_spinFrame_relabel_eq (v : Fin T.numVertices) : T.basePoint (b v) = T.basePoint v ∧ T.chartIndex (b v) = T.chartIndex v ∧ (T.spinFrame (b v)).2 = (T.spinFrame v).2 ∧
    ch (b v) = ch v := by
  induction v using WellFoundedLT.induction with
  | ind v ih =>
    cases h : T.parent v with
    | none => rw [D.eq_self_of_parent_eq_none h]; exact ⟨rfl, rfl, rfl, rfl⟩
    | some u =>
      have h' : T.parent (b v) = some (b u) := by rw [D.parent_relabel, h]; rfl
      obtain ⟨l, a1, a2, a3⟩ := D.isAdmissible.parent_lt_and_basePoint_eq v u h
      obtain ⟨-, b1, b2, b3⟩ := D.isAdmissible.parent_lt_and_basePoint_eq _ _ h'
      obtain ⟨c1, c2, c3, c4⟩ := ih u l
      exact ⟨by rw [b1, c1, a1], by rw [b2, c2, a2], by rw [b3, c3, a3],
        by rw [(D.isChartAssignment _).2 _ h', c4, (D.isChartAssignment _).2 _ h]⟩

theorem chartTransition_relabel (a : Fin 𝒜.numCharts) (v : Fin T.numVertices) : T.chartTransition a (b v) = T.chartTransition a v := by
  simp only [BubbleTree.chartTransition]; rw [(D.basePoint_chartIndex_spinFrame_relabel_eq v).1, (D.basePoint_chartIndex_spinFrame_relabel_eq v).2.1]
theorem vertexRightSpin_relabel (a : Fin 𝒜.numCharts) (v : Fin T.numVertices) : vertexRightSpin T a (b v) = vertexRightSpin T a v := by
  simp only [vertexRightSpin, D.chartTransition_relabel, (D.basePoint_chartIndex_spinFrame_relabel_eq v).2.2.1]
theorem norm_vertexLeftSpin_eq_one_and_norm_vertexRightSpin_eq_one (v : Fin T.numVertices) : ‖vertexLeftSpin T (ch v) v (θ₀.2 v)‖ = 1 ∧ ‖vertexRightSpin T (ch v) v‖ = 1 :=
  norm_vertexLeftSpin_and_vertexRightSpin_eq_one T (D.isAdmissible.basePoint_mem_chart_source v).1 (D.isChartAssignment v).1 (D.isAdmissible.norm_spinFrame_eq_one_and_unitary v).1 (D.isAdmissible.norm_spinFrame_eq_one_and_unitary v).2.1 _
theorem norm_vertexLeftSpin_relabel_eq_one (v : Fin T.numVertices) : ‖vertexLeftSpin T (ch v) (b v) (θ.2 v)‖ = 1 :=
  (norm_vertexLeftSpin_and_vertexRightSpin_eq_one T (D.isAdmissible.basePoint_mem_chart_source _).1 (D.basePoint_mem_source v) (D.isAdmissible.norm_spinFrame_eq_one_and_unitary _).1 (D.isAdmissible.norm_spinFrame_eq_one_and_unitary _).2.1 _).1
theorem vertexSimilarity_scale_pos (v : Fin T.numVertices) : 0 < (vertexSimilarity T ch R b θ θ₀ v).2.1 := div_pos (D.scale_pos v) (D.scale_pos_reference v)
theorem norm_vertexSimilarity_rotation_eq_one (v : Fin T.numVertices) : ‖(vertexSimilarity T ch R b θ θ₀ v).2.2‖ = 1 := by
  simp [vertexSimilarity, relativeSimilarity, D.norm_vertexLeftSpin_relabel_eq_one v, (D.norm_vertexLeftSpin_eq_one_and_norm_vertexRightSpin_eq_one v).1]

variable [Fact LeftRightMulIsDoubleCover]
theorem similarityMap_vertexSimilarity_affineChart (v : Fin T.numVertices) (z : RealFourSpace) : similarityMap (vertexSimilarity T ch R b θ θ₀ v) ((T.localModel 𝒟.metric C (ch v) (some v)).affineChart (θ₀.2 v) z) =
    (T.localModel 𝒟.metric C (ch v) (some (b v))).affineChart (θ.2 v) z := by
  rw [localModel_chartMap_vertex_eq, localModel_chartMap_vertex_eq, D.vertexRightSpin_relabel, vertexSimilarity, similarityMap_relativeSimilarity_apply _ _ _ (D.scale_pos_reference v) _ _ (D.norm_vertexLeftSpin_eq_one_and_norm_vertexRightSpin_eq_one v).1]
theorem exists_affineChart_eq (v : Fin T.numVertices) (y : RealFourSpace) : ∃ z, (T.localModel 𝒟.metric C (ch v) (some v)).affineChart (θ₀.2 v) z = y :=
  ⟨_, by rw [localModel_chartMap_vertex_eq, smul_leftRightMulCLM_inverse_apply (D.norm_vertexLeftSpin_eq_one_and_norm_vertexRightSpin_eq_one v).1 (D.norm_vertexLeftSpin_eq_one_and_norm_vertexRightSpin_eq_one v).2 (D.scale_pos_reference v) (y - (θ₀.2 v).1), add_sub_cancel]⟩

theorem attachingPoint_relabel_eq_similarityMap {c v : Fin T.numVertices} (h : T.parent c = some v) :
    T.attachingPoint (b c) = similarityMap (vertexSimilarity T ch R b θ θ₀ v) (T.attachingPoint c) := by
  have h' : T.parent (b c) = some (b v) := by rw [D.parent_relabel, h]; rfl
  have e : ((T.localModel 𝒟.metric C (ch c) (some (b v))).linearPart (θ.2 v)).inverse (T.attachingPointInChart (ch c) (b c) - (θ.2 v).1) =
      ((T.localModel 𝒟.metric C (ch c) (some v)).linearPart (θ₀.2 v)).inverse (T.attachingPointInChart (ch c) c - (θ₀.2 v).1) := by
    ext m
    have := D.evalCoordinate_eq (.position c m) trivial
    rwa [evalCoordinate_position_of_parent_eq_some T _ C ch R θ (D.some_ne_parentVertex c) h, evalCoordinate_position_of_parent_eq_some T _ C ch R θ₀ (parentVertex_ne_self D.isAdmissible ch R c) h] at this
  simp only [BubbleTree.attachingPointInChart, h, h', reduceCtorEq, if_false, (D.isChartAssignment c).2 v h, localModel_linearPart_vertex_eq] at e
  have e1 := smul_leftRightMulCLM_inverse_apply (D.norm_vertexLeftSpin_eq_one_and_norm_vertexRightSpin_eq_one v).1 (D.norm_vertexLeftSpin_eq_one_and_norm_vertexRightSpin_eq_one v).2 (D.scale_pos_reference v) (T.attachingPoint c - (θ₀.2 v).1)
  have e2 := smul_leftRightMulCLM_inverse_apply (D.norm_vertexLeftSpin_relabel_eq_one v) (D.vertexRightSpin_relabel _ v ▸ (D.norm_vertexLeftSpin_eq_one_and_norm_vertexRightSpin_eq_one v).2) (D.scale_pos v) (T.attachingPoint (b c) - (θ.2 v).1)
  have e3 := D.similarityMap_vertexSimilarity_affineChart v (((θ₀.2 v).2.1 • leftRightMulCLM (vertexLeftSpin T (ch v) v (θ₀.2 v)) (vertexRightSpin T (ch v) v)).inverse
    (T.attachingPoint c - (θ₀.2 v).1))
  rw [localModel_chartMap_vertex_eq, localModel_chartMap_vertex_eq, e1, ← e, e2, add_sub_cancel, add_sub_cancel] at e3
  exact e3.symm

theorem inj : Function.Injective b := by
  intro v
  induction v using WellFoundedLT.induction with
  | ind v ih =>
    intro w e
    have hp : (T.parent v).map b = (T.parent w).map b := by rw [← D.parent_relabel, ← D.parent_relabel, e]
    cases h : T.parent v with
    | none =>
      have h' : T.parent w = none := by simpa [h] using hp.symm
      rw [← D.eq_self_of_parent_eq_none h, ← D.eq_self_of_parent_eq_none h', e]
    | some u =>
      cases h' : T.parent w with
      | none => simp [h, h'] at hp
      | some u' =>
        have : u = u' := ih u (D.isAdmissible.parent_lt_and_basePoint_eq v u h).1 (by simpa [h, h'] using hp)
        subst this
        have e2 := similarityMap_injective (D.vertexSimilarity_scale_pos u) (D.norm_vertexSimilarity_rotation_eq_one u) ((D.attachingPoint_relabel_eq_similarityMap h).symm.trans (e ▸ D.attachingPoint_relabel_eq_similarityMap h'))
        by_contra hn
        exact (D.isAdmissible.siblings_separated _ _ hn (h.trans h'.symm)).2 (by simp [h]) e2

variable [Fact SegmentTransportProperties]
omit [Fact LeftRightMulIsDoubleCover] in
theorem isSmoothUnitaryOn_localRadialGauge (a : Fin 𝒜.numCharts) (v : Fin T.numVertices) (y : RealFourSpace) (g : GaugeGroup r s) :
    IsSmoothUnitaryOn ((T.localModel 𝒟.metric C a (some v)).radialGauge y g) univ :=
  isSmoothUnitaryOn_radialGauge isOpen_univ convex_univ (D.isAdmissible.bubble_isInstanton v).contDiff_potential.contDiffOn (mem_univ _) g

omit [Fact LeftRightMulIsDoubleCover] in
theorem isSmoothUnitaryOn_vertexGaugeChange (v : Fin T.numVertices) : IsSmoothUnitaryOn (vertexGaugeChange 𝒟.metric T C ch R b θ θ₀ v) univ := by
  refine ⟨(D.isSmoothUnitaryOn_localRadialGauge _ _ _ _).contDiffOn.mul (contDiffOn_star ?_), fun x _ =>
    mul_mem ((D.isSmoothUnitaryOn_localRadialGauge _ _ _ _).mem_unitary x trivial) (Unitary.star_mem ((D.isSmoothUnitaryOn_localRadialGauge _ _ _ _).mem_unitary _ trivial))⟩
  refine (D.isSmoothUnitaryOn_localRadialGauge _ _ _ _).contDiffOn.comp (ContDiff.contDiffOn ?_) (mapsTo_univ _ _)
  exact contDiff_const.add ((leftRightMulCLM _ _).contDiff.const_smul _)

theorem segmentParallelTransport_eq_vertexGaugeChange_mul (v : Fin T.numVertices) (x y : RealFourSpace) : segmentParallelTransport (T.bubble v).potential x y = vertexGaugeChange 𝒟.metric T C ch R b θ θ₀ v y *
    segmentParallelTransport (T.bubble (b v)).potential (similarityMap (vertexSimilarity T ch R b θ θ₀ v) x) (similarityMap (vertexSimilarity T ch R b θ θ₀ v) y) *
      star (vertexGaugeChange 𝒟.metric T C ch R b θ θ₀ v x) := by
  obtain ⟨x, rfl⟩ := D.exists_affineChart_eq v x
  obtain ⟨y, rfl⟩ := D.exists_affineChart_eq v y
  simp only [vertexGaugeChange, D.similarityMap_vertexSimilarity_affineChart]
  have hk : ∀ (Λ : ChartPotentialData r s V k) ξ, Continuous (Λ.affineChart ξ) := fun Λ ξ =>
    continuous_const.add (Λ.linearPart ξ).continuous
  exact segmentParallelTransport_eq_of_holonomyPairing_eq (Λ := T.localModel 𝒟.metric C (ch v) (some (b v))) (Λ₀ := T.localModel 𝒟.metric C (ch v) (some v))
    isOpen_univ convex_univ (D.isAdmissible.bubble_isInstanton _).contDiff_potential.contDiffOn isOpen_univ convex_univ (D.isAdmissible.bubble_isInstanton _).contDiff_potential.contDiffOn
    (mem_univ _) (mem_univ _) _ _ (hk _ _) (hk _ _) isOpen_univ (mapsTo_univ _ _) (mapsTo_univ _ _)
    continuous_const (fun _ => rfl) (fun φ ℓ h => D.evalCoordinate_eq (.vertexPairing v φ ℓ) h) (mem_univ x) (mem_univ y)
    one_ne_zero one_ne_zero

theorem potential_eq_gaugeTransform_pullbackPotential (v : Fin T.numVertices) (y : RealFourSpace) : (T.bubble v).potential y = gaugeTransform Frame.flat (vertexGaugeChange 𝒟.metric T C ch R b θ θ₀ v)
    (pullbackPotential (T.bubble (b v)).potential (similarityMap (vertexSimilarity T ch R b θ θ₀ v)) fun _ =>
      (vertexSimilarity T ch R b θ θ₀ v).2.1 • leftRightMulCLM (vertexSimilarity T ch R b θ θ₀ v).2.2 1) y := by
  have e := potential_eq_of_segmentParallelTransport_eq isOpen_univ convex_univ (D.isAdmissible.bubble_isInstanton v).contDiff_potential.contDiffOn isOpen_univ convex_univ
    (D.isAdmissible.bubble_isInstanton (b v)).contDiff_potential.contDiffOn (S := similarityMap (vertexSimilarity T ch R b θ θ₀ v))
    (L := (vertexSimilarity T ch R b θ θ₀ v).2.1 • leftRightMulCLM (vertexSimilarity T ch R b θ θ₀ v).2.2 1)
    (fun x w t => by rw [similarityMap_add_smul, mul_comm, mul_smul]; rfl) (h := vertexGaugeChange 𝒟.metric T C ch R b θ θ₀ v)
    (mem_univ y) (mem_univ _)
    (((D.isSmoothUnitaryOn_vertexGaugeChange v).contDiffOn.contDiffAt univ_mem).differentiableAt (by simp))
    (Eventually.of_forall fun z => D.segmentParallelTransport_eq_vertexGaugeChange_mul v y z)
  ext1 i
  have e1 := e (EuclideanSpace.single i 1)
  rw [sum_single_smul_eq, ← pullbackPotential_apply _ _ (fun _ => (vertexSimilarity T ch R b θ θ₀ v).2.1 • leftRightMulCLM (vertexSimilarity T ch R b θ θ₀ v).2.2 1)] at e1
  exact e1
end RelabelledCoordinatesAgree

end TreeReconstruction
end MonopoleEquations
