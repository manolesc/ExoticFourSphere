import MonopoleEquations.BubbleTreeModels.RelabelledCoordinates
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace TreeReconstruction
variable {r s : ℕ}
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜} {k : ℕ} [MeasurableSpace X] {p : ThickeningChoice 𝒜 r s V}

def parentRadialFrame (M : ℝ → CompatibleMetric B) (T : BubbleTree B p.numWords k) (C : ChartCutoffs 𝒜) (ch : Fin T.numVertices → Fin 𝒜.numCharts) (R : ℝ)
    (b : Fin T.numVertices → Fin T.numVertices) (θ : (treeShape T ch R).ParameterSpace r s) (i : Fin T.numVertices) : GaugeAmbientAlgebra r s :=
  (T.localModel M C (ch i) (T.parentVertex (treeShape T ch R) (fun i => some (b i)) i)).radialGauge (BubbleTree.parentBasePoint (treeShape T ch R) θ i)
    (BubbleTree.parentFrame (treeShape T ch R) θ i) (T.attachingPointInChart (ch i) (b i))

theorem parentRadialFrame_of_parent_eq_none (M : ℝ → CompatibleMetric B) (T : BubbleTree B p.numWords k) (C : ChartCutoffs 𝒜) (ch : Fin T.numVertices → Fin 𝒜.numCharts) (R : ℝ)
    (b : Fin T.numVertices → Fin T.numVertices) (θ : (treeShape T ch R).ParameterSpace r s) {i : Fin T.numVertices} (h : T.parent i = none) :
    parentRadialFrame M T C ch R b θ i = (T.localModel M C (ch i) none).radialGauge (θ.1 (ch i)).1 (θ.1 (ch i)).2 (T.attachingPointInChart (ch i) (b i)) := by
  simp only [parentRadialFrame, BubbleTree.parentVertex, BubbleTree.parentBasePoint, BubbleTree.parentFrame, h, Option.bind_none, Option.map_none, Option.getD_none]

theorem parentRadialFrame_of_parent_eq_some (M : ℝ → CompatibleMetric B) (T : BubbleTree B p.numWords k) (C : ChartCutoffs 𝒜) (ch : Fin T.numVertices → Fin 𝒜.numCharts) (R : ℝ)
    (b : Fin T.numVertices → Fin T.numVertices) (θ : (treeShape T ch R).ParameterSpace r s) {i j : Fin T.numVertices} (h : T.parent i = some j) :
    parentRadialFrame M T C ch R b θ i =
      (T.localModel M C (ch i) (some (b j))).radialGauge (θ.2 j).1 (θ.2 j).2.2.2 (T.attachingPointInChart (ch i) (b i)) := by
  simp only [parentRadialFrame, BubbleTree.parentVertex, BubbleTree.parentBasePoint, BubbleTree.parentFrame, h, Option.bind_some, Option.map_some, Option.getD_some]

theorem norm_ne_zero_of_mem_annulus {z : RealFourSpace} (hz : z ∈ annulus 0 1 2) : ‖z‖ ≠ 0 := by
  have := hz.2
  simp only [mem_closedBall, dist_zero_right, not_le] at this
  linarith

theorem continuousOn_transportFromInfinity_direction [Fact LeftRightMulIsDoubleCover] {v : TwoChartConnection r s}
    (hv : ContinuousOn (fun w : RealFourSpace × RealFourSpace => v.transportFromInfinity w.1 w.2) (univ ×ˢ sphere 0 1)) (y : RealFourSpace) {p q : ℍ}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) : ContinuousOn (fun z : RealFourSpace => v.transportFromInfinity y (‖z‖⁻¹ • leftRightMulCLM p q z)) (annulus 0 1 2) := by
  have := hv.comp (s := annulus 0 1 2) (f := fun z : RealFourSpace => (y, ‖z‖⁻¹ • leftRightMulCLM p q z))
    (continuousOn_const.prodMk ((continuous_norm.continuousOn.inv₀ fun z hz => norm_ne_zero_of_mem_annulus hz).smul
      (leftRightMulCLM p q).continuous.continuousOn)) fun z hz => ⟨trivial, by
        simp [norm_smul, norm_leftRightMulCLM_apply hp hq, norm_ne_zero_of_mem_annulus hz]⟩
  simpa only [Function.comp_def] using this

namespace RelabelledCoordinatesAgree
variable {𝒟 : DeformationPath B} {ε₀ : ℝ} {T : BubbleTree B p.numWords k} {C : ChartCutoffs 𝒜} {ch : Fin T.numVertices → Fin 𝒜.numCharts} {R : ℝ}
  {b : Fin T.numVertices → Fin T.numVertices} {θ θ₀ : (treeShape T ch R).ParameterSpace r s} (D : RelabelledCoordinatesAgree 𝒟 ε₀ T C ch R b θ θ₀)
  [Fact LeftRightMulIsDoubleCover] [Fact SegmentTransportProperties] [Fact TwoChartConnectionProperties] [Fact TransportFromInfinityBasePointChange] [FiniteDimensional ℝ V] (hP : P.IsQuaternionicUnitary)
include D hP

omit [Fact SegmentTransportProperties] [Fact TransportFromInfinityBasePointChange] in
theorem transportFromInfinity_parentRadialFrame_relabel (v : Fin T.numVertices) {t : RealFourSpace} (ht : ‖t‖ = 1) :
    star (θ.2 v).2.2.2.1 * (T.bubble (b v)).transportFromInfinity (θ.2 v).1 (leftRightMulCLM (vertexSimilarity T ch R b θ θ₀ v).2.2 1 t) *
      star (T.gaugeIdentificationInChart (ch v) (b v)) * parentRadialFrame 𝒟.metric T C ch R b θ v =
    star (θ₀.2 v).2.2.2.1 * (T.bubble v).transportFromInfinity (θ₀.2 v).1 t * star (T.gaugeIdentificationInChart (ch v) v) * parentRadialFrame 𝒟.metric T C ch R id θ₀ v := by
  have vb := fun w => ((Fact.out : TwoChartConnectionProperties) r s V P 0 hP (T.bubble w) (D.isAdmissible.bubble_isInstanton w)).2.2.2.2.2.1
  obtain ⟨n0, nq⟩ := D.norm_vertexLeftSpin_eq_one_and_norm_vertexRightSpin_eq_one v
  have hO : IsOpen (annulus 0 1 2) := isOpen_ball.sdiff isClosed_closedBall
  have hz : ‖(3 / 2 : ℝ) • leftRightMulCLM (star (vertexLeftSpin T (ch v) v (θ₀.2 v))) (star (vertexRightSpin T (ch v) v)) t‖ = 3 / 2 := by
    rw [norm_smul, norm_leftRightMulCLM_apply (by simpa) (by simpa), ht]; norm_num
  have e := eq_of_integral_mul_continuousLinearMap_eq volume hO (c := fun _ => 1)
    (F := T.neckGaugeTransition 𝒟.metric C (treeShape T ch R) (fun i => some (b i)) θ v)
    (G := T.neckGaugeTransition 𝒟.metric C (treeShape T ch R) (fun i => some (id i)) θ₀ v) continuousOn_const
    (by
      rw [funext (gluingLink_treeShape_eq T 𝒟.metric C ch R θ (D.some_ne_parentVertex v))]
      exact ((continuousOn_const.mul (continuousOn_transportFromInfinity_direction (vb _) _ (D.norm_vertexLeftSpin_relabel_eq_one v) (D.vertexRightSpin_relabel _ v ▸ nq))).mul
        continuousOn_const).mul continuousOn_const)
    (by
      rw [funext (gluingLink_treeShape_eq T 𝒟.metric C ch R θ₀ (parentVertex_ne_self D.isAdmissible ch R v))]
      exact ((continuousOn_const.mul (continuousOn_transportFromInfinity_direction (vb _) _ n0 nq)).mul continuousOn_const).mul continuousOn_const)
    (fun φ ℓ h1 h2 => by
      simp only [one_mul]
      exact D.evalCoordinate_eq (.gluingPairing v φ ℓ) ⟨h1, h2⟩) _
    (show (3 / 2 : ℝ) • leftRightMulCLM (star (vertexLeftSpin T (ch v) v (θ₀.2 v))) (star (vertexRightSpin T (ch v) v)) t ∈ annulus 0 1 2 from
      ⟨by rw [mem_ball_zero_iff, hz]; norm_num, by rw [mem_closedBall_zero_iff, hz]; norm_num⟩) one_ne_zero
  rw [gluingLink_treeShape_eq T 𝒟.metric C ch R θ (D.some_ne_parentVertex v), gluingLink_treeShape_eq T 𝒟.metric C ch R θ₀ (parentVertex_ne_self D.isAdmissible ch R v), hz, D.vertexRightSpin_relabel] at e
  simp only [id, map_smul, smul_smul, leftRightMulCLM_apply_leftRightMulCLM, mul_star_self_eq_one_of_norm_eq_one n0, mul_star_self_eq_one_of_norm_eq_one nq, leftRightMulCLM_one_one_apply] at e
  norm_num at e
  exact e

theorem transportFromInfinity_mul_radialFrame_eq (v : Fin T.numVertices) (hu : parentRadialFrame 𝒟.metric T C ch R b θ v ∈ unitary (GaugeAmbientAlgebra r s)) (Y : RealFourSpace) {t : RealFourSpace}
    (ht : ‖t‖ = 1) : (T.bubble v).transportFromInfinity Y t * star (T.gaugeIdentificationInChart (ch v) v) *
      (parentRadialFrame 𝒟.metric T C ch R id θ₀ v * star (parentRadialFrame 𝒟.metric T C ch R b θ v)) =
    vertexGaugeChange 𝒟.metric T C ch R b θ θ₀ v Y * (T.bubble (b v)).transportFromInfinity (similarityMap (vertexSimilarity T ch R b θ θ₀ v) Y)
      (leftRightMulCLM (vertexSimilarity T ch R b θ θ₀ v).2.2 1 t) * star (T.gaugeIdentificationInChart (ch v) (b v)) := by
  have vb := fun w Y t ht =>
    (((Fact.out : TwoChartConnectionProperties) r s V P 0 hP (T.bubble w) (D.isAdmissible.bubble_isInstanton w)).2.2.2.2.2.2.1 Y t ht).1
  have pt : ∀ w y, segmentParallelTransport (T.bubble w).potential y y = 1 := fun w y => (((Fact.out : SegmentTransportProperties) r s univ _ isOpen_univ
    convex_univ (D.isAdmissible.bubble_isInstanton w).contDiff_potential.contDiffOn).1 y trivial y trivial).2.2.1
  have s0 : similarityMap (vertexSimilarity T ch R b θ θ₀ v) (θ₀.2 v).1 = (θ.2 v).1 := by
    simpa [ChartPotentialData.affineChart] using D.similarityMap_vertexSimilarity_affineChart v 0
  have u0 : vertexGaugeChange 𝒟.metric T C ch R b θ θ₀ v (θ₀.2 v).1 = (θ₀.2 v).2.2.2.1 * star (θ.2 v).2.2.2.1 := by
    simp only [vertexGaugeChange, s0, ChartPotentialData.radialGauge, BubbleTree.localModel, pt, one_mul]
  rw [mul_assoc]
  refine transportFromInfinity_mul_eq_of_mul_eq_at_point (D.isAdmissible.bubble_isInstanton v) (D.isAdmissible.bubble_isInstanton (b v)) (vb _) (vb _) (D.vertexSimilarity_scale_pos v)
    (fun y => (D.isSmoothUnitaryOn_vertexGaugeChange v).mem_unitary y trivial) ht (by rw [norm_leftRightMulCLM_apply (D.norm_vertexSimilarity_rotation_eq_one v) norm_one, ht])
    (fun x t => similarityMap_add_smul _ _ _ _) (D.segmentParallelTransport_eq_vertexGaugeChange_mul v) (Y₀ := (θ₀.2 v).1) ?_ Y
  have e := congrArg (fun x => (θ₀.2 v).2.2.2.1 * x * star (parentRadialFrame 𝒟.metric T C ch R b θ v)) (D.transportFromInfinity_parentRadialFrame_relabel hP v ht)
  simp only [mul_assoc, mul_star_mul_cancel_left_of_mem_unitary (θ₀.2 v).2.2.2.2, (Unitary.mem_iff.1 hu).2, mul_one] at e
  rw [s0, u0, ← e]
  simp only [mul_assoc]

variable [Fact FieldStrengthPullbackNaturality] (hs : 𝒜.HasConvexCharts) (hy : ∀ a, (∃ x, x ∈ 𝒜.chartTarget a) → (θ.1 a).1 ∈ 𝒜.chartTarget a)
include hs hy
theorem transportFromInfinity_mul_parentGaugeChange_eq (v : Fin T.numVertices) (Y : RealFourSpace) {t : RealFourSpace} (ht : ‖t‖ = 1) :
    (T.bubble v).transportFromInfinity Y t * star (T.gaugeIdentificationInChart (ch v) v) * ((T.parent v).map fun q =>
      vertexGaugeChange 𝒟.metric T C ch R b θ θ₀ q (T.attachingPointInChart (ch v) v)).getD (rootGaugeTransformation T 𝒟.metric C θ.1 θ₀.1 (ch v) (T.attachingPointInChart (ch v) v)) =
    vertexGaugeChange 𝒟.metric T C ch R b θ θ₀ v Y * (T.bubble (b v)).transportFromInfinity (similarityMap (vertexSimilarity T ch R b θ θ₀ v) Y)
      (leftRightMulCLM (vertexSimilarity T ch R b θ θ₀ v).2.2 1 t) * star (T.gaugeIdentificationInChart (ch (b v)) (b v)) := by
  rw [(D.basePoint_chartIndex_spinFrame_relabel_eq v).2.2.2]
  cases h : T.parent v with
  | none =>
    have e1 := parentRadialFrame_of_parent_eq_none 𝒟.metric T C ch R b θ h
    have e2 := parentRadialFrame_of_parent_eq_none 𝒟.metric T C ch R id θ₀ h
    rw [D.eq_self_of_parent_eq_none h] at e1
    rw [← D.transportFromInfinity_mul_radialFrame_eq hP v _ Y ht, e1, e2]
    · rfl
    · rw [e1]
      refine (isSmoothUnitaryOn_localModel_root_radialGauge T 𝒟.metric C hs D.isAdmissible.isSolution.isSmoothConfiguration hy _).mem_unitary _ ?_
      simp only [BubbleTree.attachingPointInChart, h, if_true]
      exact (𝒜.chart _).map_source (D.isChartAssignment v).1
  | some q =>
    have e1 := parentRadialFrame_of_parent_eq_some 𝒟.metric T C ch R b θ h
    have e2 := parentRadialFrame_of_parent_eq_some 𝒟.metric T C ch R id θ₀ h
    have h' : T.parent (b v) = some (b q) := by rw [D.parent_relabel, h]; rfl
    rw [← D.transportFromInfinity_mul_radialFrame_eq hP v _ Y ht, e1, e2]
    · simp only [BubbleTree.attachingPointInChart, h, h', id, reduceCtorEq, if_false, Option.map_some, Option.getD_some, vertexGaugeChange,
        D.attachingPoint_relabel_eq_similarityMap h, (D.isChartAssignment v).2 q h]
    · rw [e1]; exact (D.isSmoothUnitaryOn_localRadialGauge _ _ _ _).mem_unitary _ trivial
end RelabelledCoordinatesAgree

end TreeReconstruction
end MonopoleEquations
