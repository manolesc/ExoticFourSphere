import MonopoleEquations.BubbleTreeModels.ParentRadialFrameTransport
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace TreeReconstruction
variable {r s : ℕ}
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜} {k : ℕ} [MeasurableSpace X] {p : ThickeningChoice 𝒜 r s V}

theorem groupAction_star_groupAction_mul_of_mem_unitary (hP : P.IsQuaternionicUnitary) {a c : GaugeAmbientAlgebra r s} (ha : a ∈ unitary (GaugeAmbientAlgebra r s)) (v : V) :
    P.groupAction (star a) (P.groupAction (a * c) v) = P.groupAction c v := by
  change (P.groupAction (star a) * P.groupAction (a * c)) v = _
  rw [← hP.groupAction_mul, star_mul_mul_cancel_left_of_mem_unitary ha]

namespace RelabelledCoordinatesAgree
variable {𝒟 : DeformationPath B} {ε₀ : ℝ} {T : BubbleTree B p.numWords k} {C : ChartCutoffs 𝒜} {ch : Fin T.numVertices → Fin 𝒜.numCharts} {R : ℝ}
  {b : Fin T.numVertices → Fin T.numVertices} {θ θ₀ : (treeShape T ch R).ParameterSpace r s} (D : RelabelledCoordinatesAgree 𝒟 ε₀ T C ch R b θ θ₀)
  [Fact LeftRightMulIsDoubleCover] [Fact SegmentTransportProperties] [Fact FieldStrengthPullbackNaturality] (hP : P.IsQuaternionicUnitary) (hs : 𝒜.HasConvexCharts)
  (hy : ∀ a, (∃ x, x ∈ 𝒜.chartTarget a) → (θ.1 a).1 ∈ 𝒜.chartTarget a) (hy₀ : ∀ a, (∃ x, x ∈ 𝒜.chartTarget a) → (θ₀.1 a).1 ∈ 𝒜.chartTarget a)
  (β : Fin T.numVertices ≃ Fin T.numVertices) (hβ : ⇑β = b)
include D hP hs hy₀ hβ

include hy in
theorem isIsomorphism_changeCharts [Fact TwoChartConnectionProperties] [Fact TransportFromInfinityBasePointChange] [FiniteDimensional ℝ V] (h𝒜 : 𝒜.IsAdmissible) {τ}
    (hG : (T.bundle.metric 𝒟.metric T.configuration.time).GaugeActionLaws τ) :
    BubbleTree.IsIsomorphism 𝒟.metric (T.changeCharts ch) (T.changeCharts ch) β (rootGaugeTransformation T 𝒟.metric C θ.1 θ₀.1) (vertexSimilarity T ch R b θ θ₀)
      (vertexGaugeChange 𝒟.metric T C ch R b θ θ₀) := by
  subst hβ
  refine ⟨isIsomorphism_rootGaugeTransformation T 𝒟.metric C hs D.isAdmissible.isSolution.isSmoothConfiguration hy hy₀ D.evalCoordinate_eq h𝒜, configuration_eqOn_gauge_rootGaugeTransformation T 𝒟.metric C hs D.isAdmissible.isSolution.isSmoothConfiguration hy hy₀ D.evalCoordinate_eq hP h𝒜 hG,
    D.parent_relabel, fun (v : Fin T.numVertices) => ⟨(D.basePoint_chartIndex_spinFrame_relabel_eq v).1, (D.basePoint_chartIndex_spinFrame_relabel_eq v).2.2.2, ?_⟩, fun v => ⟨D.vertexSimilarity_scale_pos v, D.norm_vertexSimilarity_rotation_eq_one v, D.isSmoothUnitaryOn_vertexGaugeChange v⟩,
    fun (c v : Fin T.numVertices) h => ?_, D.potential_eq_gaugeTransform_pullbackPotential, fun v Y t ht => D.transportFromInfinity_mul_parentGaugeChange_eq hP hs hy v Y ht⟩
  · change vertexRightSpin T (ch (β v)) (β v) = vertexRightSpin T (ch v) v
    rw [(D.basePoint_chartIndex_spinFrame_relabel_eq v).2.2.2, D.vertexRightSpin_relabel]
  · have h0 : T.parent c = some v := h
    have h' : T.parent (β c) = some (β v) := by rw [D.parent_relabel, h0]; rfl
    change T.attachingPointInChart (ch (β c)) (β c) = similarityMap _ (T.attachingPointInChart (ch c) c)
    simp only [BubbleTree.attachingPointInChart, h0, h', reduceCtorEq, if_false, D.attachingPoint_relabel_eq_similarityMap h0]

theorem evalSampleFunctional_eq_of_framesCorrespond (χ0 : Fin k → ThickenedTargetSpace 𝒜 V p.numWords) (χv : Fin k → Fin T.numVertices → RealFourSpace → V)
    (hF : BubbleTree.FramesCorrespond (P := P) (BubbleTree.changeCharts (p := p) { T with baseComponent := χ0, bubbleComponent := χv } ch) (T.changeCharts ch) β
      (rootGaugeTransformation T 𝒟.metric C θ.1 θ₀.1) (vertexSimilarity T ch R b θ θ₀) (vertexGaugeChange 𝒟.metric T C ch R b θ θ₀)) (j : Fin k)
    (c : LinearCoordinate (treeShape T ch R) V p.numWords) : T.evalSampleFunctional 𝒟.metric C (treeShape T ch R) (fun i => some (b i)) θ j c =
      BubbleTree.evalSampleFunctional { T with baseComponent := χ0, bubbleComponent := χv } 𝒟.metric C (treeShape T ch R) some θ₀ j c := by
  subst hβ
  obtain ⟨h1, h2, h3⟩ := hF j
  cases c with
  | chartPairing a φ v =>
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    change φ z * (1 * C.outerCutoff a z * ⟪v, P.groupAction (star ((T.localModel 𝒟.metric C a none).radialGauge (θ.1 a).1 (θ.1 a).2 z))
      ((T.baseComponent j).1 a z)⟫) = φ z * (1 * C.outerCutoff a z * ⟪v, P.groupAction
        (star ((T.localModel 𝒟.metric C a none).radialGauge (θ₀.1 a).1 (θ₀.1 a).2 z)) ((χ0 j).1 a z)⟫)
    by_cases hz : C.outerCutoff a z = 0
    · simp [hz]
    · have e : (χ0 j).1 a z = P.groupAction (rootGaugeTransformation T 𝒟.metric C θ.1 θ₀.1 a z) ((T.baseComponent j).1 a z) := h1 a (mem_chartTarget_of_outerCutoff_ne_zero C hz)
      rw [e, rootGaugeTransformation, groupAction_star_groupAction_mul_of_mem_unitary hP ((isSmoothUnitaryOn_localModel_root_radialGauge T 𝒟.metric C hs D.isAdmissible.isSolution.isSmoothConfiguration hy₀ a).mem_unitary z (mem_chartTarget_of_outerCutoff_ne_zero C hz))]
  | vertexPairing i φ v =>
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    change φ z * ((θ.2 i).2.1 ^ 2 * 1 * ⟪v, P.groupAction (star ((T.localModel 𝒟.metric C (ch i) (some (β i))).radialGauge (θ.2 i).1
      (θ.2 i).2.2.2 ((T.localModel 𝒟.metric C (ch i) (some (β i))).affineChart (θ.2 i) z))) (P.quaternionMul (star (vertexRightSpin T (ch i) (β i)))
        (T.bubbleComponent j (β i) ((T.localModel 𝒟.metric C (ch i) (some (β i))).affineChart (θ.2 i) z)))⟫) =
      φ z * ((θ₀.2 i).2.1 ^ 2 * 1 * ⟪v, P.groupAction (star ((T.localModel 𝒟.metric C (ch i) (some i)).radialGauge (θ₀.2 i).1
      (θ₀.2 i).2.2.2 ((T.localModel 𝒟.metric C (ch i) (some i)).affineChart (θ₀.2 i) z))) (P.quaternionMul (star (vertexRightSpin T (ch i) i))
        (χv j i ((T.localModel 𝒟.metric C (ch i) (some i)).affineChart (θ₀.2 i) z)))⟫)
    have e : ∀ y, χv j i y = ((θ.2 i).2.1 / (θ₀.2 i).2.1) ^ 2 • P.groupAction (vertexGaugeChange 𝒟.metric T C ch R β θ θ₀ i y)
      (T.bubbleComponent j (β i) (similarityMap (vertexSimilarity T ch R β θ θ₀ i) y)) := h3 i
    have cq : ∀ g a w, P.quaternionMul a (P.groupAction g w) = P.groupAction g (P.quaternionMul a w) := fun g a w =>
      (congrArg (fun L : V →L[ℝ] V => L w) (hP.groupAction_commute_quaternionMul g a)).symm
    rw [e, map_smul, map_smul, cq, vertexGaugeChange, groupAction_star_groupAction_mul_of_mem_unitary hP ((D.isSmoothUnitaryOn_localRadialGauge _ _ _ _).mem_unitary _ trivial), D.similarityMap_vertexSimilarity_affineChart, D.vertexRightSpin_relabel,
      inner_smul_right]
    have := (D.scale_pos_reference i).ne'
    field_simp
  | fstCoord m => exact (congrArg (fun x => x.1 m) h2).symm
  | sndCoord m => exact (congrArg (fun x => x.2 m) h2).symm
end RelabelledCoordinatesAgree
end TreeReconstruction

open TreeReconstruction in
theorem sampleEqualityFromAutomorphism_holds [Fact SegmentTransportProperties] [Fact TransportFromInfinityBasePointChange] [Fact TwoChartConnectionProperties] [Fact LeftRightMulIsDoubleCover] [Fact FieldStrengthPullbackNaturality] [Fact AtlasPropertiesHold]
    [Fact HasGaugeActionLaws] : SampleEqualityFromAutomorphism := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ _ P 𝒜 B hB 𝒟 hS p ε₀ k C H hε T hT ch R hch hR θ₀ θ as hp₀ hp hw hcl hco
  obtain ⟨θ', -, hw'⟩ := closure_nonempty_iff.1 ⟨θ, hcl⟩
  obtain ⟨hA, -, hsrc⟩ := admissible_and_mem_of_weight_ne_zero T 𝒟.metric C hw'
  have hy₀ := (admissible_and_mem_of_weight_ne_zero T 𝒟.metric C hw).2.1
  have hy : ∀ a, (∃ x, x ∈ 𝒜.chartTarget a) → (θ.1 a).1 ∈ 𝒜.chartTarget a := fun a ha => by
    have : (θ.1 a).1 = (θ₀.1 a).1 := by
      ext m; exact hco (.baseCoord a m) trivial
    rw [this]; exact hy₀ a ha
  have hne : ∀ i, as i ≠ T.parentVertex (T.toShape ch R) as i := fun i =>
    (scaleRatio_eq_zero_iff T hp i).1 ((hco (.scaleRatio i) trivial).trans ((scaleRatio_eq_zero_iff T hp₀ i).2 (parentVertex_ne_self hT ch R i)))
  choose b hb hpar using fun i => (hA i).resolve_left (hne i)
  obtain rfl : as = fun i => some (b i) := funext hb
  have D : RelabelledCoordinatesAgree 𝒟 ε₀ T C ch R b θ θ₀ := ⟨hT, hch, hp, hp₀, hne, fun i => (hpar i).trans (by
    change (T.parent i).bind _ = _
    cases T.parent i <;> rfl), fun i => hsrc i _ rfl, hco⟩
  have hAt : AtlasPropertiesHold := @Fact.out AtlasPropertiesHold _
  have hGa : HasGaugeActionLaws := @Fact.out HasGaugeActionLaws _
  let β : Fin T.numVertices ≃ Fin T.numVertices := Equiv.ofBijective b (Finite.injective_iff_bijective.1 D.inj)
  exact ⟨β, _, _, _, D.isIsomorphism_changeCharts hS.isAdmissible hS.hasConvexCharts hy hy₀ β rfl (@hAt X _ _ _ _ _ 𝒜)
    (@hGa X _ _ _ _ _ r s V _ _ _ P 𝒜 _ _ 0 hS.isAdmissible), D.evalSampleFunctional_eq_of_framesCorrespond hS.isAdmissible hS.hasConvexCharts hy₀ β rfl⟩

instance instFactSampleEqualityFromAutomorphism
    [Fact SegmentTransportProperties] [Fact TransportFromInfinityBasePointChange] [Fact TwoChartConnectionProperties] [Fact LeftRightMulIsDoubleCover] [Fact FieldStrengthPullbackNaturality] [Fact AtlasPropertiesHold]
    [Fact HasGaugeActionLaws] : Fact SampleEqualityFromAutomorphism := ⟨sampleEqualityFromAutomorphism_holds⟩

end MonopoleEquations
