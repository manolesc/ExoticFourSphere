import MonopoleEquations.BubbleTreeModels.AdmissibleVertexData
import MonopoleEquations.BubbleTreeModels.AttachmentCoordinateCount
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion NNReal
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BubbleTreeCover
variable {X' : Type}

theorem exists_isRegularCoverData [Fact CountableBaseChartCover] [Fact ExistsBubbleCountableCovers] {r s : ℕ} {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {X : Type} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ConnectedSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X]
    [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} (hB : GaugeEquivalentOffFinite B B) {𝒟 : DeformationPath B}
    (hS : StandingHypotheses 𝒟) (p : ThickeningChoice 𝒜 r s V) (b ε : ℝ) (hch : IsGoodThickening 𝒟 p b ε) :
    ∃ Dt : TreeChartData B p.numWords p.extension.numConstraints, IsRegularCoverData 𝒟 p b ε Dt := by
  have hRC := (Fact.out : CountableBaseChartCover) r s V X P 𝒜 B hB 𝒟 hS p b ε hch
  have hV := (Fact.out : ExistsBubbleCountableCovers) r s V P (fun _ => 0) hS.isAdmissible
  simp only [BubbleCountableDistControlledCover] at hV
  choose I hI B₀ k' D z χ hpr hcov using hRC
  choose I5 hI5 m5 g5 D5 c5 o5 hp5 hcov5 using fun j => (hV j).1
  choose I6 hI6 m6 g6 D6 c6 o6 hp6 hcov6 using fun j => (hV j).2
  let vc5 : ∀ j, BubbleChartFamily r s V j := fun j => ⟨I5 j, hI5 j, m5 j, g5 j, D5 j, c5 j, o5 j⟩
  let vc6 : ∀ j, BubbleChartFamily r s V j := fun j => ⟨I6 j, hI6 j, m6 j, g6 j, D6 j, c6 j, o6 j⟩
  refine ⟨⟨fun d => ⟨I d, hI d, B₀ d, k' d, D d, z d, χ d⟩, fun j e => Bool.rec (vc5 j) (vc6 j) e⟩,
    ⟨fun d i => hpr d i, fun d B' y h1 h2 h3 => hcov d B' y h1 h2 h3, fun j e i => ?_,
      fun j v hv hm hc => ⟨fun hK => hcov5 j v hv ⟨hm, hc, hK⟩, fun hK hR => hcov6 j v hv ⟨hm, hc, hK, hR⟩⟩⟩⟩
  cases e
  · exact hp5 j i
  · exact hp6 j i

structure IsAdmissibleUpToFrames [MeasurableSpace X'] {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [TopologicalSpace X'] [ChartedSpace RealFourSpace X'] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X'} {B : LiftedPrincipalBundle P 𝒜}
    (𝒟 : DeformationPath B) {p : ThickeningChoice 𝒜 r s V} {k : ℕ} (T : BubbleTree B p.numWords k) (ε₀ : ℝ) : Prop where
  isSolution : T.configuration.IsSolution (T.bundle.metric 𝒟.metric) 𝒟.coupling 𝒟.perturbation
  lt_of_parent_eq : ∀ v u, T.parent v = some u → u < v ∧ T.basePoint v = T.basePoint u ∧ T.chartIndex v = T.chartIndex u ∧ (T.spinFrame v).2 = (T.spinFrame u).2
  basePoint_mem_source : ∀ v, T.basePoint v ∈ (𝒜.chart (T.chartIndex v)).source ∧ (T.parent v = none → T.attachingPoint v = 𝒜.chart (T.chartIndex v) (T.basePoint v))
  norm_spinFrame_eq_one : ∀ v, ‖(T.spinFrame v).1‖ = 1 ∧ ‖(T.spinFrame v).2‖ = 1 ∧ T.gaugeIdentification v ∈ unitary (GaugeAmbientAlgebra r s)
  siblings_ne : ∀ v w, v ≠ w → T.parent v = T.parent w →
    (T.parent v = none → T.basePoint v ≠ T.basePoint w) ∧ (T.parent v ≠ none → T.attachingPoint v ≠ T.attachingPoint w)
  bubble_valid : ∀ v, (T.bubble v).IsSmoothAntiSelfDual
  stable : ∀ v, ε₀ ≤ (T.bubble v).energy ∨ ((∀ y, (T.bubble v).energyDensity y = 0) ∧
    ∃ c c', c ≠ c' ∧ T.parent c = some v ∧ T.parent c' = some v)

theorem isAdmissible_of_isOrthonormalFrameOfSum [MeasurableSpace X'] {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [TopologicalSpace X'] [ChartedSpace RealFourSpace X'] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X'} {B : LiftedPrincipalBundle P 𝒜}
    {𝒟 : DeformationPath B} {p : ThickeningChoice 𝒜 r s V} {k : ℕ} {T : BubbleTree B p.numWords k} {ε₀ : ℝ} (h : IsAdmissibleUpToFrames 𝒟 T ε₀)
    (hF : IsOrthonormalFrameOfSum p (T.bundle.metric 𝒟.metric T.configuration.time) T.configuration.configuration T.bubble T.baseComponent T.bubbleComponent) : T.IsAdmissible 𝒟 ε₀ :=
  ⟨h.isSolution, h.lt_of_parent_eq, h.basePoint_mem_source, h.norm_spinFrame_eq_one, h.siblings_ne, h.bubble_valid, h.stable, hF.1, hF.2.1, hF.2.2⟩

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜} {𝒟 : DeformationPath B} {p : ThickeningChoice 𝒜 r s V} {b ε : ℝ} {Dt : TreeChartData B p.numWords p.extension.numConstraints}

abbrev coverIndexOfTree {k k0 : ℕ} (T' : BubbleTree B p.numWords k) (rt : Fin T'.numVertices → Fin T'.numVertices) (ak : Fin T'.numVertices → Fin 3)
    (U : Fin T'.numVertices → VertexData Dt) (d : ℕ) (i0 : (Dt.rootCharts d).index)
    (eq : Fin k0 ≃ (Fin ((Dt.rootCharts d).numFrameVectors i0) ⊕ Σ v : Fin T'.numVertices, Fin (U v).1.numSections)) : CoverIndex Dt k0 :=
  ⟨⟨T'.numVertices, (T'.parent, T'.chartIndex, rt, ak, fun v => (U v).1)⟩, d, i0, eq⟩

theorem vertexData_energyDensity_eq_and_energy_eq [Fact RotateAndReframeInvariance] [Fact TwoChartConnectionProperties] (hP : P.IsQuaternionicUnitary) {k : ℕ} (T' : BubbleTree B p.numWords k)
    (hvx : ∀ v, (T'.bubble v).IsSmoothAntiSelfDual) (Xv : Fin T'.numVertices → GaugeAmbientAlgebra r s) (hX : ∀ v, Xv v * T'.gaugeIdentification v ∈ unitary (GaugeAmbientAlgebra r s))
    (U : Fin T'.numVertices → VertexData Dt) (hU : ∀ v, IsAdmissibleVertexData T' v (Xv v) (U v)) (v : Fin T'.numVertices) :
    ((U v).1.connection (U v).2.1).energyDensity = (fun y => (T'.bubble v).energyDensity (leftRightMulCLM (U v).2.2.2.2 1 y)) ∧
    ((U v).1.connection (U v).2.1).energy = (T'.bubble v).energy := by
  obtain ⟨hhq, -, -, hI, hok, -⟩ := hU v
  obtain ⟨o2, -, -, -, -, -, -, -⟩ := turnFramingThenRotate_properties (P := P) (T'.bubble v) (hvx v) _ (hX v) _ hhq
  obtain ⟨-, -, -, -, -, -, -, hIso, -⟩ := (Fact.out : TwoChartConnectionProperties) r s V P (fun _ => 0) hP _ o2
  have hen := (hIso _ _ _ hI hok).2.1
  obtain ⟨-, e1, -⟩ := (Fact.out : RotateAndReframeInvariance) r s (T'.bubble v) 1 (Xv v * T'.gaugeIdentification v) (hvx v) norm_one (hX v)
  obtain ⟨-, e2, -⟩ := (Fact.out : RotateAndReframeInvariance) r s ((T'.bubble v).rotateAndReframe 1 (Xv v * T'.gaugeIdentification v)) (U v).2.2.2.2 1
    ((Fact.out : RotateAndReframeInvariance) r s (T'.bubble v) 1 (Xv v * T'.gaugeIdentification v) (hvx v) norm_one (hX v)).1 hhq (one_mem _)
  have hen' : ((U v).1.connection (U v).2.1).energyDensity = (fun y => (T'.bubble v).energyDensity (leftRightMulCLM (U v).2.2.2.2 1 y)) := by
    rw [hen]; funext y
    change (turnFramingThenRotate (T'.bubble v) (Xv v * T'.gaugeIdentification v) (U v).2.2.2.2).energyDensity y = _
    rw [turnFramingThenRotate, e2, e1, leftRightMulCLM_one_one_apply]
  refine ⟨hen', ?_⟩
  simp only [TwoChartConnection.energy, hen']
  exact integral_comp_leftRightMulCLM_one _ hhq _
end

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜} {𝒟 : DeformationPath B} {p : ThickeningChoice 𝒜 r s V} {b ε : ℝ} {Dt : TreeChartData B p.numWords p.extension.numConstraints}

theorem isAdmissibleUpToFrames_coverIndexOfTree_tree [Fact RotateAndReframeInvariance] [Fact TwoChartConnectionProperties] (hG : IsRegularCoverData 𝒟 p b ε Dt) (hP : P.IsQuaternionicUnitary) {k k0 : ℕ}
    (T' : BubbleTree B p.numWords k) {ε₀ : ℝ} (hT : T'.IsAdmissible 𝒟 ε₀) (Xv : Fin T'.numVertices → GaugeAmbientAlgebra r s)
    (hX : ∀ v, Xv v * T'.gaugeIdentification v ∈ unitary (GaugeAmbientAlgebra r s)) (U : Fin T'.numVertices → VertexData Dt) (hU : ∀ v, IsAdmissibleVertexData T' v (Xv v) (U v))
    (rt : Fin T'.numVertices → Fin T'.numVertices)
    (hrt : ∀ v, T'.parent (rt v) = none ∧ T'.basePoint (rt v) = T'.basePoint v ∧ T'.chartIndex (rt v) = T'.chartIndex v)
    (ak : Fin T'.numVertices → Fin 3) (d : ℕ) (i0 : (Dt.rootCharts d).index)
    (eq : Fin k0 ≃ (Fin ((Dt.rootCharts d).numFrameVectors i0) ⊕ Σ v : Fin T'.numVertices, Fin (U v).1.numSections))
    (x : StandardInnerSpace (coverIndexOfTree T' rt ak U d i0 eq).paramDim) (hζ : (coverIndexOfTree T' rt ak U d i0 eq).rootParamProj x ∈ (Dt.rootCharts d).domain i0)
    (hdv : ∀ v : Fin T'.numVertices, (coverIndexOfTree T' rt ak U d i0 eq).vertexParamProj v x = (U v).2.1)
    (hda : ∀ v : Fin T'.numVertices, (coverIndexOfTree T' rt ak U d i0 eq).attachingPoint x v = T'.attachingPoint v) :
    IsAdmissibleUpToFrames 𝒟 ((coverIndexOfTree T' rt ak U d i0 eq).tree x) ε₀ := by
  have hpt : ∀ v, (𝒜.chart (T'.chartIndex v)).symm ((coverIndexOfTree T' rt ak U d i0 eq).attachingPoint x (rt v)) = T'.basePoint v := by
    intro v
    obtain ⟨h1, h2, h3⟩ := hrt v
    rw [hda, (hT.basePoint_mem_chart_source (rt v)).2 h1, h3, ← h2]
    have := (hT.basePoint_mem_chart_source (rt v)).1
    rw [h3] at this
    exact (𝒜.chart (T'.chartIndex v)).left_inv this
  refine ⟨((hG.root_regular_of_mem d i0).1 _ hζ).1.isSolution, fun (v u : Fin T'.numVertices) hvu => ?_, fun (v : Fin T'.numVertices) => ?_,
    fun v => ⟨norm_one, norm_one, one_mem _⟩, fun (v w : Fin T'.numVertices) hvw hp => ?_, fun (v : Fin T'.numVertices) => ?_,
    fun (v : Fin T'.numVertices) => ?_⟩
  · obtain ⟨h1, h2, h3, -⟩ := hT.parent_lt_and_basePoint_eq v u hvu
    refine ⟨h1, ?_, h3, rfl⟩
    change (𝒜.chart (T'.chartIndex v)).symm ((coverIndexOfTree T' rt ak U d i0 eq).attachingPoint x (rt v)) =
      (𝒜.chart (T'.chartIndex u)).symm ((coverIndexOfTree T' rt ak U d i0 eq).attachingPoint x (rt u))
    rw [hpt v, hpt u]; exact h2
  · refine ⟨?_, fun hv => ?_⟩
    · change (𝒜.chart (T'.chartIndex v)).symm ((coverIndexOfTree T' rt ak U d i0 eq).attachingPoint x (rt v)) ∈ (𝒜.chart (T'.chartIndex v)).source
      rw [hpt v]; exact (hT.basePoint_mem_chart_source v).1
    · change (coverIndexOfTree T' rt ak U d i0 eq).attachingPoint x v =
        𝒜.chart (T'.chartIndex v) ((𝒜.chart (T'.chartIndex v)).symm ((coverIndexOfTree T' rt ak U d i0 eq).attachingPoint x (rt v)))
      rw [hpt v, hda v]; exact (hT.basePoint_mem_chart_source v).2 hv
  · obtain ⟨h1, h2⟩ := hT.siblings_separated v w hvw hp
    refine ⟨fun h0 => ?_, fun h0 => ?_⟩
    · change (𝒜.chart (T'.chartIndex v)).symm ((coverIndexOfTree T' rt ak U d i0 eq).attachingPoint x (rt v)) ≠
        (𝒜.chart (T'.chartIndex w)).symm ((coverIndexOfTree T' rt ak U d i0 eq).attachingPoint x (rt w))
      rw [hpt v, hpt w]; exact h1 h0
    · change (coverIndexOfTree T' rt ak U d i0 eq).attachingPoint x v ≠ (coverIndexOfTree T' rt ak U d i0 eq).attachingPoint x w
      rw [hda v, hda w]; exact h2 h0
  · change ((U v).1.connection ((coverIndexOfTree T' rt ak U d i0 eq).vertexParamProj v x)).IsSmoothAntiSelfDual
    rw [hdv]; exact (hU v).2.2.2.2.1
  · obtain ⟨hen, hmass⟩ := vertexData_energyDensity_eq_and_energy_eq hP T' hT.bubble_isInstanton Xv hX U hU v
    change ε₀ ≤ ((U v).1.connection ((coverIndexOfTree T' rt ak U d i0 eq).vertexParamProj v x)).energy ∨
      ((∀ y, ((U v).1.connection ((coverIndexOfTree T' rt ak U d i0 eq).vertexParamProj v x)).energyDensity y = 0) ∧ _)
    rw [hdv, hmass]
    rcases hT.le_energy_or_flat_with_two_children v with h1 | ⟨h1, h2⟩
    · exact Or.inl h1
    · exact Or.inr ⟨fun y => by rw [hen]; exact h1 _, h2⟩
end

end BubbleTreeCover
end MonopoleEquations
