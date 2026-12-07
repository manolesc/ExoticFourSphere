import MonopoleEquations.BubbleTreeModels.TreeCoverParameterDimension
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion NNReal
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BubbleTreeCover

theorem IsAdmissibleUpToFrames.replace_frames {X' : Type} [MeasurableSpace X'] {r s : ℕ} {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [TopologicalSpace X'] [ChartedSpace RealFourSpace X'] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X'}
    {B : LiftedPrincipalBundle P 𝒜} {𝒟 : DeformationPath B} {p : ThickeningChoice 𝒜 r s V} {k : ℕ} {T : BubbleTree B p.numWords k} {ε₀ : ℝ}
    (h : IsAdmissibleUpToFrames 𝒟 T ε₀) (χ0 : Fin k → ThickenedTargetSpace 𝒜 V p.numWords) (χv : Fin k → Fin T.numVertices → RealFourSpace → V) :
    IsAdmissibleUpToFrames 𝒟 { T with baseComponent := χ0, bubbleComponent := χv } ε₀ :=
  ⟨h.isSolution, h.lt_of_parent_eq, h.basePoint_mem_source, h.norm_spinFrame_eq_one, h.siblings_ne, h.bubble_valid, h.stable⟩

theorem exists_coverIndex_of_isLimitTree [Fact ThickeningSpaceGaugeNaturality] [Fact RotateAndReframeInvariance] [Fact TwoChartConnectionProperties] [Fact ZeroEnergyConnectionTrivial] [Fact CentredConnectionChartsExist] [Fact MomentFunctionalIsoInvariance]
    [Fact MomentFunctionalEquivariance] [Fact IntegralOfCompatibleFamily] [Fact HasSmoothSectionCalculus] [Fact HasAssociatedBundleCocycles] {r s : ℕ} {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {X : Type} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ConnectedSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X]
    [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} (hB : GaugeEquivalentOffFinite B B) {𝒟 : DeformationPath B}
    (hS : StandingHypotheses 𝒟) {p : ThickeningChoice 𝒜 r s V} {ε₀ : ℝ} (hε₀ : 0 < ε₀) {k : ℕ} (C : ChartCutoffs 𝒜) (H : InvariantProbabilityMeasures r s)
    {b ε : ℝ} (hch : IsGoodThickening 𝒟 p b ε) {Dt : TreeChartData B p.numWords p.extension.numConstraints} (hG : IsRegularCoverData 𝒟 p b ε Dt)
    (T' : BubbleTree B p.numWords k) (hL : IsLimitTree 𝒟 p b ε ε₀ T') :
    ∃ ix : CoverIndex Dt k, ix.paramDim < k ∧ ∃ x ∈ admissibleParamSet 𝒟 p ε₀ ix, ∃ g ∈ unitary (StandardInnerSpaceEnd k),
      T'.stabilizedSectionCoords 𝒟.metric = g ((ix.tree x).stabilizedSectionCoords 𝒟.metric) ∧
      ∀ α, T'.momentFunctional 𝒟.metric C H ε₀ α = MomentSpaceUpToOrder.act g ((ix.tree x).momentFunctional 𝒟.metric C H ε₀ α) := by
  have hP := hS.isAdmissible
  have hT := hL.isAdmissible
  have hN := hL.isNormal
  obtain ⟨d, hd⟩ : ∃ d, p.finrankSpan (T'.bundle.metric 𝒟.metric T'.configuration.time) T'.configuration.configuration = d := ⟨_, rfl⟩
  obtain ⟨hqN, i0, ζ, hζ, h, hh, hz⟩ := hG.root_covers d T'.bundle T'.configuration hL.memThickenedRegion hL.time_mem_Icc hd
  have hrank : p.numWords + d + ∑ v, (T'.bubble v).codiffSelfDualKernelDim ≤ k + p.extension.numConstraints := by have := hL.dim_sum_le; rwa [hd] at this
  have hroot : ∀ v, T'.parent v = none → h (T'.chartIndex v) (T'.attachingPoint v) ∈ unitary (GaugeAmbientAlgebra r s) := fun v hv => by
    rw [(hT.basePoint_mem_chart_source v).2 hv]
    exact (hh.1 (T'.chartIndex v)).mem_unitary _ ((𝒜.chart (T'.chartIndex v)).map_source (hT.basePoint_mem_chart_source v).1)
  obtain ⟨U, hU⟩ := exists_forall_isAdmissibleVertexData (Dt := Dt) T' h (fun v Xv hX => exists_isAdmissibleVertexData hG hP T' hε₀ hT hN v Xv hX) hroot
    (fun v q hq => (hT.parent_lt_and_basePoint_eq v q hq).1)
  set Xv : Fin T'.numVertices → GaugeAmbientAlgebra r s := fun v => gaugeAtAttachingPoint T' h (fun q => (U q).2.2.1) v with hXv
  have hXu : ∀ v, Xv v ∈ unitary (GaugeAmbientAlgebra r s) := by
    intro v
    simp only [hXv, gaugeAtAttachingPoint]
    cases hp : T'.parent v with
    | none => simpa using hroot v hp
    | some q => simpa using (hU q).2.2.2.1.isSmoothUnitaryOn_chartZero.mem_unitary _ (mem_univ _)
  have hX : ∀ v, Xv v * T'.gaugeIdentification v ∈ unitary (GaugeAmbientAlgebra r s) := fun v => Submonoid.mul_mem _ (hXu v) (hT.norm_spinFrame_eq_one_and_unitary v).2.2
  choose rt hrt using exists_root_same_point_and_chart T' hT
  have hO0 : (flatBubble : TwoChartConnection r s).chiralAdjointL2Kernel P = {0} :=
    ((Fact.out : ZeroEnergyConnectionTrivial) r s V P (fun _ => 0) hP flatBubble flatBubble_isSmoothAntiSelfDual energy_flatBubble).2.1
  let S := Fin ((Dt.rootCharts d).numFrameVectors i0) ⊕ Σ v : Fin T'.numVertices, Fin (U v).1.numSections
  let ix0 : CoverIndex Dt (Fintype.card S) := coverIndexOfTree T' rt (attachmentKind T') U d i0 (Fintype.equivFin S).symm
  obtain ⟨x, hxζ, hxv, hxa⟩ := exists_param_of_coords ix0 ζ (fun v => (U v).2.1) T'.attachingPoint (fun v hv => by
      change attachmentKind T' v = 1 at hv
      unfold attachmentKind at hv
      split_ifs at hv with h1 h2 h3 <;> first | assumption | exact absurd hv (by decide))
    (fun v hv => by
      change attachmentKind T' v = 2 at hv
      unfold attachmentKind at hv
      split_ifs at hv with h1 h2 h3 <;> first | assumption | exact absurd hv (by decide))
  have hxζ' : ix0.rootParamProj x ∈ (Dt.rootCharts d).domain i0 := by rw [hxζ]; exact hζ
  have hz' : ((Dt.rootCharts d).configuration i0 (ix0.rootParamProj x)).EqOnTargets (T'.configuration.gaugeTransform (T'.bundle.metric 𝒟.metric) h) := by rw [hxζ]; exact hz
  have hIso : ∀ v, (turnFramingThenRotate (T'.bubble v) (Xv v * T'.gaugeIdentification v) (U v).2.2.2.2).BasedIsomorphism ((U v).1.connection (ix0.vertexParamProj v x))
      (U v).2.2.1 (U v).2.2.2.1 := fun v => by rw [hxv v]; exact (hU v).2.2.2.1
  have hvx2 : ∀ v, ((U v).1.connection (ix0.vertexParamProj v x)).IsSmoothAntiSelfDual := fun v => by rw [hxv v]; exact (hU v).2.2.2.2.1
  have hvD : ∀ v, ix0.vertexParamProj v x ∈ (ix0.combinatorics.vertexKind v).domain := fun v => by
    change ix0.vertexParamProj v x ∈ (U v).1.domain
    rw [hxv v]; exact (hU v).2.2.1
  have hFt : IsOrthonormalFrameOfSum p (((Dt.rootCharts d).bundle i0).metric 𝒟.metric ((Dt.rootCharts d).configuration i0 (ix0.rootParamProj x)).time) ((Dt.rootCharts d).configuration i0 (ix0.rootParamProj x)).configuration
      (fun v => (U v).1.connection (ix0.vertexParamProj v x)) (gaugedChartFrame P h T'.baseComponent)
      (gaugedVertexFrame P (fun v => (U v).2.2.1) (fun v => (U v).2.2.2.2) T'.bubbleComponent) :=
    isOrthonormalFrameOfSum_gauged_of_basedIsomorphism hB hS hch.isAdmissible_and_pos.1 T' hT ((Dt.rootCharts d).bundle i0) ((Dt.rootCharts d).configuration i0 (ix0.rootParamProj x)) h hh hz'
      ((hG.root_regular_of_mem d i0).1 _ hxζ').1.isSolution.matterField_mem_smoothSections (fun v => (U v).1.connection (ix0.vertexParamProj v x)) (fun v => Xv v * T'.gaugeIdentification v)
      (fun v => (U v).2.2.2.2) (fun v => (U v).2.2.1) (fun v => (U v).2.2.2.1) hX (fun v => (hU v).1)
      hIso hvx2
  have hb0 := tree_frame_orthonormal_and_spanning hG hO0 ix0 x hxζ' hvD
  have hFb : IsOrthonormalFrameOfSum p (((Dt.rootCharts d).bundle i0).metric 𝒟.metric ((Dt.rootCharts d).configuration i0 (ix0.rootParamProj x)).time) ((Dt.rootCharts d).configuration i0 (ix0.rootParamProj x)).configuration
      (fun v => (U v).1.connection (ix0.vertexParamProj v x)) (ix0.rootFrame x) (ix0.vertexFrame x) := ⟨hb0.1, hb0.2.1, hb0.2.2⟩
  have hcount : Fintype.card S = k := card_eq_of_isOrthonormalFrameOfSum hP p _ _ _ _ _ _ _ hFb hFt
  let eq : Fin k ≃ S := (Fintype.equivFinOfCardEq hcount).symm
  let ix : CoverIndex Dt k := coverIndexOfTree T' rt (attachmentKind T') U d i0 eq
  have hdim : ix.paramDim < k := paramDim_coverIndexOfTree_lt T' hT hN hL.numVertices_ne_zero d hrank hqN Xv U hU rt i0 eq
  have hsok : IsAdmissibleUpToFrames 𝒟 (ix.tree x) ε₀ := isAdmissibleUpToFrames_coverIndexOfTree_tree hG hP T' hT Xv hX U hU rt hrt (attachmentKind T') d i0 eq x hxζ' hxv hxa
  have hvD' : ∀ v, ix.vertexParamProj v x ∈ (ix.combinatorics.vertexKind v).domain := hvD
  have hb := tree_frame_orthonormal_and_spanning hG hO0 ix x hxζ' hvD'
  have hadm : (ix.tree x).IsAdmissible 𝒟 ε₀ := isAdmissible_of_isOrthonormalFrameOfSum hsok ⟨hb.1, hb.2.1, hb.2.2⟩
  have hA : x ∈ admissibleParamSet 𝒟 p ε₀ ix := ⟨hxζ', hvD', hadm⟩
  let F0 := gaugedChartFrame P h T'.baseComponent
  let Fv := gaugedVertexFrame P (fun v => (U v).2.2.1) (fun v => (U v).2.2.2.2) T'.bubbleComponent
  let T0' : BubbleTree B p.numWords k := { ix.tree x with baseComponent := F0, bubbleComponent := Fv }
  have hadm' : T0'.IsAdmissible 𝒟 ε₀ := isAdmissible_of_isOrthonormalFrameOfSum (hsok.replace_frames _ _) hFt
  have hpt : ∀ v, (𝒜.chart (T'.chartIndex v)).symm (ix0.attachingPoint x (rt v)) = T'.basePoint v := by
    intro v
    obtain ⟨h1, h2, h3⟩ := hrt v
    have hxa' : ∀ w : Fin T'.numVertices, ix0.attachingPoint x w = T'.attachingPoint w := hxa
    rw [hxa', (hT.basePoint_mem_chart_source (rt v)).2 h1, h3, ← h2]
    have := (hT.basePoint_mem_chart_source (rt v)).1
    rw [h3] at this
    exact (𝒜.chart (T'.chartIndex v)).left_inv this
  have hq1 : ∀ c v, T'.parent c = some v → (U v).2.2.2.2 = 1 := fun c v hcv => (hU v).2.1 (by
    have h1 : v.val < c.val := (hT.parent_lt_and_basePoint_eq c v hcv).1
    have h2 := c.isLt
    omega)
  have hI0 : BubbleTree.IsIsomorphism 𝒟.metric T0' T' (Equiv.refl _) h (fun v => ((0 : RealFourSpace), (1 : ℝ), (U v).2.2.2.2))
      (fun v => (U v).2.2.1) :=
    treeIsomorphism_of_basedIsomorphism hP 𝒟.metric T' hT.bubble_isInstanton hN.spinFrame_snd_eq_one ((Dt.rootCharts d).bundle i0) ((Dt.rootCharts d).configuration i0 (ix.rootParamProj x)) h hh hz'
      (fun v => (𝒜.chart (T'.chartIndex v)).symm (ix.attachingPoint x (rt v))) hpt (ix.attachingPoint x) (funext hxa)
      (fun v => (U v).1.connection (ix.vertexParamProj v x)) (fun v => Xv v * T'.gaugeIdentification v) (fun v => (U v).2.2.2.2)
      (fun v => (U v).2.2.1) (fun v => (U v).2.2.2.1) (fun v => rfl) hXu (fun v => (hT.norm_spinFrame_eq_one_and_unitary v).2.2)
      (fun v => (hU v).1) hq1 hIso hvx2 _ _
  have hFr : BubbleTree.FramesCorrespond (P := P) T0' T' (Equiv.refl _) h (fun v => ((0 : RealFourSpace), (1 : ℝ), (U v).2.2.2.2))
      (fun v => (U v).2.2.1) :=
    treeFrameIsomorphism_gauged T' ((Dt.rootCharts d).bundle i0) ((Dt.rootCharts d).configuration i0 (ix.rootParamProj x)) h
      (fun v => (𝒜.chart (T'.chartIndex v)).symm (ix.attachingPoint x (rt v))) (ix.attachingPoint x) (fun v => (U v).1.connection (ix.vertexParamProj v x))
      (fun v => (U v).2.2.2.2) (fun v => (U v).2.2.1)
  obtain ⟨hsec, hmom⟩ := (Fact.out : MomentFunctionalIsoInvariance) r s V X P 𝒜 B hB 𝒟 hS p ε₀ k C H hε₀ T0' T' (Equiv.refl _) h _ _
    hadm' hT hI0 hFr
  obtain ⟨-, -, -, hall⟩ := (Fact.out : MomentFunctionalEquivariance) r s V X P 𝒜 B hB 𝒟 hS p ε₀ k C H hε₀ (ix.tree x) hadm 1 (one_mem _)
  obtain ⟨g, hg, hgeq⟩ := hall T0'.baseComponent T0'.bubbleComponent hadm'
  obtain ⟨-, hs, hm, -⟩ := (Fact.out : MomentFunctionalEquivariance) r s V X P 𝒜 B hB 𝒟 hS p ε₀ k C H hε₀ (ix.tree x) hadm g hg
  have hT0 : T0' = (ix.tree x).changeFrame g := hgeq.symm
  refine ⟨ix, hdim, x, hA, g, hg, ?_, fun α => ?_⟩
  · rw [← hsec, hT0, hs]
  · rw [← hmom α, hT0, hm α]

end BubbleTreeCover
end MonopoleEquations
