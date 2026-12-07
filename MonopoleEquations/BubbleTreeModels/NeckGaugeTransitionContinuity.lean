import MonopoleEquations.BubbleTreeModels.NondegenerateTreeAssignment
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BubbleTreeContinuity
variable {r s k : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜} {p : ThickeningChoice 𝒜 r s V}
  {T : BubbleTree B p.numWords k} {𝒟 : DeformationPath B} {ε₀ : ℝ} {C : ChartCutoffs 𝒜} {σ : BubbleTreeShape 𝒜}
  {as : Fin σ.numNodes → Option (Fin T.numVertices)} {S : Type*} [TopologicalSpace S] {τ : S → σ.ParameterSpace r s} {θ : σ.ParameterSpace r s}

theorem continuousAt_comp_of_eventually_mem {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] {f : E → F} {O : Set E}
    (hf : ContinuousOn f O) {u : S → E} {t : S} (hu : ContinuousAt u t) (h : ∀ᶠ x in 𝓝 t, u x ∈ O) :
    ContinuousAt (fun t => f (u t)) t :=
  (hf _ h.self_of_nhds).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hu, h⟩)

theorem continuousAt_inf_of_eventually_norm_eq_one {v : TwoChartConnection r s} (hc : ContinuousOn (fun w : RealFourSpace × RealFourSpace => v.transportFromInfinity w.1 w.2) (univ ×ˢ sphere 0 1))
    {a b : S → RealFourSpace} {t : S} (ha : ContinuousAt a t) (hb : ContinuousAt b t) (h : ∀ᶠ x in 𝓝 t, ‖b x‖ = 1) :
    ContinuousAt (fun t => v.transportFromInfinity (a t) (b t)) t :=
  continuousAt_comp_of_eventually_mem (u := fun t => (a t, b t)) hc (ha.prodMk hb)
    (h.mono fun _ hx => ⟨trivial, mem_sphere_zero_iff_norm.2 hx⟩)

theorem NondegenerateAssignment.continuousAt_neckGaugeTransition [Fact SegmentTransportProperties] [Fact LeftRightMulIsDoubleCover] [Fact TwoChartConnectionProperties] [FiniteDimensional ℝ V] (h : NondegenerateAssignment T 𝒟 ε₀ C σ as)
    (hτ : Continuous τ) (hI : ∀ t, ParametersInDomain σ as (τ t)) (i : Fin σ.numNodes) {z : S → RealFourSpace} (hz : Continuous z) {t : S}
    (h0 : z t ≠ 0) : ContinuousAt (fun t => T.neckGaugeTransition 𝒟.metric C σ as (τ t) i (z t)) t := by
  have g := h.isRegularOn i
  have n := continuous_bubbleParameters_apply hτ i
  have py := (continuous_parentBasePoint hτ i).continuousAt (x := t)
  have pg := (continuous_parentFrame hτ i).continuousAt (x := t)
  have pm := h.parentBasePoint_mem_localModelDomain (hI t) i
  rcases h.neckCrossingVertex_eq_none_or_exists i with ⟨h1, h2⟩ | ⟨c, h1, h2, h3⟩
  · simp only [BubbleTree.neckGaugeTransition, h1]
    have u := (g.continuous_affineChart n (fun t => (hI t).basePoint_mem_localModelDomain i) ((((continuous_parentScale hτ i).div₀ n.snd.fst
      fun t => ((hI t).scale_pos i).ne').sqrt).fun_smul hz)).continuousAt (x := t)
    refine continuousAt_comp_smul_of_mem_tsupport g.continuous_outerCutoff_and_tsupport_subset.1 u fun m => ?_
    have m := g.continuous_outerCutoff_and_tsupport_subset.2 m
    rw [← h2] at pm
    exact (g.continuousAt_radialGauge n.fst.continuousAt n.snd.snd.snd.continuousAt u ((hI t).basePoint_mem_localModelDomain i) m).star.fun_mul
      (g.continuousAt_radialGauge py pg u pm m)
  · simp only [BubbleTree.neckGaugeTransition, h1]
    obtain ⟨-, -, -, -, -, hc, -⟩ := (Fact.out : TwoChartConnectionProperties) r s V P (fun _ => 0) h.isQuaternionicUnitary (T.bubble c) (h.isAdmissible.bubble_isInstanton c)
    refine ContinuousAt.fun_mul (ContinuousAt.fun_mul (ContinuousAt.fun_mul ?_ ?_) continuousAt_const) ?_
    · exact (continuous_subtype_val.comp' n.snd.snd.snd).continuousAt.star
    · refine continuousAt_inf_of_eventually_norm_eq_one hc n.fst.continuousAt ((hz.norm.continuousAt.inv₀ (norm_ne_zero_iff.2 h0)).fun_smul
        ((ContinuousLinearMap.continuous _).comp' ((continuous_leftRightMulCLM_gaugeGroup.comp' n.snd.snd.fst).clm_apply hz)).continuousAt) ?_
      filter_upwards [hz.continuousAt.eventually_ne h0] with x hx
      rw [norm_smul, h2, norm_localModel_frame_apply_vertex C h.isAdmissible (h.basePoint_mem_source i c h2),
        ((Fact.out : LeftRightMulIsDoubleCover).2.2.1 _ 1 (gaugeGroup_one_zero_norm_eq_one _) norm_one).1, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
    · exact (h.isRegularOn_parentLocalModel i).continuousAt_radialGauge py pg continuousAt_const pm (h.attachingPointInChart_mem_localModelDomain h2 h3)

theorem NondegenerateAssignment.continuous_evalCoordinate [Fact SegmentTransportProperties] [Fact LeftRightMulIsDoubleCover] [Fact TwoChartConnectionProperties] [FiniteDimensional ℝ V] (h : NondegenerateAssignment T 𝒟 ε₀ C σ as)
    (hτ : Continuous τ) (hI : ∀ t, ParametersInDomain σ as (τ t)) (c : FrameInvariantCoordinate σ r s V) (hc : c.IsAdmissible) :
    Continuous fun t => T.evalCoordinate 𝒟.metric C σ as (τ t) c := by
  cases c with
  | chartPairing a φ ℓ =>
    exact (h.root_isRegularOn a).continuous_holonomyPairing (κ := fun _ => id) (continuous_rootParameters_apply hτ a).fst (fun hU t => (hI t).rootPoint_mem_chartTarget a hU) (continuous_rootParameters_apply hτ a).snd
      continuous_snd hc ℓ
  | vertexPairing i φ ℓ =>
    exact (h.isRegularOn i).continuous_holonomyPairing (κ := fun t => (T.localModel 𝒟.metric C (σ.chartIndex i) (as i)).affineChart ((τ t).2 i)) (continuous_bubbleParameters_apply hτ i).fst
      (fun _ t => (hI t).basePoint_mem_localModelDomain i) (continuous_bubbleParameters_apply hτ i).snd.snd.snd
      ((h.isRegularOn i).continuous_affineChart ((continuous_bubbleParameters_apply hτ i).comp' continuous_fst) (fun q => (hI q.1).basePoint_mem_localModelDomain i) continuous_snd) hc ℓ
  | baseCoord a m => exact (PiLp.continuous_apply 2 _ m).comp' (continuous_rootParameters_apply hτ a).fst
  | transition a b φ ℓ =>
    refine continuous_integral_mul_of_hasCompactSupport hc.1.1.continuous hc.1.2 fun q hq => ℓ.continuous.continuousAt.comp' ?_
    have hq := hc.2 hq
    have I := ((𝒟.metric T.configuration.time).isTransition a b).isLocalIsometry
    have ra := ((continuous_rootParameters_apply hτ a).comp' (continuous_fst (Y := RealFourSpace))).continuousAt (x := q)
    have rb := ((continuous_rootParameters_apply hτ b).comp' (continuous_fst (Y := RealFourSpace))).continuousAt (x := q)
    refine ContinuousAt.fun_mul (ContinuousAt.fun_mul ?_ ?_) ?_
    · exact ((h.root_isRegularOn a).continuousAt_radialGauge ra.fst ra.snd continuousAt_snd ((hI _).rootPoint_mem_chartTarget a ⟨_, hq.1⟩) hq.1).star
    · exact (continuousAt_comp_of_continuousOn_of_isOpen (T.bundle.1.contDiffOn_liftedTransition a b).continuousOn I.source_smoothOn.isOpen continuousAt_snd hq).snd.snd
    · exact (h.root_isRegularOn b).continuousAt_radialGauge rb.fst rb.snd (continuousAt_comp_of_continuousOn_of_isOpen I.contDiffOn.continuousOn I.source_smoothOn.isOpen continuousAt_snd hq)
        ((hI _).rootPoint_mem_chartTarget b ⟨_, I.mapsTo hq⟩) (I.mapsTo hq)
  | fieldPairing a φ v =>
    exact (h.root_isRegularOn a).continuous_sectionPairing h.isQuaternionicUnitary (κ := fun _ => id) (c := fun _ => 1) (continuous_rootParameters_apply hτ a).fst
      (fun hU t => (hI t).rootPoint_mem_chartTarget a hU) (continuous_rootParameters_apply hτ a).snd continuous_snd continuous_const
      (h.isAdmissible.isSolution.isSmoothConfiguration.isSmoothSection.1 a).continuousOn hc v
  | scaleRatio i => exact continuous_scaleRatio hτ hI i
  | position i m => exact (PiLp.continuous_apply 2 _ m).comp' (h.continuous_parentInverseChart_footPoint hτ hI i)
  | gluingPairing i φ ℓ =>
    refine continuous_integral_mul_of_hasCompactSupport hc.1.1.continuous hc.1.2 fun q hq => ℓ.continuous.continuousAt.comp' ?_
    refine h.continuousAt_neckGaugeTransition (τ := fun q : S × RealFourSpace => τ q.1) (hτ.comp' continuous_fst) (fun q => hI q.1) i
      continuous_snd fun h0 => (hc.2 hq).2 ?_
    simp [h0]

theorem NondegenerateAssignment.continuous_evalSampleFunctional [Fact SegmentTransportProperties] (h : NondegenerateAssignment T 𝒟 ε₀ C σ as)
    (hτ : Continuous τ) (hI : ∀ t, ParametersInDomain σ as (τ t)) (j : Fin k) (c : LinearCoordinate σ V p.numWords) (hc : c.IsAdmissible) :
    Continuous fun t => T.evalSampleFunctional 𝒟.metric C σ as (τ t) j c := by
  cases c with
  | chartPairing a φ v =>
    exact (h.root_isRegularOn a).continuous_sectionPairing h.isQuaternionicUnitary (κ := fun _ => id) (c := fun _ => 1) (continuous_rootParameters_apply hτ a).fst
      (fun hU t => (hI t).rootPoint_mem_chartTarget a hU) (continuous_rootParameters_apply hτ a).snd continuous_snd continuous_const
      ((h.root_isRegularOn a).continuousOn_localSections j) hc v
  | vertexPairing i φ v =>
    exact (h.isRegularOn i).continuous_sectionPairing h.isQuaternionicUnitary (κ := fun t => (T.localModel 𝒟.metric C (σ.chartIndex i) (as i)).affineChart ((τ t).2 i))
      (continuous_bubbleParameters_apply hτ i).fst (fun _ t => (hI t).basePoint_mem_localModelDomain i) (continuous_bubbleParameters_apply hτ i).snd.snd.snd
      ((h.isRegularOn i).continuous_affineChart ((continuous_bubbleParameters_apply hτ i).comp' continuous_fst) (fun q => (hI q.1).basePoint_mem_localModelDomain i) continuous_snd)
      ((continuous_bubbleParameters_apply hτ i).snd.fst.pow 2) ((h.isRegularOn i).continuousOn_localSections j) hc v
  | fstCoord m => exact continuous_const
  | sndCoord m => exact continuous_const

end BubbleTreeContinuity
end MonopoleEquations
