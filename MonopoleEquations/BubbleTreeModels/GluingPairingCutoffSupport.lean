import MonopoleEquations.BubbleTreeModels.GluingPairingLocalModelBounds
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion NNReal ENNReal
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.GluingPairingDistControl
open MonopoleEquations.MomentDistControlledDependence MonopoleEquations.CoordinateDistControl

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜}

section
variable {N k : ℕ} (T : BubbleTree B N k) (M : ℝ → CompatibleMetric B) (C : ChartCutoffs 𝒜) {σ : BubbleTreeShape 𝒜}
  {as : Fin σ.numNodes → Option (Fin T.numVertices)} (θ : σ.ParameterSpace r s) {i : Fin σ.numNodes}

theorem neckGaugeTransition_eq_of_eq_parentVertex (e : as i = T.parentVertex σ as i) (z : RealFourSpace) : T.neckGaugeTransition M C σ as θ i z =
    (T.localModel M C (σ.chartIndex i) (as i)).outerCutoff ((T.localModel M C (σ.chartIndex i) (as i)).affineChart (θ.2 i) (√(BubbleTree.parentScale σ θ i / (θ.2 i).2.1) • z)) •
      (star (segmentParallelTransport (T.localModel M C (σ.chartIndex i) (as i)).potential (θ.2 i).1
        ((T.localModel M C (σ.chartIndex i) (as i)).affineChart (θ.2 i) (√(BubbleTree.parentScale σ θ i / (θ.2 i).2.1) • z)) * (θ.2 i).2.2.2.1) *
      (segmentParallelTransport (T.localModel M C (σ.chartIndex i) (as i)).potential (BubbleTree.parentBasePoint σ θ i)
        ((T.localModel M C (σ.chartIndex i) (as i)).affineChart (θ.2 i) (√(BubbleTree.parentScale σ θ i / (θ.2 i).2.1) • z)) * (BubbleTree.parentFrame σ θ i).1)) := by
  simp only [BubbleTree.neckGaugeTransition, BubbleTree.neckCrossingVertex, if_pos e, ChartPotentialData.radialGauge]

theorem neckGaugeTransition_eq_of_ne_parentVertex {c : Fin T.numVertices} (e : as i ≠ T.parentVertex σ as i) (h : as i = some c) (z : RealFourSpace) : T.neckGaugeTransition M C σ as θ i z =
    star (θ.2 i).2.2.2.1 * (T.bubble c).transportFromInfinity (θ.2 i).1
      (‖z‖⁻¹ • (T.localModel M C (σ.chartIndex i) (some c)).frame 0 (leftRightMulCLM ((θ.2 i).2.2.1.1.1 0) 1 z)) * star (T.gaugeIdentificationInChart (σ.chartIndex i) c) *
      (segmentParallelTransport (T.localModel M C (σ.chartIndex i) (T.parentVertex σ as i)).potential (BubbleTree.parentBasePoint σ θ i) (T.attachingPointInChart (σ.chartIndex i) c) * (BubbleTree.parentFrame σ θ i).1) := by
  have hc : T.neckCrossingVertex σ as i = some c := (if_neg e).trans h
  simp only [BubbleTree.neckGaugeTransition, hc, ChartPotentialData.radialGauge]
  rw [h]

theorem localModel_innerCutoff_ne_zero_of_eq_some {c : Fin T.numVertices} (h : as i = some c) {y : RealFourSpace} (hρ : (T.localModel M C (σ.chartIndex i) (as i)).innerCutoff y ≠ 0) (y' : RealFourSpace) :
    (T.localModel M C (σ.chartIndex i) (some c)).innerCutoff y' ≠ 0 := by
  rw [h] at hρ; exact hρ

theorem innerCutoff_attachingPointInChart_ne_zero {a : Fin 𝒜.numCharts} {c : Fin T.numVertices} {op : Option (Fin T.numVertices)} (hpar : T.parent c = op)
    (hn : C.innerCutoff a (𝒜.chart a (T.basePoint c)) ≠ 0) {py : RealFourSpace} (hpy : (T.localModel M C a op).innerCutoff py ≠ 0) :
    (T.localModel M C a op).innerCutoff (T.attachingPointInChart a c) ≠ 0 := by
  cases op with
  | none => simpa only [BubbleTree.attachingPointInChart, hpar, if_true, BubbleTree.localModel] using hn
  | some u => exact hpy

theorem norm_affineChart_sub_le [Fact LeftRightMulIsDoubleCover] {k : ℕ} (Λ Λ' : ChartPotentialData r s V k) (ξ : BubbleParameters r s) (w : RealFourSpace) :
    ‖Λ.affineChart ξ w - Λ'.affineChart ξ w‖ ≤ |ξ.2.1| * ‖w‖ * ‖Λ.frame ξ.1 - Λ'.frame ξ.1‖ := by
  have e : Λ.affineChart ξ w - Λ'.affineChart ξ w = ξ.2.1 • (Λ.frame ξ.1 - Λ'.frame ξ.1) (leftRightMulCLM (ξ.2.2.1.1.1 0) 1 w) := by
    simp only [ChartPotentialData.affineChart, ChartPotentialData.linearPart, _root_.smul_apply, ContinuousLinearMap.comp_apply,
      _root_.sub_apply, smul_sub]
    abel
  rw [e, norm_smul, Real.norm_eq_abs, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine ((Λ.frame ξ.1 - Λ'.frame ξ.1).le_opNorm _).trans ?_
  rw [((Fact.out : LeftRightMulIsDoubleCover).2.2.1 _ 1 (BubbleTreeContinuity.gaugeGroup_one_zero_norm_eq_one _) norm_one).1, mul_comm]

theorem norm_affineChart_le [Fact LeftRightMulIsDoubleCover] {k : ℕ} (Λ : ChartPotentialData r s V k) (ξ : BubbleParameters r s) (w : RealFourSpace) :
    ‖Λ.affineChart ξ w‖ ≤ ‖ξ.1‖ + |ξ.2.1| * ‖w‖ * ‖Λ.frame ξ.1‖ := by
  simp only [ChartPotentialData.affineChart, ChartPotentialData.linearPart, _root_.smul_apply, ContinuousLinearMap.comp_apply]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_smul, Real.norm_eq_abs, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine ((Λ.frame ξ.1).le_opNorm _).trans ?_
  rw [((Fact.out : LeftRightMulIsDoubleCover).2.2.1 _ 1 (BubbleTreeContinuity.gaugeGroup_one_zero_norm_eq_one _) norm_one).1, mul_comm]
end

theorem exists_norm_le_of_isCompact {σ : BubbleTreeShape 𝒜} {K : Set (σ.ParameterSpace r s)} (hK : IsCompact K) (hKp : ∀ θ ∈ K, ∀ i, 0 < (θ.2 i).2.1)
    (i : Fin σ.numNodes) : ∃ R, 0 ≤ R ∧ ∀ θ ∈ K, ‖(θ.2 i).1‖ ≤ R ∧ ‖BubbleTree.parentBasePoint σ θ i‖ ≤ R ∧
      |(θ.2 i).2.1| * (√(BubbleTree.parentScale σ θ i / (θ.2 i).2.1) * 2) ≤ R := by
  have n := BubbleTreeContinuity.continuous_bubbleParameters_apply (σ := σ) (r := r) (s := s) continuous_id i
  obtain ⟨R1, h1, b1⟩ := exists_norm_le_of_isCompact_of_continuousOn hK n.fst.continuousOn
  obtain ⟨R2, h2, b2⟩ := exists_norm_le_of_isCompact_of_continuousOn hK (BubbleTreeContinuity.continuous_parentBasePoint (σ := σ) (r := r) (s := s) continuous_id i).continuousOn
  obtain ⟨R3, h3, b3⟩ := exists_norm_le_of_isCompact_of_continuousOn (f := fun θ : σ.ParameterSpace r s => |(θ.2 i).2.1| * (√(BubbleTree.parentScale σ θ i / (θ.2 i).2.1) * 2)) hK
    (n.snd.fst.abs.continuousOn.mul ((((BubbleTreeContinuity.continuous_parentScale (σ := σ) (r := r) (s := s) continuous_id i).continuousOn.div
      n.snd.fst.continuousOn fun θ hθ => (hKp θ hθ i).ne').sqrt).mul continuousOn_const))
  refine ⟨R1 + R2 + R3, by positivity, fun θ hθ => ⟨?_, ?_, ?_⟩⟩
  · have : ‖(θ.2 i).1‖ ≤ R1 := b1 θ hθ
    linarith
  · have : ‖BubbleTree.parentBasePoint σ θ i‖ ≤ R2 := b2 θ hθ
    linarith
  have := (le_abs_self _).trans (b3 θ hθ)
  linarith

variable [MeasurableSpace X] {𝒟 : DeformationPath B} {p : ThickeningChoice 𝒜 r s V} {F : DistControlledTreeFamilyData B p} {ε₀ : ℝ} {C : ChartCutoffs 𝒜} {x₀ : StandardInnerSpace F.paramDim}
  {σ : BubbleTreeShape 𝒜} {as : Fin σ.numNodes → Option (Fin F.numVertices)} {K : Set (σ.ParameterSpace r s)}

theorem nondegenerateAssignment_of_weightDensity_ne_zero [Fact LeftRightMulIsDoubleCover] [Fact TwoChartConnectionProperties] [Fact FieldStrengthPullbackNaturality] [FiniteDimensional ℝ V] (hS : StandingHypotheses 𝒟)
    (hH : F.Hypotheses 𝒟 ε₀) (hσ : σ.IsAdmissible) {x : StandardInnerSpace F.paramDim} (hx : x ∈ F.domain) {θ : σ.ParameterSpace r s}
    (hw : (F.tree x).weightDensity 𝒟.metric C σ as θ ε₀ ≠ 0) : BubbleTreeContinuity.NondegenerateAssignment (F.tree x) 𝒟 ε₀ C σ as := by
  have hT := hH.tree_isAdmissible x hx
  have src : ∀ i v, as i = some v → (F.tree x).basePoint v ∈ (𝒜.chart (σ.chartIndex i)).source := fun i v hi =>
    (isVertexInCutoffSupport_of_innerCutoff_ne_zero (localModel_innerCutoff_ne_zero_of_eq_some (F.tree x) 𝒟.metric C hi ((BubbleTreeContinuity.conditions_of_weightDensity_ne_zero hw).2.2 i).1 0)).1
  refine ⟨hS.isAdmissible, hT, hσ, (BubbleTreeContinuity.conditions_of_weightDensity_ne_zero hw).1, src, BubbleTreeContinuity.isRegularOn_localModel_root C hS.hasConvexCharts hT, fun i => ?_⟩
  cases hi : as i with
  | none => exact BubbleTreeContinuity.isRegularOn_localModel_root C hS.hasConvexCharts hT _
  | some v => exact BubbleTreeContinuity.isRegularOn_univ_localModel_vertex C hS.isAdmissible hT (src i v hi)

theorem parametersInDomain_of_weightDensity_ne_zero {x : StandardInnerSpace F.paramDim} {θ : σ.ParameterSpace r s} (h : BubbleTreeContinuity.NondegenerateAssignment (F.tree x) 𝒟 ε₀ C σ as)
    (hp : ∀ i, 0 < (θ.2 i).2.1) (hw : (F.tree x).weightDensity 𝒟.metric C σ as θ ε₀ ≠ 0) : BubbleTreeContinuity.ParametersInDomain σ as θ :=
  ⟨hp, fun i => (h.isRegularOn i).innerCutoff_continuous_tsupport_subset_nonneg.2.1 (subset_tsupport _ ((BubbleTreeContinuity.conditions_of_weightDensity_ne_zero hw).2.2 i).1),
    fun a hU => (h.root_isRegularOn a).innerCutoff_continuous_tsupport_subset_nonneg.2.1 (subset_tsupport _ (((BubbleTreeContinuity.conditions_of_weightDensity_ne_zero hw).2.1 a).1 hU))⟩

theorem innerCutoff_parentBasePoint_ne_zero {x : StandardInnerSpace F.paramDim} {θ : σ.ParameterSpace r s} (h : BubbleTreeContinuity.NondegenerateAssignment (F.tree x) 𝒟 ε₀ C σ as)
    (hp : ∀ i, 0 < (θ.2 i).2.1) (hw : (F.tree x).weightDensity 𝒟.metric C σ as θ ε₀ ≠ 0) (i : Fin σ.numNodes) :
    ((F.tree x).localModel 𝒟.metric C (σ.chartIndex i) ((F.tree x).parentVertex σ as i)).innerCutoff (BubbleTree.parentBasePoint σ θ i) ≠ 0 := by
  have := h.footPoint_mem_localModelDomain (parametersInDomain_of_weightDensity_ne_zero h hp hw) i
  unfold BubbleTree.parentBasePoint
  unfold BubbleTree.parentVertex at this ⊢
  cases hp : σ.parent i with
  | none => rw [hp] at this; exact ((BubbleTreeContinuity.conditions_of_weightDensity_ne_zero hw).2.1 _).1 ⟨_, this⟩
  | some j => rw [(h.shape_isAdmissible.2 i j hp).2]; exact ((BubbleTreeContinuity.conditions_of_weightDensity_ne_zero hw).2.2 j).1

theorem controlled_gluingPairing_of_neckGaugeTransition_sub_le [Fact SegmentTransportProperties] [Fact LeftRightMulIsDoubleCover] [Fact TwoChartConnectionProperties] [Fact FieldStrengthPullbackNaturality] [FiniteDimensional ℝ V] (hS : StandingHypotheses 𝒟)
    (hH : F.Hypotheses 𝒟 ε₀) (hσ : σ.IsAdmissible) (hKp : ∀ θ ∈ K, ∀ i, 0 < (θ.2 i).2.1) {i : Fin σ.numNodes} {φ : RealFourSpace → ℝ}
    {ℓ : GaugeAmbientAlgebra r s →L[ℝ] ℝ} (hc : (FrameInvariantCoordinate.gluingPairing i φ ℓ : FrameInvariantCoordinate σ r s V).IsAdmissible) {U : Set (StandardInnerSpace F.paramDim)} (hU : U ∈ 𝓝[F.domain] x₀)
    (hUD : U ⊆ F.domain) {L : ℝ}
    (h : ∀ x ∈ U, ∀ x' ∈ U, ∀ θ ∈ K, (F.tree x).weightDensity 𝒟.metric C σ as θ ε₀ ≠ 0 → (F.tree x').weightDensity 𝒟.metric C σ as θ ε₀ ≠ 0 →
      ∀ z ∈ annulus 0 1 2, ‖(F.tree x).neckGaugeTransition 𝒟.metric C σ as θ i z - (F.tree x').neckGaugeTransition 𝒟.metric C σ as θ i z‖ ≤ L * dist x x') :
    CoordinateLocallyDistControlled 𝒟 F ε₀ C x₀ σ as K (.gluingPairing i φ ℓ) := by
  refine ⟨U, hU, (∫ z, |φ z|) * (‖ℓ‖ * L), fun x hx x' hx' θ hθ hw hw' => ?_⟩
  have hcont : ∀ x ∈ F.domain, (F.tree x).weightDensity 𝒟.metric C σ as θ ε₀ ≠ 0 →
      ContinuousOn (fun z => ℓ ((F.tree x).neckGaugeTransition 𝒟.metric C σ as θ i z)) {0}ᶜ := fun x hx hw z hz => by
    have hC := nondegenerateAssignment_of_weightDensity_ne_zero hS hH hσ hx hw
    exact (ℓ.continuous.continuousAt.comp' (hC.continuousAt_neckGaugeTransition (τ := fun _ : RealFourSpace => θ) continuous_const
      (fun _ => parametersInDomain_of_weightDensity_ne_zero hC (hKp θ hθ) hw) i continuous_id hz)).continuousWithinAt
  have hsub : tsupport φ ⊆ {0}ᶜ := fun z hz h0 => (hc.2 hz).2 (by simp [show z = 0 from h0])
  refine (abs_integral_mul_sub_integral_mul_le hc.1.1.continuous hc.1.2 isOpen_compl_singleton hsub (hcont x (hUD hx) hw)
    (hcont x' (hUD hx') hw') (δ := ‖ℓ‖ * L * dist x x') fun z hz => ?_).trans (le_of_eq (by ring))
  rw [← map_sub, ← Real.norm_eq_abs, mul_assoc]
  exact (ℓ.le_opNorm _).trans (mul_le_mul_of_nonneg_left (h x hx x' hx' θ hθ hw hw' z (hc.2 hz)) (norm_nonneg _))

end MonopoleEquations.GluingPairingDistControl
