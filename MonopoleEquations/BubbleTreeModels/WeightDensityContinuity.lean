import MonopoleEquations.BubbleTreeModels.NeckGaugeTransitionContinuity
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BubbleTreeContinuity
variable {r s k : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜} {p : ThickeningChoice 𝒜 r s V}
  {T : BubbleTree B p.numWords k} {𝒟 : DeformationPath B} {ε₀ : ℝ} {C : ChartCutoffs 𝒜} {σ : BubbleTreeShape 𝒜}
  {as : Fin σ.numNodes → Option (Fin T.numVertices)} {θ : σ.ParameterSpace r s}

theorem conditions_of_weightDensity_ne_zero (h : T.weightDensity 𝒟.metric C σ as θ ε₀ ≠ 0) : T.IsParentCompatible σ as ∧
    (∀ a, ((𝒜.chartTarget a).Nonempty → C.innerCutoff a (θ.1 a).1 ≠ 0) ∧ (¬(𝒜.chartTarget a).Nonempty → ‖(θ.1 a).1‖ < 2)) ∧
    ∀ i, (T.localModel 𝒟.metric C (σ.chartIndex i) (as i)).innerCutoff (θ.2 i).1 ≠ 0 ∧
      1 < σ.bound * (T.localModel 𝒟.metric C (σ.chartIndex i) (as i)).energySpread (θ.2 i).1 (θ.2 i).2.1 ∧ T.scaleRatio σ as θ i < 1 / 2 := by
  have ha : T.IsParentCompatible σ as := by
    by_contra ha
    exact h (if_neg ha)
  simp only [BubbleTree.weightDensity, if_pos ha, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.mem_univ,
    forall_true_left] at h
  refine ⟨ha, fun a => ⟨fun hU => ?_, fun hU => norm_lt_two_of_unitBallBump_ne_zero ?_⟩, fun i => ⟨(h.2 i).1.1.1.1.1,
    left_lt_of_one_sub_smoothStepDown_ne_zero (by norm_num) (h.2 i).1.1.1.2, lt_right_of_smoothStepDown_ne_zero (by norm_num) (h.2 i).1.1.2⟩⟩
  · have := h.1 a
    rwa [if_pos (show ∃ x, x ∈ 𝒜.chartTarget a from hU)] at this
  · have := h.1 a
    rwa [if_neg (show ¬∃ x, x ∈ 𝒜.chartTarget a from hU)] at this

theorem weightDensity_nonneg (hθ : ∀ i, 0 < (θ.2 i).2.1) : 0 ≤ T.weightDensity 𝒟.metric C σ as θ ε₀ := by
  unfold BubbleTree.weightDensity
  split_ifs
  · refine mul_nonneg (Finset.prod_nonneg fun a _ => ?_) (Finset.prod_nonneg fun i _ => ?_)
    · split_ifs
      exacts [(C.cutoffs_nonneg_le_one a _).1, unitBallBump_nonneg _]
    refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ?_ (div_nonneg
      (inv_nonneg.2 (abs_nonneg _)) (pow_pos (hθ i) _).le)) (sub_nonneg.2 (smoothStepDown_le_one _ _ _)))
      (smoothStepDown_nonneg _ _ _)) (unitBallBump_nonneg _)) (smoothStepDown_nonneg _ _ _)
    cases as i with
    | none => exact (C.cutoffs_nonneg_le_one _ _).1
    | some v =>
      simp only [BubbleTree.localModel]
      split_ifs
      exacts [(C.cutoffs_nonneg_le_one _ _).1, le_rfl]
  · exact le_rfl

theorem scale_le_one_of_root_of_weightDensity_ne_zero (hσ : σ.IsAdmissible) (hθ : ∀ i, 0 < (θ.2 i).2.1) (h : T.weightDensity 𝒟.metric C σ as θ ε₀ ≠ 0) (i : Fin σ.numNodes) :
    as i = none → (θ.2 i).2.1 ≤ 1 := by
  obtain ⟨ha, -, h⟩ := conditions_of_weightDensity_ne_zero h
  induction i using WellFoundedLT.induction with
  | ind i ih =>
  intro hi
  have e : as i = T.parentVertex σ as i := (ha i).resolve_right fun ⟨c, hc, _⟩ => by simp [hi] at hc
  have h1 := (h i).2.2
  rw [BubbleTree.scaleRatio, if_pos e, div_lt_iff₀ (parentScale_pos hθ i)] at h1
  have : BubbleTree.parentScale σ θ i ≤ 1 := by
    unfold BubbleTree.parentScale
    unfold BubbleTree.parentVertex at e
    cases hp : σ.parent i with
    | none => exact le_rfl
    | some j => rw [hp, hi] at e; exact ih j (hσ.2 i j hp).1 e.symm
  linarith [hθ i]

variable [MeasurableSpace X]
theorem NondegenerateAssignment.exists_bounds_of_weightDensity_ne_zero [Fact LeftRightMulIsDoubleCover] (h : NondegenerateAssignment T 𝒟 ε₀ C σ as) (i : Fin σ.numNodes) : ∃ l0 > 0, ∃ R : ℝ, ∀ θ : σ.ParameterSpace r s,
    (∀ i, 0 < (θ.2 i).2.1) → T.weightDensity 𝒟.metric C σ as θ ε₀ ≠ 0 →
      ‖(θ.2 i).1‖ ≤ R ∧ l0 ≤ (θ.2 i).2.1 ∧ (θ.2 i).2.1 ≤ R := by
  have hN : 0 < σ.bound := one_pos.trans_le h.shape_isAdmissible.1
  have hs : ∀ θ : σ.ParameterSpace r s, T.weightDensity 𝒟.metric C σ as θ ε₀ ≠ 0 →
      σ.bound⁻¹ ≤ (T.localModel 𝒟.metric C (σ.chartIndex i) (as i)).energySpread (θ.2 i).1 (θ.2 i).2.1 := fun θ hw => by
    rw [inv_le_iff_one_le_mul₀' hN]; exact ((conditions_of_weightDensity_ne_zero hw).2.2 i).2.1.le
  have hρ : ∀ θ : σ.ParameterSpace r s, T.weightDensity 𝒟.metric C σ as θ ε₀ ≠ 0 →
      (θ.2 i).1 ∈ tsupport (T.localModel 𝒟.metric C (σ.chartIndex i) (as i)).innerCutoff := fun θ hw =>
    subset_tsupport _ ((conditions_of_weightDensity_ne_zero hw).2.2 i).1
  have g := h.isRegularOn i
  cases hi : as i with
  | none =>
    rw [hi] at g hs hρ
    have hK := isCompact_tsupport_innerCutoff C (σ.chartIndex i)
    obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn (g.frame_isSmoothOn.contDiffOn.continuousOn.mono g.innerCutoff_continuous_tsupport_subset_nonneg.2.1)
    obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn continuousOn_id
    obtain ⟨l0, h0, hl⟩ := exists_pos_le_scale_of_le_energySpread _ g.functional_isIntegral (max D 0) (le_max_right _ _) (inv_pos.2 hN)
    exact ⟨l0, h0, max R 1, fun θ hθ hw => ⟨le_max_of_le_left (hR _ (hρ θ hw)),
      hl _ _ (hθ i) (g.frame_isSmoothOn.isInvertible _ (g.innerCutoff_continuous_tsupport_subset_nonneg.2.1 (hρ θ hw))) (le_max_of_le_left (hD _ (hρ θ hw))) (hs θ hw),
      le_max_of_le_right (scale_le_one_of_root_of_weightDensity_ne_zero h.shape_isAdmissible hθ hw i hi)⟩⟩
  | some v =>
    rw [hi] at g hs
    have hf := norm_localModel_frame_apply_vertex C h.isAdmissible (h.basePoint_mem_source i v hi)
    obtain ⟨l0, h0, hl⟩ := exists_pos_le_scale_of_le_energySpread _ g.functional_isIntegral 1 zero_le_one (inv_pos.2 hN)
    obtain ⟨R, hR⟩ := exists_bound_of_le_energySpread _ g.functional_isIntegral (fun y w => by
      rw [← hf y, (g.frame_isSmoothOn.isInvertible y trivial).self_apply_inverse]) (inv_pos.2 hN)
    exact ⟨l0, h0, R, fun θ hθ hw => ⟨(hR _ _ (hθ i) (hs θ hw)).1, hl _ _ (hθ i) (g.frame_isSmoothOn.isInvertible _ trivial)
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by rw [hf, one_mul]) (hs θ hw),
      (hR _ _ (hθ i) (hs θ hw)).2⟩⟩

theorem NondegenerateAssignment.exists_isCompact_contains_support [Fact LeftRightMulIsDoubleCover] [Fact FactorwiseNormalizeIsSmoothRetraction] (h : NondegenerateAssignment T 𝒟 ε₀ C σ as) :
    ∃ K : Set (σ.ParameterSpace r s), IsCompact K ∧ (∀ θ ∈ K, ∀ i, 0 < (θ.2 i).2.1) ∧
      ∀ θ : σ.ParameterSpace r s, (∀ i, 0 < (θ.2 i).2.1) → T.weightDensity 𝒟.metric C σ as θ ε₀ ≠ 0 → θ ∈ K := by
  have hG : ∀ r s, IsCompact (univ : Set (GaugeGroup r s)) := fun r s =>
    (isCompact_iff_compactSpace.1 ((Fact.out : FactorwiseNormalizeIsSmoothRetraction) r s).1).isCompact_univ
  choose l0 h0 R hR using h.exists_bounds_of_weightDensity_ne_zero
  refine ⟨(univ.pi fun a => (tsupport (C.innerCutoff a) ∪ closedBall 0 2) ×ˢ univ) ×ˢ
    (univ.pi fun i => closedBall 0 (R i) ×ˢ Icc (l0 i) (R i) ×ˢ univ ×ˢ univ),
    (isCompact_univ_pi fun a => ((isCompact_tsupport_innerCutoff C a).union (isCompact_closedBall _ _)).prod (hG _ _)).prod
      (isCompact_univ_pi fun i => (isCompact_closedBall _ _).prod (isCompact_Icc.prod ((hG _ _).prod (hG _ _)))),
    fun θ hθ i => (h0 i).trans_le (hθ.2 i trivial).2.1.1, fun θ hθ hw => ⟨fun a _ => ⟨?_, trivial⟩,
      fun i _ => ⟨mem_closedBall_zero_iff.2 (hR i θ hθ hw).1, (hR i θ hθ hw).2, trivial, trivial⟩⟩⟩
  by_cases hU : (𝒜.chartTarget a).Nonempty
  · exact .inl (subset_tsupport _ (((conditions_of_weightDensity_ne_zero hw).2.1 a).1 hU))
  · exact .inr (mem_closedBall_zero_iff.2 (((conditions_of_weightDensity_ne_zero hw).2.1 a).2 hU).le)

theorem NondegenerateAssignment.parametersInDomain_mem_nhds_of_mem_closure_support (h : NondegenerateAssignment T 𝒟 ε₀ C σ as) (hθ : ∀ i, 0 < (θ.2 i).2.1)
    (hc : θ ∈ closure {θ : σ.ParameterSpace r s | T.weightDensity 𝒟.metric C σ as θ ε₀ ≠ 0}) : {θ : σ.ParameterSpace r s | ParametersInDomain σ as θ} ∈ 𝓝 θ := by
  have c1 : ∀ a, Continuous fun θ : σ.ParameterSpace r s => (θ.1 a).1 := fun a => (continuous_rootParameters_apply continuous_id a).fst
  have c2 : ∀ i, Continuous fun θ : σ.ParameterSpace r s => θ.2 i := fun i => continuous_bubbleParameters_apply continuous_id i
  have e1 : ∀ᶠ x : σ.ParameterSpace r s in 𝓝 θ, ∀ i, 0 < (x.2 i).2.1 := eventually_all.2 fun i =>
    continuousAt_const.eventually_lt (c2 i).snd.fst.continuousAt (hθ i)
  have e2 : ∀ᶠ x : σ.ParameterSpace r s in 𝓝 θ, ∀ i, (x.2 i).1 ∈ localModelDomain 𝒜 (σ.chartIndex i) (as i) := eventually_all.2 fun i =>
    (c2 i).fst.continuousAt.eventually_mem ((h.isRegularOn i).frame_isSmoothOn.isOpen.mem_nhds ((h.isRegularOn i).innerCutoff_continuous_tsupport_subset_nonneg.2.1
      (closure_minimal (t := (fun x : σ.ParameterSpace r s => (x.2 i).1) ⁻¹' tsupport (T.localModel 𝒟.metric C (σ.chartIndex i) (as i)).innerCutoff)
        (fun x hx => subset_tsupport (T.localModel 𝒟.metric C (σ.chartIndex i) (as i)).innerCutoff ((conditions_of_weightDensity_ne_zero hx).2.2 i).1)
        ((isClosed_tsupport _).preimage (c2 i).fst) hc)))
  have e3 : ∀ᶠ x : σ.ParameterSpace r s in 𝓝 θ, ∀ a, (𝒜.chartTarget a).Nonempty → (x.1 a).1 ∈ 𝒜.chartTarget a := eventually_all.2 fun a =>
    eventually_imp_distrib_left.2 fun hU =>
    (c1 a).continuousAt.eventually_mem ((h.root_isRegularOn a).frame_isSmoothOn.isOpen.mem_nhds ((h.root_isRegularOn a).innerCutoff_continuous_tsupport_subset_nonneg.2.1
      (closure_minimal (t := (fun x : σ.ParameterSpace r s => (x.1 a).1) ⁻¹' tsupport (C.innerCutoff a))
        (fun x hx => subset_tsupport (C.innerCutoff a) (((conditions_of_weightDensity_ne_zero hx).2.1 a).1 hU))
        ((isClosed_tsupport _).preimage (c1 a)) hc)))
  filter_upwards [e1, e2, e3] with x h1 h2 h3 using ⟨h1, h2, h3⟩

theorem continuousAt_of_mem_nhds_of_continuous_restrict {α : Type*} [TopologicalSpace α] {O : Set α} {f : α → ℝ} {x : α} (hO : O ∈ 𝓝 x)
    (hf : Continuous fun t : O => f t.1) : ContinuousAt f x :=
  (continuousOn_iff_continuous_domRestrict.2 hf).continuousAt hO

end BubbleTreeContinuity
open BubbleTreeContinuity

theorem continuousWeightDensityOnTree [Fact SegmentTransportProperties] [Fact LeftRightMulIsDoubleCover] [Fact TwoChartConnectionProperties] [Fact FieldStrengthPullbackNaturality] [Fact FactorwiseNormalizeIsSmoothRetraction] :
    ContinuousWeightDensityOnTree := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ _ P 𝒜 B hB 𝒟 hS p ε₀ k C T hε hT σ hσ as
  by_cases hz : ∃ θ : σ.ParameterSpace r s, T.weightDensity 𝒟.metric C σ as θ ε₀ ≠ 0
  swap
  · have hz : ∀ θ : σ.ParameterSpace r s, T.weightDensity 𝒟.metric C σ as θ ε₀ = 0 := by simpa using hz
    simp only [hz, ne_eq, not_true_eq_false, and_false, ofPred_false, closure_empty, mem_empty_iff_false,
      false_imp_iff, implies_true, le_refl, and_true]
    exact ⟨⟨∅, isCompact_empty, fun _ h => h.elim⟩, continuousOn_const⟩
  obtain ⟨θ₁, h₁⟩ := hz
  have src : ∀ i v, as i = some v → T.basePoint v ∈ (𝒜.chart (σ.chartIndex i)).source := fun i v hi => by
    have := ((conditions_of_weightDensity_ne_zero h₁).2.2 i).1
    rw [hi] at this
    by_contra hv
    exact this (if_neg hv)
  have h : NondegenerateAssignment T 𝒟 ε₀ C σ as := by
    refine ⟨hS.isAdmissible, hT, hσ, (conditions_of_weightDensity_ne_zero h₁).1, src, isRegularOn_localModel_root C hS.hasConvexCharts hT, fun i => ?_⟩
    cases hi : as i with
    | none => exact isRegularOn_localModel_root C hS.hasConvexCharts hT _
    | some v => exact isRegularOn_univ_localModel_vertex C hS.isAdmissible hT (src i v hi)
  refine ⟨h.exists_isCompact_contains_support, fun θ hθ => ContinuousAt.continuousWithinAt ?_, fun θ => weightDensity_nonneg, fun θ hθ hc => ?_⟩
  · by_cases hc : θ ∈ closure {θ : σ.ParameterSpace r s | T.weightDensity 𝒟.metric C σ as θ ε₀ ≠ 0}
    · exact continuousAt_of_mem_nhds_of_continuous_restrict (h.parametersInDomain_mem_nhds_of_mem_closure_support hθ hc) (h.continuous_weightDensity continuous_subtype_val fun t => t.2)
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hc] with x hx
      by_contra hne
      exact hx (subset_closure fun e => hne e.symm)
  · have hm := h.parametersInDomain_mem_nhds_of_mem_closure_support hθ (closure_mono (fun x hx => hx.2) hc)
    exact ⟨fun c hc => continuousAt_of_mem_nhds_of_continuous_restrict hm (h.continuous_evalCoordinate continuous_subtype_val (fun t => t.2) c hc),
      fun j c hc => continuousAt_of_mem_nhds_of_continuous_restrict hm (h.continuous_evalSampleFunctional continuous_subtype_val (fun t => t.2) j c hc)⟩

instance instFactContinuousWeightDensityOnTree
    [Fact SegmentTransportProperties] [Fact LeftRightMulIsDoubleCover] [Fact TwoChartConnectionProperties] [Fact FieldStrengthPullbackNaturality] [Fact FactorwiseNormalizeIsSmoothRetraction] : Fact ContinuousWeightDensityOnTree :=
  ⟨continuousWeightDensityOnTree⟩

end MonopoleEquations
