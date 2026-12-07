import MonopoleEquations.BubbleTreeModels.ParameterMomentContinuity
open scoped ContDiff Topology RealInnerProductSpace ENNReal
open MeasureTheory Metric Filter Set
noncomputable section
set_option synthInstance.maxHeartbeats 400000
namespace MonopoleEquations
namespace PositiveScaleParameterMeasure
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

set_option maxHeartbeats 1600000 in
theorem exists_index_momentFunctional_hasDiscreteStabilizer [Fact ClosedBallsNoOneParameterOrbits] [Fact MomentsHaveDiscreteStabilizer] [MeasurableSpace X] {B : LiftedPrincipalBundle P 𝒜} (M : ℝ → CompatibleMetric B) {N k : ℕ}
    (C : ChartCutoffs 𝒜) (H : InvariantProbabilityMeasures r s) (ε₀ : ℝ) (T : BubbleTree B N k) (σ : BubbleTreeShape 𝒜) (hσ : σ.IsAdmissible)
    (as₀ : Fin σ.numNodes → Option (Fin T.numVertices)) (θ₀ : σ.ParameterSpace r s) (hθ₀ : θ₀ ∈ positiveScales σ) (hwt0 : T.weightDensity M C σ as₀ θ₀ ε₀ ≠ 0)
    (L : ℕ) (col : Fin L → LinearCoordinate σ V N) (hcol : ∀ l, (col l).IsAdmissible)
    (hinj : ∀ c : Fin k → ℝ, (∀ l, ∑ j, c j * T.evalSampleFunctional M C σ as₀ θ₀ j (col l) = 0) → c = 0)
    (Γ : Finset (StandardInnerSpaceEnd k)) (hΓ : ∀ g ∈ Γ, g ∈ unitary (StandardInnerSpaceEnd k))
    (hrec : ∀ as θ, θ ∈ closure {θ | θ ∈ positiveScales σ ∧ T.weightDensity M C σ as θ ε₀ ≠ 0} →
      (∀ c : FrameInvariantCoordinate σ r s V, c.IsAdmissible → T.evalCoordinate M C σ as θ c = T.evalCoordinate M C σ as₀ θ₀ c) →
      ∃ g ∈ Γ, ∀ j l, T.evalSampleFunctional M C σ as θ j (col l) = ∑ i, g.entry j i * T.evalSampleFunctional M C σ as₀ θ₀ i (col l))
    (hK : ∀ as, ∃ K, IsCompact K ∧ K ⊆ positiveScales σ ∧ ∀ θ ∈ positiveScales σ, T.weightDensity M C σ as θ ε₀ ≠ 0 → θ ∈ K)
    (hwc : ∀ as, ContinuousOn (fun θ => T.weightDensity M C σ as θ ε₀) (positiveScales σ))
    (hw0 : ∀ as, ∀ θ ∈ positiveScales σ, 0 ≤ T.weightDensity M C σ as θ ε₀)
    (hcc : ∀ as, ∀ θ ∈ positiveScales σ, θ ∈ closure {θ | θ ∈ positiveScales σ ∧ T.weightDensity M C σ as θ ε₀ ≠ 0} →
      (∀ c : FrameInvariantCoordinate σ r s V, c.IsAdmissible → ContinuousAt (fun θ => T.evalCoordinate M C σ as θ c) θ) ∧
      ∀ j l, ContinuousAt (fun θ => T.evalSampleFunctional M C σ as θ j (col l)) θ) :
    ∃ α : MomentFunctionalIndex 𝒜 r s V N, ∀ R : OrthogonalRep k (MomentSpaceUpToOrder k α.numSampleFunctionals α.momentOrder), (∀ g, R.toFun g = MomentSpaceUpToOrder.act g) →
      R.HasDiscreteStabilizer (T.momentFunctional M C H ε₀ α) := by
  classical
  have hBo := opensGenerateMeasurable_parameterSpace σ (r := r) (s := s)
  let G : (Fin σ.numNodes → Option (Fin T.numVertices)) → Set (σ.ParameterSpace r s) := fun as => {θ | θ ∈ positiveScales σ ∧ T.weightDensity M C σ as θ ε₀ ≠ 0}
  let Zs : (Fin σ.numNodes → Option (Fin T.numVertices)) → Set (σ.ParameterSpace r s) := fun as => closure (G as)
  choose K hKc hKP hKw using hK
  have hGK : ∀ as, G as ⊆ K as := fun as θ h => hKw as θ h.1 h.2
  have hZK : ∀ as, Zs as ⊆ K as := fun as => closure_minimal (hGK as) (hKc as).isClosed
  have hZc : ∀ as, IsCompact (Zs as) := fun as => (hKc as).of_isClosed_subset isClosed_closure (hZK as)
  have hZP : ∀ as, Zs as ⊆ positiveScales σ := fun as => (hZK as).trans (hKP as)
  have hGo : ∀ as, IsOpen (G as) := fun as =>
    (hwc as).isOpen_inter_preimage (isOpen_positiveScales σ) (isOpen_compl_singleton (x := (0 : ℝ)))
  have hGZ : ∀ as, G as ⊆ Zs as := fun as => subset_closure
  let smp : (Fin σ.numNodes → Option (Fin T.numVertices)) → σ.ParameterSpace r s → FrameSamples k L := fun as θ =>
    WithLp.toLp 2 fun q => T.evalSampleFunctional M C σ as θ q.1 (col q.2)
  let X0 : FrameSamples k L := smp as₀ θ₀
  let F : Finset (FrameSamples k L) := Γ.image fun g => FrameSamples.act g X0
  have hFinj : ∀ Y ∈ F, ∀ c : Fin k → ℝ, (∀ l, ∑ a, c a * Y (a, l) = 0) → c = 0 := by
    intro Y hY
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hY
    exact rows_independent_act_of_mem_unitary g (hΓ g hg) X0 hinj
  obtain ⟨δ, hδ, harc⟩ := (Fact.out : ClosedBallsNoOneParameterOrbits) k L F hFinj
  have hcoZ : ∀ as (c : {c : FrameInvariantCoordinate σ r s V // c.IsAdmissible}), ContinuousOn (fun θ => T.evalCoordinate M C σ as θ c.1) (Zs as) :=
    fun as c θ hθ => ((hcc as θ (hZP as hθ) hθ).1 c.1 c.2).continuousWithinAt
  have hsmZ : ∀ as, ContinuousOn (smp as) (Zs as) := fun as =>
    continuousOn_toLp fun q θ hθ => ((hcc as θ (hZP as hθ) hθ).2 q.1 q.2).continuousWithinAt
  have hFm : ∀ as, ∀ θ ∈ Zs as, (∀ c : {c : FrameInvariantCoordinate σ r s V // c.IsAdmissible}, T.evalCoordinate M C σ as θ c.1 = T.evalCoordinate M C σ as₀ θ₀ c.1) →
      smp as θ ∈ (F : Set (FrameSamples k L)) := by
    intro as θ hθ hc
    obtain ⟨g, hg, hcol'⟩ := hrec as θ hθ fun c hc' => hc ⟨c, hc'⟩
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨g, hg, ?_⟩)
    ext q
    simp only [smp, X0, FrameSamples.act, hcol' q.1 q.2]
  obtain ⟨S, ρ, hρ, hsep⟩ := exists_finset_dist_lt_of_coordinates_near Zs hZc (fun as θ (c : {c : FrameInvariantCoordinate σ r s V // c.IsAdmissible}) => T.evalCoordinate M C σ as θ c.1)
    (fun c => T.evalCoordinate M C σ as₀ θ₀ c.1) smp hcoZ hsmZ (F : Set (FrameSamples k L)) hFm δ hδ
  let m := S.card
  let e := S.equivFin
  let coF : Fin m → FrameInvariantCoordinate σ r s V := fun j => (e.symm j).1.1
  let cov : (Fin σ.numNodes → Option (Fin T.numVertices)) → σ.ParameterSpace r s → StandardInnerSpace m := fun as θ =>
    WithLp.toLp 2 fun j => T.evalCoordinate M C σ as θ (coF j)
  obtain ⟨Ψ, hΨt, hΨ0, hΨ1, hΨd⟩ := exists_smooth_bump_eq_one m (cov as₀ θ₀) ρ hρ
  have hΨsep : ∀ as θ, Ψ (cov as θ) ≠ 0 → ∀ c ∈ S, |T.evalCoordinate M C σ as θ c.1 - T.evalCoordinate M C σ as₀ θ₀ c.1| < ρ := by
    intro as θ h c hc
    have hd := hΨd _ h
    have h2 := PiLp.norm_apply_le (cov as θ - cov as₀ θ₀) (e ⟨c, hc⟩)
    rw [← dist_eq_norm] at h2
    have h3 : (cov as θ - cov as₀ θ₀).ofLp (e ⟨c, hc⟩) = T.evalCoordinate M C σ as θ c.1 - T.evalCoordinate M C σ as₀ θ₀ c.1 := by
      simp [cov, coF]
    rw [h3, Real.norm_eq_abs] at h2
    exact lt_of_le_of_lt h2 hd
  let f : (Fin σ.numNodes → Option (Fin T.numVertices)) → σ.ParameterSpace r s → ℝ := fun as θ => T.weightDensity M C σ as θ ε₀ * Ψ (cov as θ)
  let w' : (Fin σ.numNodes → Option (Fin T.numVertices)) → σ.ParameterSpace r s → ℝ := fun as => (G as).indicator (f as)
  let Xs : (Fin σ.numNodes → Option (Fin T.numVertices)) → σ.ParameterSpace r s → FrameSamples k L := fun as => (G as).indicator (smp as)
  have hΨc : Continuous Ψ := hΨt.1.continuous
  have hcovG : ∀ as, ContinuousOn (cov as) (G as) := fun as =>
    continuousOn_toLp fun j θ hθ => ((hcc as θ hθ.1 (subset_closure hθ)).1 (coF j) (e.symm j).1.2).continuousWithinAt
  have hfG : ∀ as, ContinuousOn (f as) (G as) := fun as =>
    ((hwc as).mono fun θ h => h.1).mul (hΨc.comp_continuousOn (hcovG as))
  have hsmG : ∀ as, ContinuousOn (smp as) (G as) := fun as => (hsmZ as).mono (hGZ as)
  obtain ⟨bΨ, hbΨ⟩ := hΨc.bounded_above_of_compact_support hΨt.2
  have hwb : ∀ as, ∃ b, ∀ θ ∈ K as, ‖T.weightDensity M C σ as θ ε₀‖ ≤ b := fun as =>
    (hKc as).exists_bound_of_continuousOn ((hwc as).mono (hKP as))
  choose bw hbw using hwb
  have hpb : ∀ as (J : ℕ), ∃ b, ∀ θ ∈ Zs as, ‖FrameSamples.moments J (smp as θ)‖ ≤ b := fun as J =>
    (hZc as).exists_bound_of_continuousOn ((continuous_moments J).comp_continuousOn (hsmZ as))
  choose bp hbp using hpb
  have hfb : ∀ as, ∀ θ ∈ G as, ‖f as θ‖ ≤ max (bw as * bΨ) 0 := by
    intro as θ hθ
    refine le_trans ?_ (le_max_left _ _)
    rw [norm_mul]
    exact mul_le_mul (hbw as θ (hGK as hθ)) (hbΨ _) (norm_nonneg _)
      (le_trans (norm_nonneg _) (hbw as θ (hGK as hθ)))
  have hwi : ∀ as, Integrable (w' as) (σ.parameterMeasure H) := fun as =>
    integrable_indicator_of_continuousOn_of_bounded (σ.parameterMeasure H) (G as) (K as) (hGo as) (hGK as) (hKc as).isClosed.measurableSet (parameterMeasure_lt_top_of_isCompact σ H (hKc as))
      (f as) (hfG as) _ (le_max_right _ _) (hfb as)
  have hw0' : ∀ as θ, 0 ≤ w' as θ := by
    intro as θ
    by_cases h : θ ∈ G as
    · simp only [w', indicator_of_mem h]; exact mul_nonneg (hw0 as θ h.1) (hΨ0 _)
    · simp only [w', indicator_of_notMem h, le_refl]
  have hpos : 0 < ∫ θ, w' as₀ θ ∂(σ.parameterMeasure H) := by
    rw [integral_pos_iff_support_of_nonneg (hw0' as₀) (hwi as₀)]
    have h0 : θ₀ ∈ G as₀ := ⟨hθ₀, hwt0⟩
    have hf0 : 0 < f as₀ θ₀ := by
      simp only [f, hΨ1, mul_one]
      exact lt_of_le_of_ne (hw0 as₀ θ₀ hθ₀) (Ne.symm hwt0)
    have hev : ∀ᶠ θ in 𝓝 θ₀, θ ∈ Function.support (w' as₀) := by
      filter_upwards [(hGo as₀).mem_nhds h0,
        ((hfG as₀).continuousAt ((hGo as₀).mem_nhds h0)).eventually (Ioi_mem_nhds hf0)] with θ h1 h2
      simp only [Function.mem_support, w', indicator_of_mem h1]
      exact ne_of_gt h2
    obtain ⟨t, ht, hto, htm⟩ := _root_.mem_nhds_iff.mp hev
    exact lt_of_lt_of_le (parameterMeasure_pos_of_isOpen σ H hto htm hθ₀) (measure_mono ht)
  have hXm : ∀ as, AEStronglyMeasurable (Xs as) (σ.parameterMeasure H) := fun as =>
    (aestronglyMeasurable_indicator_iff (hGo as).measurableSet).mpr
      ((hsmG as).aestronglyMeasurable (hGo as).measurableSet)
  have hXN : ∀ as θ, w' as θ ≠ 0 → Xs as θ ∈ ⋃ Y ∈ F, closedBall Y δ := by
    intro as θ h
    have hG : θ ∈ G as := by
      by_contra hn; exact h (indicator_of_notMem hn _)
    have hf : f as θ ≠ 0 := by simpa [w', indicator_of_mem hG] using h
    have hΨ : Ψ (cov as θ) ≠ 0 := right_ne_zero_of_mul hf
    obtain ⟨Y, hY, hd⟩ := hsep as θ (hGZ as hG) (fun c hc => hΨsep as θ hΨ c hc)
    simp only [Xs, indicator_of_mem hG]
    exact mem_iUnion₂.mpr ⟨Y, Finset.mem_coe.mp hY, mem_closedBall.mpr hd.le⟩
  have hint : ∀ as (J : ℕ), Integrable (fun θ => w' as θ • FrameSamples.moments J (Xs as θ)) (σ.parameterMeasure H) := by
    intro as J
    have e1 : (fun θ => w' as θ • FrameSamples.moments J (Xs as θ)) =
        (G as).indicator (fun θ => f as θ • FrameSamples.moments J (smp as θ)) := by
      funext θ
      by_cases h : θ ∈ G as
      · simp only [w', Xs, indicator_of_mem h]
      · simp only [w', Xs, indicator_of_notMem h, zero_smul]
    rw [e1]
    refine integrable_indicator_of_continuousOn_of_bounded (σ.parameterMeasure H) (G as) (K as) (hGo as) (hGK as) (hKc as).isClosed.measurableSet
      (parameterMeasure_lt_top_of_isCompact σ H (hKc as)) _ ((hfG as).smul ((continuous_moments J).comp_continuousOn (hsmG as)))
      (max (bw as * bΨ) 0 * max (bp as J) 0) (mul_nonneg (le_max_right _ _) (le_max_right _ _)) ?_
    intro θ hθ
    rw [norm_smul]
    exact mul_le_mul (hfb as θ hθ) (le_trans (hbp as J θ (hGZ as hθ)) (le_max_left _ _)) (norm_nonneg _)
      (le_max_right _ _)
  obtain ⟨J, hJ⟩ := exists_hasDiscreteStabilizer_sum_integral_moments (σ.parameterMeasure H) w' Xs (⋃ Y ∈ F, closedBall Y δ)
    (F.isCompact_biUnion fun Y _ => isCompact_closedBall Y δ) harc hwi hw0' ⟨as₀, hpos⟩ hXm hXN hint
  refine ⟨⟨σ, m, coF, Ψ, L, col, J, ⟨hσ, fun j => (e.symm j).1.2, hΨt, hΨ0, hcol⟩⟩, fun R hR => ?_⟩
  have h := hJ R hR
  convert h using 2
  unfold BubbleTree.momentFunctional
  refine Finset.sum_congr rfl fun as _ => integral_congr_ae ?_
  filter_upwards [ae_mem_positiveScales σ H] with θ hθ
  by_cases hz : T.weightDensity M C σ as θ ε₀ = 0
  · have hn : θ ∉ G as := fun h => h.2 hz
    simp only [w', Xs, indicator_of_notMem hn, zero_smul, BubbleTree.weight]
    simp [hz]
  · have hm : θ ∈ G as := ⟨hθ, hz⟩
    simp only [w', Xs, indicator_of_mem hm]
    rfl

end PositiveScaleParameterMeasure
end MonopoleEquations
