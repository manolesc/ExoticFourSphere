import MonopoleEquations.BubbleTreeModels.NodeTransformParameterMeasure
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion NNReal ENNReal
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.MomentIntegralContinuity

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

theorem smoothStepDown_nonneg_and_le_one (a b x : ℝ) : 0 ≤ smoothStepDown a b x ∧ smoothStepDown a b x ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
theorem abs_smoothStepDown_le_one (a b x : ℝ) : |smoothStepDown a b x| ≤ 1 := by
  rw [abs_of_nonneg (smoothStepDown_nonneg_and_le_one a b x).1]; exact (smoothStepDown_nonneg_and_le_one a b x).2
theorem abs_one_sub_smoothStepDown_le_one (a b x : ℝ) : |1 - smoothStepDown a b x| ≤ 1 := by
  have := smoothStepDown_nonneg_and_le_one a b x
  rw [abs_le]; constructor <;> linarith
theorem lt_of_smoothStepDown_ne_zero {a b x : ℝ} (hab : a < b) (h : smoothStepDown a b x ≠ 0) : x < b := by
  by_contra hx
  exact h (Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))
theorem lt_of_one_sub_smoothStepDown_ne_zero {a b x : ℝ} (hab : a < b) (h : 1 - smoothStepDown a b x ≠ 0) : a < x := by
  by_contra hx
  refine h (sub_eq_zero.2 (Real.smoothTransition.one_of_one_le ?_).symm)
  rw [one_le_div (by linarith)]; linarith
theorem norm_le_two_of_unitBallBump_ne_zero {w : RealFourSpace} (h : unitBallBump w ≠ 0) : ‖w‖ ≤ 2 := by
  have := lt_of_smoothStepDown_ne_zero (by norm_num) h
  nlinarith [norm_nonneg w]

theorem tsupport_innerCutoff_subset (C : ChartCutoffs 𝒜) (a : Fin 𝒜.numCharts) : tsupport (C.innerCutoff a) ⊆ tsupport (C.outerCutoff a) := fun x hx =>
  subset_tsupport _ (by have := (C.outerCutoff_eventually_eq_one a).self_of_nhdsSet x hx; simp [this])
theorem eventually_norm_le_of_innerCutoff_ne_zero (C : ChartCutoffs 𝒜) : ∀ᶠ R in atTop, 2 ≤ R ∧ ∀ a y, C.innerCutoff a y ≠ 0 → ‖y‖ ≤ R := by
  refine (eventually_ge_atTop _).and (eventually_all.2 fun a => ?_)
  obtain ⟨b, hb⟩ := (C.hasCompactSupport_outerCutoff a).1.isCompact.isBounded.exists_norm_le
  filter_upwards [eventually_ge_atTop b] with R hR y hy
  exact (hb y (tsupport_innerCutoff_subset C a (subset_tsupport _ hy))).trans hR

variable {B : LiftedPrincipalBundle P 𝒜} {N k : ℕ} (T : BubbleTree B N k) (M : ℝ → CompatibleMetric B) (C : ChartCutoffs 𝒜)

open Classical in
theorem factors_ne_zero_of_weightDensity_ne_zero {σ : BubbleTreeShape 𝒜} {as : Fin σ.numNodes → Option (Fin T.numVertices)} {θ : σ.ParameterSpace r s} {ε₀ : ℝ}
    (h : T.weightDensity M C σ as θ ε₀ ≠ 0) :
    (∀ a, (if (∃ x, x ∈ 𝒜.chartTarget a) then C.innerCutoff a (θ.1 a).1 else unitBallBump (θ.1 a).1) ≠ 0) ∧ ∀ i,
      (T.localModel M C (σ.chartIndex i) (as i)).innerCutoff (θ.2 i).1 ≠ 0 ∧
      1 < σ.bound * (T.localModel M C (σ.chartIndex i) (as i)).energySpread (θ.2 i).1 (θ.2 i).2.1 ∧ T.scaleRatio σ as θ i < 1 / 2 := by
  unfold BubbleTree.weightDensity at h
  by_cases hA : T.IsParentCompatible σ as
  · rw [if_pos hA] at h
    simp only [mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.mem_univ, true_imp_iff] at h
    exact ⟨h.1, fun i => ⟨(h.2 i).1.1.1.1.1, lt_of_one_sub_smoothStepDown_ne_zero (by norm_num) (h.2 i).1.1.1.2,
      lt_of_smoothStepDown_ne_zero (by norm_num) (h.2 i).1.1.2⟩⟩
  · rw [if_neg hA] at h; exact absurd rfl h

theorem abs_weightDensity_le (σ : BubbleTreeShape 𝒜) (as : Fin σ.numNodes → Option (Fin T.numVertices)) (θ : σ.ParameterSpace r s) (ε₀ : ℝ) :
    |T.weightDensity M C σ as θ ε₀| ≤ ∏ i, |(T.localModel M C (σ.chartIndex i) (as i)).innerCutoff (θ.2 i).1 *
      ((T.localModel M C (σ.chartIndex i) (as i)).frame.volumeDensity (θ.2 i).1 / (θ.2 i).2.1 ^ 5)| := by
  unfold BubbleTree.weightDensity
  by_cases hA : T.IsParentCompatible σ as
  · rw [if_pos hA, abs_mul, Finset.abs_prod, Finset.abs_prod]
    refine mul_le_of_le_one_left (by positivity) (Finset.prod_le_one (fun _ _ => abs_nonneg _) fun a _ => ?_)
      |>.trans (Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => ?_)
    · split_ifs
      · rw [abs_of_nonneg (C.cutoffs_nonneg_le_one a _).1]; exact (C.cutoffs_nonneg_le_one a _).2.1
      · exact abs_smoothStepDown_le_one _ _ _
    · simp only []
      rw [abs_mul, abs_mul, abs_mul, abs_mul]
      refine (mul_le_of_le_one_right (by positivity) (abs_smoothStepDown_le_one _ _ _)).trans ?_
      refine (mul_le_of_le_one_right (by positivity) (abs_smoothStepDown_le_one _ _ _)).trans ?_
      refine (mul_le_of_le_one_right (by positivity) (abs_smoothStepDown_le_one _ _ _)).trans ?_
      exact mul_le_of_le_one_right (by positivity) (abs_one_sub_smoothStepDown_le_one _ _ _)
  · rw [if_neg hA, abs_zero]; positivity

theorem scale_le_one_of_scaleRatio_lt {σ : BubbleTreeShape 𝒜} (hσ : σ.IsAdmissible) {θ : σ.ParameterSpace r s} (hp : ∀ i, 0 < (θ.2 i).2.1)
    (h : ∀ i, T.scaleRatio σ (fun _ => none) θ i < 1 / 2) (i : Fin σ.numNodes) : (θ.2 i).2.1 ≤ 1 := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have h1 := h i
    have : T.parentVertex σ (fun _ => none) i = none := by unfold BubbleTree.parentVertex; cases σ.parent i <;> rfl
    rw [BubbleTree.scaleRatio, if_pos this.symm, BubbleTree.parentScale] at h1
    cases hj : σ.parent i with
    | none => rw [hj] at h1; simp at h1; linarith
    | some j =>
      rw [hj] at h1
      simp only [Option.map_some, Option.getD_some] at h1
      rw [div_lt_iff₀ (hp j)] at h1
      have := ih j (hσ.2 i j hj).1
      linarith [hp j]

def momentIntegrand (ε₀ : ℝ) (α : MomentFunctionalIndex 𝒜 r s V N) (as : Fin α.shape.numNodes → Option (Fin T.numVertices)) (θ : α.shape.ParameterSpace r s) : MomentSpaceUpToOrder k α.numSampleFunctionals α.momentOrder :=
  T.weight M C ε₀ α as θ • FrameSamples.moments α.momentOrder (T.samples M C α as θ)

theorem continuous_moments (k L J : ℕ) : Continuous (FrameSamples.moments (r := k) (L := L) J) := by
  unfold FrameSamples.moments; fun_prop

variable {ε₀ : ℝ} {α : MomentFunctionalIndex 𝒜 r s V N}
theorem momentIntegrand_eq_zero_of_weightDensity_eq_zero {as : Fin α.shape.numNodes → Option (Fin T.numVertices)} {θ : α.shape.ParameterSpace r s} (h : T.weightDensity M C α.shape as θ ε₀ = 0) :
    momentIntegrand T M C ε₀ α as θ = 0 := by simp [momentIntegrand, BubbleTree.weight, h]

theorem tendsto_smul_momentIntegrand {ι : Type} {l : Filter ι} {T' : ι → BubbleTree B N k} {as' : ∀ n, Fin α.shape.numNodes → Option (Fin (T' n).numVertices)}
    {as : Fin α.shape.numNodes → Option (Fin T.numVertices)} {θ : ι → α.shape.ParameterSpace r s} {θ₀ : α.shape.ParameterSpace r s} {c : ι → ℝ}
    (hw : Tendsto (fun n => c n * (T' n).weightDensity M C α.shape (as' n) (θ n) ε₀) l (𝓝 (T.weightDensity M C α.shape as θ₀ ε₀)))
    (hco : ∀ c : FrameInvariantCoordinate α.shape r s V, c.IsAdmissible → Tendsto (fun n => (T' n).evalCoordinate M C α.shape (as' n) (θ n) c) l
      (𝓝 (T.evalCoordinate M C α.shape as θ₀ c)))
    (hcol : ∀ j (c : LinearCoordinate α.shape V N), c.IsAdmissible → Tendsto (fun n => (T' n).evalSampleFunctional M C α.shape (as' n) (θ n) j c) l
      (𝓝 (T.evalSampleFunctional M C α.shape as θ₀ j c))) :
    Tendsto (fun n => c n • momentIntegrand (T' n) M C ε₀ α (as' n) (θ n)) l (𝓝 (momentIntegrand T M C ε₀ α as θ₀)) := by
  simp only [momentIntegrand, BubbleTree.weight, smul_smul, ← mul_assoc]
  refine (hw.mul ((α.well_formed.2.2.1.1.continuous.tendsto _).comp ?_)).smul
    (((continuous_moments k α.numSampleFunctionals α.momentOrder).tendsto _).comp ?_)
  · exact ((PiLp.continuous_toLp 2 _).tendsto _).comp (tendsto_pi_nhds.2 fun j => hco _ (α.well_formed.2.1 j))
  · exact ((PiLp.continuous_toLp 2 _).tendsto _).comp
      (tendsto_pi_nhds.2 fun q => hcol q.1 _ (α.well_formed.2.2.2.2 q.2))

theorem continuousOn_momentIntegrand {as : Fin α.shape.numNodes → Option (Fin T.numVertices)}
    (h1 : ContinuousOn (fun θ => T.weightDensity M C α.shape as θ ε₀) {θ | ∀ i, 0 < (θ.2 i).2.1})
    (h2 : ∀ θ₀ : α.shape.ParameterSpace r s, (∀ i, 0 < (θ₀.2 i).2.1) →
      θ₀ ∈ closure {θ : α.shape.ParameterSpace r s | (∀ i, 0 < (θ.2 i).2.1) ∧ T.weightDensity M C α.shape as θ ε₀ ≠ 0} →
      (∀ c : FrameInvariantCoordinate α.shape r s V, c.IsAdmissible → ContinuousAt (fun θ => T.evalCoordinate M C α.shape as θ c) θ₀) ∧
      ∀ j (c : LinearCoordinate α.shape V N), c.IsAdmissible → ContinuousAt (fun θ => T.evalSampleFunctional M C α.shape as θ j c) θ₀) :
    ContinuousOn (momentIntegrand T M C ε₀ α as) {θ | ∀ i, 0 < (θ.2 i).2.1} := by
  intro θ₀ h0
  by_cases h : θ₀ ∈ closure {θ : α.shape.ParameterSpace r s | (∀ i, 0 < (θ.2 i).2.1) ∧ T.weightDensity M C α.shape as θ ε₀ ≠ 0}
  · have := tendsto_smul_momentIntegrand T M C (l := 𝓝[{θ | ∀ i, 0 < (θ.2 i).2.1}] θ₀) (T' := fun _ => T) (as' := fun _ => as)
      (θ := id) (c := fun _ => 1) (by simpa using (h1 θ₀ h0).tendsto)
      (fun c hc => ((h2 θ₀ h0 h).1 c hc).continuousWithinAt)
      (fun j c hc => ((h2 θ₀ h0 h).2 j c hc).continuousWithinAt)
    simp only [one_smul] at this
    exact this
  · have hz : ∀ θ, (∀ i, 0 < (θ.2 i).2.1) →
        θ ∉ closure {θ : α.shape.ParameterSpace r s | (∀ i, 0 < (θ.2 i).2.1) ∧ T.weightDensity M C α.shape as θ ε₀ ≠ 0} →
        momentIntegrand T M C ε₀ α as θ = 0 := fun θ hθ hn =>
      momentIntegrand_eq_zero_of_weightDensity_eq_zero T M C (by by_contra h'; exact hn (subset_closure ⟨hθ, h'⟩))
    refine (continuousWithinAt_const (b := 0)).congr_of_eventuallyEq ?_ (hz θ₀ h0 h)
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds h)] with θ a b using hz θ a b

theorem exists_norm_momentIntegrand_le_mul_abs_weightDensity (α : MomentFunctionalIndex 𝒜 r s V N) (k : ℕ) (b : Fin α.numSampleFunctionals → ℝ) : ∃ D, 0 ≤ D ∧ ∀ (T : BubbleTree B N k) as θ,
    (T.weightDensity M C α.shape as θ ε₀ ≠ 0 → ∀ j l, |T.evalSampleFunctional M C α.shape as θ j (α.sampleFunctional l)| ≤ b l) →
    ‖momentIntegrand T M C ε₀ α as θ‖ ≤ D * |T.weightDensity M C α.shape as θ ε₀| := by
  obtain ⟨c1, h1⟩ := α.well_formed.2.2.1.1.continuous.bounded_above_of_compact_support α.well_formed.2.2.1.2
  have hK : IsCompact ((WithLp.toLp 2) '' (univ.pi fun q : Fin k × Fin α.numSampleFunctionals => closedBall (0 : ℝ) (b q.2)) :
      Set (FrameSamples k α.numSampleFunctionals)) :=
    (isCompact_univ_pi fun _ => isCompact_closedBall _ _).image (PiLp.continuous_toLp 2 _)
  obtain ⟨c2, h2⟩ := hK.exists_bound_of_continuousOn (continuous_moments k α.numSampleFunctionals α.momentOrder).continuousOn
  refine ⟨|c1| * |c2|, by positivity, fun T as θ h => ?_⟩
  by_cases h0 : T.weightDensity M C α.shape as θ ε₀ = 0
  · simp [momentIntegrand_eq_zero_of_weightDensity_eq_zero T M C h0, h0]
  have h3 := h2 (T.samples M C α as θ) ⟨_, fun q _ => by simpa using h h0 q.1 q.2, rfl⟩
  rw [momentIntegrand, BubbleTree.weight, norm_smul, norm_mul, Real.norm_eq_abs, mul_assoc, mul_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul ((h1 _).trans (le_abs_self _)) (h3.trans (le_abs_self _))
    (norm_nonneg _) (abs_nonneg _)) (abs_nonneg _)

theorem exists_volume_bound_of_abs_time_le (𝒟 : DeformationPath B) (τ : ℝ) : ∃ D, 0 ≤ D ∧ ∀ a t y, |t| ≤ τ →
    |C.innerCutoff a y * ((𝒟.metric t).frame a).volumeDensity y| ≤ D := by
  have h : ∀ a, ∀ᶠ D in atTop, ∀ t y, |t| ≤ τ → |C.innerCutoff a y * ((𝒟.metric t).frame a).volumeDensity y| ≤ D := fun a => by
    have hK := (isCompact_closedBall (0 : ℝ) τ).prod (C.hasCompactSupport_outerCutoff a).1.isCompact
    have hc : ContinuousOn (fun z : ℝ × RealFourSpace => ((𝒟.metric z.1).frame a).volumeDensity z.2) (univ ×ˢ 𝒜.chartTarget a) := by
      refine ContinuousOn.inv₀ (ContinuousLinearMap.continuous_det.comp_continuousOn
        (𝒟.isSmoothFamily_metric a).continuousOn).abs fun z hz => abs_ne_zero.2 ?_
      obtain ⟨e, he⟩ := ((𝒟.metric z.1).frame_isSmoothOn a).isInvertible z.2 hz.2
      change ((𝒟.metric z.1).frame a z.2).det ≠ 0
      rw [← he]; exact e.toLinearEquiv.isUnit_det'.ne_zero
    obtain ⟨b, hb⟩ := hK.exists_bound_of_continuousOn (hc.mono (prod_mono (subset_univ _) (C.hasCompactSupport_outerCutoff a).2))
    filter_upwards [eventually_ge_atTop b, eventually_ge_atTop 0] with D h1 h2 t y ht
    by_cases hy : C.innerCutoff a y = 0
    · simpa [hy] using h2
    have := hb (t, y) ⟨by simpa using ht, tsupport_innerCutoff_subset C a (subset_tsupport _ hy)⟩
    rw [abs_mul, abs_of_nonneg (C.cutoffs_nonneg_le_one a y).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (C.cutoffs_nonneg_le_one a y).2.1).trans (this.trans h1)
  exact ((eventually_ge_atTop 0).and (eventually_all.2 h)).exists

end MonopoleEquations.MomentIntegralContinuity
