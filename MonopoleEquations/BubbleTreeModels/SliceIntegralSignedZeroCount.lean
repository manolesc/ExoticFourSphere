import MonopoleEquations.BubbleTreeModels.DeterminantWithFirstRow
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.SignedCountIntegralFormula

theorem eventually_forall_le_norm_of_isCompact {X F : Type} [TopologicalSpace X] [NormedAddCommGroup F] {C : Set X}
    (hC : IsCompact C) {g : X → F} (hg : ContinuousOn g C) (h : ∀ x ∈ C, g x ≠ 0) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ x ∈ C, c ≤ ‖g x‖ := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨x₀, hx₀, hm⟩ := hC.exists_isMinOn hne hg.norm
  filter_upwards [Ioc_mem_nhdsGT (norm_pos_iff.2 (h x₀ hx₀))] with c hc x hx
  exact hc.2.trans (hm hx)

variable {r : ℕ} {Y : Type} [TopologicalSpace Y] (K : FibredBundleSection r Y)

def chartSlice (e : ℝ) (i : K.chartIndexType) : Set (StandardInnerSpace r) := {u | (e, u) ∈ (K.chart i).target}
def sliceSection (e : ℝ) (i : K.chartIndexType) (u : StandardInnerSpace r) : StandardInnerSpace r := K.localSection i ((K.chart i).symm (e, u))
def slicePullbackDensity (e : ℝ) (τ : StandardInnerSpace r → ℝ) (i : K.chartIndexType) (χ : Y → ℝ) : StandardInnerSpace r → ℝ :=
  (chartSlice K e i).indicator fun u =>
    χ ((K.chart i).symm (e, u)) * (τ (sliceSection K e i u) * (fderiv ℝ (sliceSection K e i) u).det)

theorem isOpen_chartSlice (e : ℝ) (i : K.chartIndexType) : IsOpen (chartSlice K e i) :=
  (K.chart i).open_target.preimage (f := fun u => (e, u)) (by fun_prop)

theorem contDiffOn_sliceSection (e : ℝ) (i : K.chartIndexType) : ContDiffOn ℝ ∞ (sliceSection K e i) (chartSlice K e i) :=
  (K.contDiffOn_localSection i).comp (f := fun u => (e, u)) (by fun_prop) fun _ h => h

theorem time_chart_symm_eq_fst {i : K.chartIndexType} {x : ChartModelSpace r} (hx : x ∈ (K.chart i).target) : K.time ((K.chart i).symm x) = x.1 := by
  rw [← K.chart_fst_eq_time i _ ((K.chart i).map_target hx), (K.chart i).right_inv hx]

theorem mem_chart_source_chartIndex (y : Y) : y ∈ (K.chart (K.chartIndexAt y)).source := (K.exists_mem_chart_source y).choose_spec

theorem localSection_chartIndex_eq_zero_of_eq_zero {i : K.chartIndexType} {y : Y} (hy : y ∈ (K.chart i).source) (h : K.localSection i y = 0) :
    K.localSection (K.chartIndexAt y) y = 0 := by
  rw [K.localSection_eq_transition_apply (K.chartIndexAt y) i y ⟨mem_chart_source_chartIndex K y, hy⟩, h, map_zero]

theorem eventually_slicePullbackDensity_eq_zero_of_not_mem (e : ℝ) (i : K.chartIndexType) {χ : Y → ℝ} (hc : IsCompact (tsupport χ))
    (hs : tsupport χ ⊆ (K.chart i).source) {N : Set (StandardInnerSpace r)} (hN : IsOpen N)
    (h : ∀ y ∈ K.sliceZeros e, y ∈ tsupport χ → (K.chart i y).2 ∈ N) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ τ : StandardInnerSpace r → ℝ, Function.support τ ⊆ ball 0 c →
      ∀ u ∉ N, slicePullbackDensity K e τ i χ u = 0 := by
  have hK : IsCompact (K.chart i '' tsupport χ) :=
    hc.image_of_continuousOn ((K.chart i).continuousOn.mono hs)
  have hKs : K.chart i '' tsupport χ ⊆ (K.chart i).target := by
    rintro _ ⟨y, hy, rfl⟩; exact (K.chart i).map_source (hs hy)
  have hC : IsCompact (K.chart i '' tsupport χ ∩ (Prod.fst ⁻¹' {e} ∩ Prod.snd ⁻¹' Nᶜ)) :=
    hK.inter_right ((isClosed_singleton.preimage continuous_fst).inter
      (hN.isClosed_compl.preimage continuous_snd))
  have := eventually_forall_le_norm_of_isCompact hC ((K.contDiffOn_localSection i).continuousOn.mono (inter_subset_left.trans hKs)) (by
    rintro _ ⟨⟨y, hy, rfl⟩, h1, h2⟩ h3
    rw [Function.comp_apply, (K.chart i).left_inv (hs hy)] at h3
    exact h2 (h y ⟨(K.chart_fst_eq_time i y (hs hy)).symm.trans h1, localSection_chartIndex_eq_zero_of_eq_zero K (hs hy) h3⟩ hy))
  filter_upwards [this] with c hc' τ hτ u hu
  by_cases h1 : u ∈ chartSlice K e i
  · rw [slicePullbackDensity, indicator_of_mem h1]
    by_cases h2 : (K.chart i).symm (e, u) ∈ tsupport χ
    · have h3 := hc' (e, u) ⟨⟨_, h2, (K.chart i).right_inv h1⟩, rfl, hu⟩
      have : τ (sliceSection K e i u) = 0 := by
        by_contra h4
        exact absurd (mem_ball_zero_iff.1 (hτ h4)) (not_lt.2 h3)
      rw [this, zero_mul, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport h2, zero_mul]
  · rw [slicePullbackDensity, indicator_of_notMem h1]

theorem eventually_sum_integral_slicePullbackDensity_eq_sign_mul [Fact LocalDegreeIntegralFormula] {e : ℝ} {y₀ : Y} (hy : y₀ ∈ K.sliceZeros e)
    (hj : K.sliceDetFDeriv (K.chartIndexAt y₀) y₀ ≠ 0) {n : ℕ} (A : Finset (Fin n)) (χ : Fin n → Y → ℝ)
    (hc : ∀ a ∈ A, IsCompact (tsupport (χ a)))
    (hs : ∀ a ∈ A, tsupport (χ a) ⊆ (K.chart (K.chartIndexAt y₀)).source)
    (hsm : ∀ a, K.IsSmoothFamily fun _ => χ a)
    (hz : ∀ a ∈ A, ∀ y ∈ K.sliceZeros e, y ∈ tsupport (χ a) → y = y₀)
    (h1 : ∀ᶠ y in 𝓝 y₀, ∑ a ∈ A, χ a y = 1) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ τ : StandardInnerSpace r → ℝ, Continuous τ → Function.support τ ⊆ ball 0 c →
      ∑ a ∈ A, ∫ u, slicePullbackDensity K e τ (K.chartIndexAt y₀) (χ a) u =
        (SignType.sign (K.sliceDetFDeriv (K.chartIndexAt y₀) y₀) : ℝ) * ∫ v, τ v := by
  set i := K.chartIndexAt y₀ with hi
  have hsrc : y₀ ∈ (K.chart i).source := mem_chart_source_chartIndex K y₀
  set x₀ := (K.chart i y₀).2 with hx₀
  have hex : (e, x₀) = K.chart i y₀ := Prod.ext (by rw [K.chart_fst_eq_time i _ hsrc, hy.1]) rfl
  have hsy : (K.chart i).symm (e, x₀) = y₀ := by rw [hex, (K.chart i).left_inv hsrc]
  have hx₀m : x₀ ∈ chartSlice K e i := by
    change (e, x₀) ∈ (K.chart i).target
    rw [hex]; exact (K.chart i).map_source hsrc
  have hjac : K.sliceDetFDeriv i y₀ = (fderiv ℝ (sliceSection K e i) x₀).det := by
    rw [FibredBundleSection.sliceDetFDeriv, hy.1]; rfl
  obtain ⟨ρ₀, hρ₀, H⟩ := (Fact.out : LocalDegreeIntegralFormula) r (chartSlice K e i) (sliceSection K e i) x₀ (isOpen_chartSlice K e i) hx₀m
    (contDiffOn_sliceSection K e i) (by rw [sliceSection, hsy]; exact hy.2) (hjac ▸ hj)
  have h2 : ∀ᶠ u in 𝓝 x₀, ∑ a ∈ A, χ a ((K.chart i).symm (e, u)) = 1 := by
    have : ContinuousAt (fun u => (K.chart i).symm (e, u)) x₀ :=
      ContinuousAt.comp (f := fun u => (e, u)) ((K.chart i).continuousAt_symm hx₀m) (by fun_prop)
    exact this.tendsto.eventually (by simpa only [hsy] using h1)
  obtain ⟨ρ₁, hρ₁, h3⟩ := Metric.eventually_nhds_iff_ball.1 h2
  set ρ := min ρ₀ ρ₁ with hρ
  have hρp : 0 < ρ := lt_min hρ₀ hρ₁
  obtain ⟨hcb, c₀, hc₀, -, H⟩ := H ρ ⟨hρp, min_le_left _ _⟩
  have h4 := (eventually_all_finset A).2 fun a ha => eventually_slicePullbackDensity_eq_zero_of_not_mem K e i (hc a ha) (hs a ha)
    (N := ball x₀ ρ) isOpen_ball fun y hy' hy'' => by
      rw [hz a ha y hy' hy'']; exact mem_ball_self hρp
  filter_upwards [h4, Ioc_mem_nhdsGT hc₀] with c h4 hcc τ hτ hτs
  rw [hjac, ← H τ hτ (hτs.trans (ball_subset_ball hcc.2))]
  have h5 : ∀ a ∈ A, ∫ u, slicePullbackDensity K e τ i (χ a) u = ∫ u in ball x₀ ρ,
      χ a ((K.chart i).symm (e, u)) * (τ (sliceSection K e i u) * (fderiv ℝ (sliceSection K e i) u).det) := by
    intro a ha
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (h4 a ha τ hτs)]
    refine setIntegral_congr_fun measurableSet_ball fun u hu => ?_
    rw [slicePullbackDensity, indicator_of_mem (hcb (ball_subset_closedBall hu))]
  rw [Finset.sum_congr rfl h5, ← integral_finsetSum]
  · refine setIntegral_congr_fun measurableSet_ball fun u hu => ?_
    simp only [← Finset.sum_mul]
    rw [h3 u (ball_subset_ball (min_le_right _ _) hu), one_mul]
  · intro a ha
    refine IntegrableOn.mono_set (ContinuousOn.integrableOn_compact (isCompact_closedBall x₀ ρ)
      (ContinuousOn.mono ?_ hcb)) ball_subset_closedBall
    refine ContinuousOn.mul ?_ ((hτ.comp_continuousOn (contDiffOn_sliceSection K e i).continuousOn).mul
      (ContinuousLinearMap.continuous_det.comp_continuousOn
        ((contDiffOn_sliceSection K e i).continuousOn_fderiv_of_isOpen (isOpen_chartSlice K e i) (by simp))))
    exact (hsm a i).continuousOn.comp (f := fun u => (e, u)) (by fun_prop) fun _ h => h

theorem eventually_sum_integral_slicePullbackDensity_eq_signedZeroCount [Fact LocalDegreeIntegralFormula] {e : ℝ} (hR : K.IsRegularSlice e) {n : ℕ} (p : Fin n → Y)
    (χ : Fin n → Y → ℝ) (hc : ∀ a, IsCompact (tsupport (χ a)))
    (hs : ∀ a, tsupport (χ a) ⊆ (K.chart (K.chartIndexAt (p a))).source)
    (hsm : ∀ a, K.IsSmoothFamily fun _ => χ a)
    (hz : ∀ a, ∀ y ∈ K.sliceZeros e, y ∈ tsupport (χ a) → y = p a)
    (h1 : ∀ y₀ ∈ K.sliceZeros e, ∀ᶠ y in 𝓝 y₀, ∑ a, χ a y = 1) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ τ : StandardInnerSpace r → ℝ, Continuous τ → Function.support τ ⊆ ball 0 c →
      ∫ v, τ v = 1 → ∑ a, ∫ u, slicePullbackDensity K e τ (K.chartIndexAt (p a)) (χ a) u = K.signedZeroCount e := by
  classical
  have hA : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ a, p a ∉ K.sliceZeros e → ∀ τ : StandardInnerSpace r → ℝ,
      Function.support τ ⊆ ball 0 c → ∀ u ∉ (∅ : Set (StandardInnerSpace r)),
        slicePullbackDensity K e τ (K.chartIndexAt (p a)) (χ a) u = 0 := by
    refine eventually_all.2 fun a => ?_
    by_cases h : p a ∈ K.sliceZeros e
    · simp [h]
    · filter_upwards [eventually_slicePullbackDensity_eq_zero_of_not_mem K e _ (hc a) (hs a) isOpen_empty
        fun y hy hy' => (h (hz a y hy hy' ▸ hy)).elim] with c hc' _ using hc'
  have hB := (eventually_all_finite hR.1).2 fun y₀ hy => eventually_sum_integral_slicePullbackDensity_eq_sign_mul K hy (hR.2 y₀ hy)
    (Finset.univ.filter fun a => p a = y₀) χ (fun a _ => hc a)
    (fun a ha => (Finset.mem_filter.1 ha).2 ▸ hs a) hsm
    (fun a ha y hy hy' => (hz a y hy hy').trans (Finset.mem_filter.1 ha).2) (by
      have : ∀ᶠ y in 𝓝 y₀, ∀ a, p a ≠ y₀ → χ a y = 0 := by
        refine eventually_all.2 fun a => ?_
        by_cases h : p a = y₀
        · simp [h]
        · have : y₀ ∉ tsupport (χ a) := fun h' => h (hz a y₀ hy h').symm
          filter_upwards [notMem_tsupport_iff_eventuallyEq.1 this] with y hy _ using hy
      filter_upwards [this, h1 y₀ hy] with y h2 h3
      rw [← h3]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun a _ ha => h2 a ?_
      simpa using ha)
  filter_upwards [hA, hB] with c hA hB τ hτ hτs hτ1
  rw [FibredBundleSection.signedZeroCount, finsum_mem_eq_finite_toFinset_sum _ hR.1]
  push_cast
  rw [← Finset.sum_subset (Finset.filter_subset (fun a => p a ∈ hR.1.toFinset) Finset.univ),
    ← Finset.sum_fiberwise_eq_sum_filter]
  · refine Finset.sum_congr rfl fun y₀ hy => ?_
    have := hB y₀ (hR.1.mem_toFinset.1 hy) τ hτ hτs
    rw [hτ1, mul_one] at this
    rw [Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.1 ha).2], this]
  · intro a _ ha
    have : p a ∉ K.sliceZeros e := by simpa using ha
    simp [fun u => hA a this τ hτs u (notMem_empty u)]

end MonopoleEquations.SignedCountIntegralFormula
