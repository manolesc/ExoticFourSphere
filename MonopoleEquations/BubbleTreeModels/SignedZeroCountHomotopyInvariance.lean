import MonopoleEquations.BubbleTreeModels.InterpolatedSliceHomotopy
open scoped ContDiff Topology
open Metric Filter Set
noncomputable section
namespace MonopoleEquations.SignedZeroCountHomotopy

variable {r : ℕ} {Y : Type} [TopologicalSpace Y]

def zeroMultisection {Z : Type} [TopologicalSpace Z] (K' : FibredBundleSection r Z) : K'.Multisection where
  branchCount := 1
  branchCount_pos := one_pos
  values _ _ := {0}
  values_eq_map_transition i j y hy := by simp
  exists_smooth_branches i x0 hx0 := ⟨(K'.chart i).target, fun _ _ => 0, (K'.chart i).open_target, hx0, subset_rfl,
    fun _ => contDiffOn_const, fun x _ => rfl⟩

variable {K : FibredBundleSection r Y} {a : ℝ} {σ σ' : K.chartIndexType → Y → StandardInnerSpace r} {q0 : TimeSlice K a} {hσ : K.IsCompactSupportSection σ}
  {hσ' : K.IsCompactSupportSection σ'}

theorem mem_sliceHomotopy_sliceZeros_iff (τ : ℝ) (p : TimeSlice K a × ℝ) :
    p ∈ (sliceHomotopy K a σ σ' q0 hσ hσ').sliceZeros τ ↔
      p.2 = τ ∧ p.1.1 ∈ (K.perturb (interpolatedSection σ σ' τ) (isCompactSupportSection_interpolatedSection σ σ' hσ hσ' τ)).sliceZeros a := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, time_val_timeSlice K a p.1, ?_⟩
    subst h1
    exact h2
  · rintro ⟨h1, -, h2⟩
    subst h1
    exact ⟨rfl, h2⟩

theorem sliceHomotopy_sliceDetFDeriv (i : K.chartIndexType) (p : TimeSlice K a × ℝ) (hp : p.1.1 ∈ (K.chart i).source) :
    (sliceHomotopy K a σ σ' q0 hσ hσ').sliceDetFDeriv i p =
      (K.perturb (interpolatedSection σ σ' p.2) (isCompactSupportSection_interpolatedSection σ σ' hσ hσ' p.2)).sliceDetFDeriv i p.1.1 := by
  have hu : (a, (K.chart i p.1.1).2) ∈ (K.chart i).target := mem_sliceChartTarget K a i hp (time_val_timeSlice K a p.1) 0
  have e : (K.perturb (interpolatedSection σ σ' p.2) (isCompactSupportSection_interpolatedSection σ σ' hσ hσ' p.2)).time p.1.1 = a := time_val_timeSlice K a p.1
  unfold FibredBundleSection.sliceDetFDeriv
  rw [e]
  congr 1
  apply Filter.EventuallyEq.fderiv_eq
  have ho : IsOpen {u : StandardInnerSpace r | (a, u) ∈ (K.chart i).target} :=
    (K.chart i).open_target.preimage (continuous_const.prodMk continuous_id)
  filter_upwards [ho.mem_nhds hu] with u hu'
  show K.localSection i (sliceChartInv K a q0 i (p.2, u)).1 + interpolatedSection σ σ' p.2 i (sliceChartInv K a q0 i (p.2, u)).1 =
    K.localSection i ((K.chart i).symm (a, u)) + interpolatedSection σ σ' p.2 i ((K.chart i).symm (a, u))
  rw [sliceChartInv_coe_of_mem_target K a q0 i (x := (p.2, u)) hu']

theorem bijOn_fst_sliceHomotopy_sliceZeros (τ : ℝ) : BijOn (fun p : TimeSlice K a × ℝ => p.1.1) ((sliceHomotopy K a σ σ' q0 hσ hσ').sliceZeros τ)
    ((K.perturb (interpolatedSection σ σ' τ) (isCompactSupportSection_interpolatedSection σ σ' hσ hσ' τ)).sliceZeros a) := by
  refine ⟨fun p hp => ((mem_sliceHomotopy_sliceZeros_iff τ p).1 hp).2, fun p hp q hq h => ?_, fun y hy => ?_⟩
  · have h1 := ((mem_sliceHomotopy_sliceZeros_iff τ p).1 hp).1
    have h2 := ((mem_sliceHomotopy_sliceZeros_iff τ q).1 hq).1
    exact Prod.ext (Subtype.ext h) (h1.trans h2.symm)
  · exact ⟨(⟨y, hy.1⟩, τ), (mem_sliceHomotopy_sliceZeros_iff τ _).2 ⟨rfl, hy⟩, rfl⟩

theorem sliceHomotopy_signedZeroCount (τ : ℝ) : (sliceHomotopy K a σ σ' q0 hσ hσ').signedZeroCount τ =
    (K.perturb (interpolatedSection σ σ' τ) (isCompactSupportSection_interpolatedSection σ σ' hσ hσ' τ)).signedZeroCount a := by
  unfold FibredBundleSection.signedZeroCount
  refine finsum_mem_eq_of_bijOn _ (bijOn_fst_sliceHomotopy_sliceZeros τ) fun p hp => ?_
  obtain ⟨h1, -⟩ := (mem_sliceHomotopy_sliceZeros_iff τ p).1 hp
  subst h1
  have hj := sliceHomotopy_sliceDetFDeriv (K := K) (a := a) (σ := σ) (σ' := σ') (q0 := q0) (hσ := hσ) (hσ' := hσ')
    (K.chartIndexAt p.1.1) p (K.exists_mem_chart_source p.1.1).choose_spec
  show (SignType.sign ((sliceHomotopy K a σ σ' q0 hσ hσ').sliceDetFDeriv (K.chartIndexAt p.1.1) p) : ℤ) = _
  rw [hj]; rfl

theorem sliceHomotopy_isRegularSlice_of_perturb (τ : ℝ) (h : (K.perturb (interpolatedSection σ σ' τ) (isCompactSupportSection_interpolatedSection σ σ' hσ hσ' τ)).IsRegularSlice a) :
    (sliceHomotopy K a σ σ' q0 hσ hσ').IsRegularSlice τ := by
  refine ⟨Set.Finite.of_finite_image (by rw [(bijOn_fst_sliceHomotopy_sliceZeros τ).image_eq]; exact h.1) (bijOn_fst_sliceHomotopy_sliceZeros τ).injOn,
    fun p hp => ?_⟩
  obtain ⟨h1, h2⟩ := (mem_sliceHomotopy_sliceZeros_iff τ p).1 hp
  subst h1
  have hj := sliceHomotopy_sliceDetFDeriv (K := K) (a := a) (σ := σ) (σ' := σ') (q0 := q0) (hσ := hσ) (hσ' := hσ')
    (K.chartIndexAt p.1.1) p (K.exists_mem_chart_source p.1.1).choose_spec
  show (sliceHomotopy K a σ σ' q0 hσ hσ').sliceDetFDeriv (K.chartIndexAt p.1.1) p ≠ 0
  rw [hj]; exact h.2 _ h2

theorem hasDegree_unique (hB : ChartIndependentSignAndContinuity) (hD : BranchedDegreeInvariance) [T2Space Y] (K : FibredBundleSection r Y) (a : ℝ) (m n : ℤ)
    (hm : K.HasDegree a m) (hn : K.HasDegree a n) : m = n := by
  obtain ⟨hZ, σ, hσ, hR, rfl⟩ := hm
  obtain ⟨-, σ', hσ', hR', rfl⟩ := hn
  by_cases hne : ∃ y, K.time y = a
  swap
  · push Not at hne
    have e : ∀ (σ₁ : K.chartIndexType → Y → StandardInnerSpace r) (h₁ : K.IsCompactSupportSection σ₁), (K.perturb σ₁ h₁).signedZeroCount a = 0 := by
      intro σ₁ h₁
      have : (K.perturb σ₁ h₁).sliceZeros a = ∅ := Set.eq_empty_of_forall_notMem fun y hy => hne y hy.1
      simp [FibredBundleSection.signedZeroCount, this]
    rw [e, e]
  obtain ⟨y0, hy0⟩ := hne
  let q0 : TimeSlice K a := ⟨y0, hy0⟩
  have e0 : interpolatedSection σ σ' 0 = σ := by funext i y; simp [interpolatedSection]
  have e1 : interpolatedSection σ σ' 1 = σ' := by funext i y; simp [interpolatedSection]
  have p0 := perturb_congr (isCompactSupportSection_interpolatedSection σ σ' hσ hσ' 0) hσ e0
  have p1 := perturb_congr (isCompactSupportSection_interpolatedSection σ σ' hσ hσ' 1) hσ' e1
  have hcpt : IsCompact (zeroMultisection (sliceHomotopy K a σ σ' q0 hσ hσ')).perturbedZeros := by
    obtain ⟨C, hC, hCz⟩ := hσ.exists_isCompact_forall_eq_zero
    obtain ⟨C', hC', hCz'⟩ := hσ'.exists_isCompact_forall_eq_zero
    have hcl : IsClosed (timeLevelSet K a) := isClosed_eq (hB r Y K).1 continuous_const
    have hc1 : IsCompact (Subtype.val ⁻¹' (C ∪ C' ∪ K.sliceZeros a) : Set (TimeSlice K a)) :=
      hcl.isClosedEmbedding_subtypeVal.isCompact_preimage ((hC.union hC').union hZ)
    refine (hc1.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).of_isClosed_subset ((hB r _ _).2.2.2.2 _) ?_
    rintro p ⟨ht, v, hv, hs⟩
    refine ⟨?_, ht⟩
    have hv' : v = 0 := Multiset.mem_singleton.1 hv
    subst hv'
    have hs' : K.localSection (K.chartIndexAt p.1.1) p.1.1 + interpolatedSection σ σ' p.2 (K.chartIndexAt p.1.1) p.1.1 = 0 := by
      rw [add_zero] at hs; exact hs
    show p.1.1 ∈ C ∪ C' ∪ K.sliceZeros a
    by_contra hn
    simp only [mem_union, not_or] at hn
    have hy : p.1.1 ∈ (K.chart (K.chartIndexAt p.1.1)).source := (K.exists_mem_chart_source p.1.1).choose_spec
    have a1 : σ (K.chartIndexAt p.1.1) p.1.1 = 0 := hCz _ _ hy hn.1.1
    have a2 : σ' (K.chartIndexAt p.1.1) p.1.1 = 0 := hCz' _ _ hy hn.1.2
    apply hn.2
    refine ⟨time_val_timeSlice K a p.1, ?_⟩
    simpa [interpolatedSection, a1, a2] using hs'
  have := hD r _ (sliceHomotopy K a σ σ' q0 hσ hσ') (zeroMultisection _) hcpt (fun _ _ _ v hv => by simpa [zeroMultisection] using hv)
    (sliceHomotopy_isRegularSlice_of_perturb 0 (by rw [p0]; exact hR)) (sliceHomotopy_isRegularSlice_of_perturb 1 (by rw [p1]; exact hR'))
  rw [sliceHomotopy_signedZeroCount, sliceHomotopy_signedZeroCount, p0, p1] at this
  exact this

end MonopoleEquations.SignedZeroCountHomotopy
