import MonopoleEquations.WeightedAnalysis.WeightedFundamentalSequences
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace WeightedScaleCompleteness
open WeightedPuncturedPlane

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {σ : W →L[ℝ] W}

theorem exists_weighted_scaledJetNormSq_sub_limit_le [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] [Fact ScaledJetPointwiseBound] {s : InnerProductScale (rapidEquivariantSubmodule σ)} (hs : IsStandardScale s)
    {u : ℕ → rapidEquivariantSubmodule σ} (hu : ∀ k, s.IsFundamentalSeq k u) {g : ℂ → W} (hg : ContDiffOn ℝ ∞ g originComplement)
    (hlim : ∀ (k : ℕ), ∀ z ∈ originComplement, Tendsto (fun n => scaledJetNormSq k ((u n).1 - g) z) atTop (𝓝 0))
    (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M, ∀ n ≥ M, ∀ z ∈ originComplement, slowWeight z ^ (2 * ((N : ℝ) + 4)) * scaledJetNormSq N ((u n).1 - g) z ≤ ε := by
  obtain ⟨M, hM⟩ := exists_weighted_scaledJetNormSq_sub_lt hs hu N (ε := ε / 2) (by positivity)
  refine ⟨M, fun n hn z hz => ?_⟩
  have ha : 0 ≤ slowWeight z ^ (2 * ((N : ℝ) + 4)) := (Real.rpow_pos_of_pos (slowWeight_pos z) _).le
  have hb : ∀ m ≥ M, slowWeight z ^ (2 * ((N : ℝ) + 4)) * scaledJetNormSq N ((u n).1 - g) z ≤
      ε + 2 * slowWeight z ^ (2 * ((N : ℝ) + 4)) * scaledJetNormSq N ((u m).1 - g) z := by
    intro m hm
    have h1 := scaledJetNormSq_sub_le_two_mul_add (contDiffOn_val (u n)) hg (contDiffOn_val (u m)) N hz
    have h2 := hM n hn m hm z hz
    have h3 := mul_le_mul_of_nonneg_left h1 ha
    nlinarith
  have ht : Tendsto (fun m => ε + 2 * slowWeight z ^ (2 * ((N : ℝ) + 4)) * scaledJetNormSq N ((u m).1 - g) z) atTop
      (𝓝 (ε + 2 * slowWeight z ^ (2 * ((N : ℝ) + 4)) * 0)) :=
    tendsto_const_nhds.add ((hlim N z hz).const_mul _)
  rw [mul_zero, add_zero] at ht
  exact ge_of_tendsto ht (eventually_atTop.2 ⟨M, hb⟩)

theorem isRapidlyDecaying_of_tendsto_scaledJetNormSq [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] [Fact ScaledJetPointwiseBound] {s : InnerProductScale (rapidEquivariantSubmodule σ)} (hs : IsStandardScale s)
    {u : ℕ → rapidEquivariantSubmodule σ} (hu : ∀ k, s.IsFundamentalSeq k u) {g : ℂ → W} (hg : ContDiffOn ℝ ∞ g originComplement)
    (hlim : ∀ (k : ℕ), ∀ z ∈ originComplement, Tendsto (fun n => scaledJetNormSq k ((u n).1 - g) z) atTop (𝓝 0)) :
    IsRapidlyDecaying g := fun p => ⟨hg, fun k => by
  set N := k + ⌈-p⌉₊ with hN
  have hkN : k ≤ N := by omega
  have hq : -p ≤ (N : ℝ) + 4 := by
    have := Nat.le_ceil (-p)
    have : (N : ℝ) = k + ⌈-p⌉₊ := by rw [hN]; push_cast; ring
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  obtain ⟨M, hM⟩ := exists_weighted_scaledJetNormSq_sub_limit_le hs hu hg hlim N one_pos
  obtain ⟨C, hC⟩ := (isRapidlyDecaying_val (u M) p).scaledJetNormSq_le k
  refine ⟨2 * C + 2, fun z hz => ?_⟩
  have hr : 0 < slowWeight z ^ (2 * p) := Real.rpow_pos_of_pos (slowWeight_pos z) _
  have h1 := weighted_scaledJetNormSq_le_of_le (q := -p) hkN hq ((u M).1 - g) z
  have h2 := hM M le_rfl z hz
  have e : slowWeight z ^ (2 * -p) = (slowWeight z ^ (2 * p))⁻¹ := by
    rw [show 2 * -p = -(2 * p) by ring, Real.rpow_neg (slowWeight_pos z).le]
  rw [e] at h1
  have h3 : scaledJetNormSq k ((u M).1 - g) z ≤ slowWeight z ^ (2 * p) * 1 := (inv_mul_le_iff₀ hr).1 (h1.trans h2)
  have h0 : ContDiffOn ℝ ∞ (0 : ℂ → W) originComplement := contDiffOn_const
  have h4 := scaledJetNormSq_sub_le_two_mul_add hg h0 (contDiffOn_val (u M)) k hz
  rw [sub_zero, sub_zero, scaledJetNormSq_sub_comm hg (contDiffOn_val (u M)) k hz] at h4
  have h5 := hC z hz
  nlinarith⟩

theorem tendsto_apply_of_tendsto_scaledJetNormSq [Fact ScaleFunctionsProperties] {u : ℕ → rapidEquivariantSubmodule σ} {g : ℂ → W}
    (hlim : ∀ (k : ℕ), ∀ z ∈ originComplement, Tendsto (fun n => scaledJetNormSq k ((u n).1 - g) z) atTop (𝓝 0))
    {z : ℂ} (hz : z ∈ originComplement) : Tendsto (fun n => (u n).1 z) atTop (𝓝 (g z)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h := (Real.continuous_sqrt.tendsto 0).comp (hlim 0 z hz)
  rw [Real.sqrt_zero] at h
  refine h.congr fun n => ?_
  simp only [Function.comp_apply, scaledJetNormSq_zero_eq_norm_sq, Pi.sub_apply]
  exact Real.sqrt_sq (norm_nonneg _)

theorem indicator_mem_of_tendsto_scaledJetNormSq [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] [Fact ScaledJetPointwiseBound] {s : InnerProductScale (rapidEquivariantSubmodule σ)} (hs : IsStandardScale s)
    {u : ℕ → rapidEquivariantSubmodule σ} (hu : ∀ k, s.IsFundamentalSeq k u) {g : ℂ → W} (hg : ContDiffOn ℝ ∞ g originComplement)
    (hlim : ∀ (k : ℕ), ∀ z ∈ originComplement, Tendsto (fun n => scaledJetNormSq k ((u n).1 - g) z) atTop (𝓝 0)) :
    originComplement.indicator g ∈ rapidEquivariantSubmodule σ := by
  have hr := isRapidlyDecaying_of_tendsto_scaledJetNormSq hs hu hg hlim
  have heq : Set.EqOn g (originComplement.indicator g) originComplement := fun z hz => (Set.indicator_of_mem hz _).symm
  refine ⟨fun p => ((Fact.out : ScaledDerivBoundedCalculus) W W W).2.2.1 p g _ (hr p) heq, ?_, fun z => ?_⟩
  · exact Set.indicator_of_notMem (by simp [originComplement]) _
  · by_cases hz : z = 0
    · subst hz
      simp [Set.indicator_of_notMem (show (0 : ℂ) ∉ originComplement by simp [originComplement])]
    · have hz' : z ∈ originComplement := hz
      have hz'' : -z ∈ originComplement := neg_ne_zero.2 hz
      rw [Set.indicator_of_mem hz', Set.indicator_of_mem hz'']
      have h1 := tendsto_apply_of_tendsto_scaledJetNormSq hlim hz'
      have h2 : Tendsto (fun n => (u n).1 z) atTop (𝓝 (σ (g (-z)))) := by
        refine ((σ.continuous.tendsto _).comp (tendsto_apply_of_tendsto_scaledJetNormSq hlim hz'')).congr fun n => ?_
        exact ((u n).2.2.2 z).symm
      exact tendsto_nhds_unique h1 h2

end WeightedScaleCompleteness
end MonopoleEquations
