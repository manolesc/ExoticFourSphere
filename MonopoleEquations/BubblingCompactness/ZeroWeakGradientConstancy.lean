import MonopoleEquations.BubblingCompactness.TopologicalChargeIntegrality
open scoped ContDiff Topology Convolution
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ZeroWeakGradientConstancy

theorem setIntegral_eq_of_eq_zero_off_compact (Ω K : Set RealFourSpace) (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω) (h : RealFourSpace → ℝ)
    (hz : ∀ x ∈ Ω \ K, h x = 0) : ∫ x in Ω, h x = ∫ x in K, h x := by
  have h1 : ∫ x in Ω, h x = ∫ x in Ω, K.indicator h x := by
    apply setIntegral_congr_fun hΩ.measurableSet
    intro x hx
    by_cases hxK : x ∈ K
    · simp [hxK]
    · simp [hxK, hz x ⟨hx, hxK⟩]
  rw [h1, setIntegral_indicator hK.isClosed.measurableSet, inter_eq_right.mpr hKΩ]

theorem hasCompactSupport_of_tsupport_subset_ball (ψ : RealFourSpace → ℝ) (hs : tsupport ψ ⊆ ball 0 1) : HasCompactSupport ψ :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport ψ) (isBounded_ball.subset hs)

theorem integral_fderiv_apply_mul_eq_zero (hP : IntegralFDerivCompMulDetEqZero) (Ω K : Set RealFourSpace) (G : RealFourSpace → RealFourSpace) (hΩ : IsOpen Ω) (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) (hG : ContDiffOn ℝ ∞ G Ω) (hout : ∀ x ∈ Ω \ K, 1 ≤ ‖G x‖) (N : RealFourSpace → ℝ)
    (hN : ∀ φ : RealFourSpace → ℝ, Continuous φ → (∃ C, ∀ y, |φ y| ≤ C) →
      ∫ x in K, φ (G x) * (fderiv ℝ G x).det = ∫ y, φ y * N y)
    (ψ : RealFourSpace → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hs : tsupport ψ ⊆ ball 0 1) (v : RealFourSpace) :
    ∫ y, fderiv ℝ ψ y v * N y = 0 := by
  have hvan : ∀ x ∈ Ω \ K, G x ∉ tsupport ψ := fun x hx hm => by
    have := hs hm
    rw [mem_ball_zero_iff] at this
    linarith [hout x hx]
  have hcpt := hasCompactSupport_of_tsupport_subset_ball ψ hs
  have hcf : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv (by simp)
  obtain ⟨C, hC⟩ := hcf.bounded_above_of_compact_support (hcpt.fderiv (𝕜 := ℝ))
  have hb : ∃ C, ∀ y, |fderiv ℝ ψ y v| ≤ C := ⟨C * ‖v‖, fun y => by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ ψ y).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hC y) (norm_nonneg v))⟩
  rw [← hN (fun y => fderiv ℝ ψ y v) (hcf.clm_apply continuous_const) hb]
  rw [← setIntegral_eq_of_eq_zero_off_compact Ω K hΩ hK hKΩ]
  · exact hP Ω K G ψ v hΩ hK hKΩ hG hψ hvan
  · intro x hx
    have : fderiv ℝ ψ (G x) = 0 := by
      by_contra hne
      exact hvan x hx (support_fderiv_subset ℝ (Function.mem_support.mpr hne))
    simp [this]

theorem contDiff_tsupport_fderiv_normed_bump_sub (φ : ContDiffBump (0 : RealFourSpace)) (y : RealFourSpace) (hy : ‖y‖ < 1 - φ.rOut) :
    ContDiff ℝ ∞ (fun z => φ.normed volume (y - z)) ∧
    tsupport (fun z => φ.normed volume (y - z)) ⊆ ball 0 1 ∧
    ∀ z v, fderiv ℝ (fun z => φ.normed volume (y - z)) z v =
      -(fderiv ℝ (φ.normed volume) (y - z) v) := by
  refine ⟨(φ.contDiff_normed (n := ⊤)).comp (contDiff_const.sub contDiff_id), ?_, ?_⟩
  · intro z hz
    have h1 := tsupport_comp_subset_preimage (φ.normed volume) (continuous_const.sub continuous_id) hz
    simp only [mem_preimage, φ.tsupport_normed_eq, mem_closedBall, dist_zero_right] at h1
    change ‖y - z‖ ≤ φ.rOut at h1
    rw [mem_ball_zero_iff]
    have : ‖z‖ ≤ ‖y‖ + ‖y - z‖ := by
      calc ‖z‖ = ‖y - (y - z)‖ := by simp
        _ ≤ ‖y‖ + ‖y - z‖ := norm_sub_le _ _
    linarith
  · intro z v
    have hd : HasFDerivAt (φ.normed volume) (fderiv ℝ (φ.normed volume) (y - z)) (y - z) :=
      ((φ.contDiff_normed (n := 1)).differentiable one_ne_zero (y - z)).hasFDerivAt
    have := (hd.comp z ((hasFDerivAt_id z).const_sub y)).fderiv
    rw [show (fun z => φ.normed volume (y - z)) = (φ.normed volume) ∘ (HSub.hSub y) from rfl,
      this]
    simp

theorem convolution_fderiv_normed_bump_eq_zero (N : RealFourSpace → ℝ)
    (hgrad : ∀ ψ : RealFourSpace → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ ball 0 1 → ∀ v,
      ∫ y, fderiv ℝ ψ y v * N y = 0)
    (φ : ContDiffBump (0 : RealFourSpace)) (y : RealFourSpace) (hy : ‖y‖ < 1 - φ.rOut) :
    (fderiv ℝ (φ.normed volume) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).precompL RealFourSpace, volume] N) y = 0 := by
  rw [convolution_eq_swap]
  ext v
  obtain ⟨h1, h2, h3⟩ := contDiff_tsupport_fderiv_normed_bump_sub φ y hy
  by_cases hi : Integrable (fun t => (ContinuousLinearMap.lsmul ℝ ℝ).precompL RealFourSpace
      (fderiv ℝ (φ.normed volume) (y - t)) (N t))
  · rw [ContinuousLinearMap.integral_apply hi]
    have := hgrad _ h1 h2 v
    simp only [h3, neg_mul, integral_neg, neg_eq_zero] at this
    simpa using this
  · rw [integral_undef hi]

theorem convolution_normed_bump_eq_convolution_zero (N : RealFourSpace → ℝ) (hN : LocallyIntegrable N volume)
    (hgrad : ∀ ψ : RealFourSpace → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ ball 0 1 → ∀ v,
      ∫ y, fderiv ℝ ψ y v * N y = 0)
    (φ : ContDiffBump (0 : RealFourSpace)) (x : RealFourSpace) (hx : ‖x‖ < 1 - φ.rOut) :
    (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] N) x =
      (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] N) 0 := by
  have hD : ∀ y, HasFDerivAt (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] N)
      ((fderiv ℝ (φ.normed volume) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).precompL RealFourSpace, volume] N) y) y :=
    fun y => φ.hasCompactSupport_normed.hasFDerivAt_convolution_left _
      (φ.contDiff_normed (n := 1)) hN y
  have hs : IsOpen (ball (0 : RealFourSpace) (1 - φ.rOut)) := isOpen_ball
  refine hs.is_const_of_fderiv_eq_zero (convex_ball _ _).isPreconnected
    (fun y _ => (hD y).differentiableAt.differentiableWithinAt) ?_ ?_ ?_
  · intro y hy
    rw [(hD y).fderiv]
    exact convolution_fderiv_normed_bump_eq_zero N hgrad φ y (mem_ball_zero_iff.mp hy)
  · exact mem_ball_zero_iff.mpr hx
  · rw [mem_ball_zero_iff, norm_zero]; linarith [norm_nonneg x]

def shrinkingBump (n : ℕ) : ContDiffBump (0 : RealFourSpace) where
  rIn := 1 / ((n : ℝ) + 1) / 2
  rOut := 1 / ((n : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have : 0 < 1 / ((n : ℝ) + 1) := by positivity
    linarith

theorem exists_int_ae_eq_on_ball (N : RealFourSpace → ℝ) (hN : Integrable N) (hZ : ∀ᵐ y, ∃ n : ℤ, N y = n)
    (hgrad : ∀ ψ : RealFourSpace → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ ball 0 1 → ∀ v,
      ∫ y, fderiv ℝ ψ y v * N y = 0) :
    ∃ c : ℤ, ∀ᵐ y, y ∈ ball (0 : RealFourSpace) 1 → N y = c := by
  have hr : Tendsto (fun n => (shrinkingBump n).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hae := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := volume) (K := 2)
    hr (Eventually.of_forall fun n => by simp only [shrinkingBump]; linarith) hN.locallyIntegrable
  set c : ℕ → ℝ := fun n => ((shrinkingBump n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] N) 0
  have key : ∀ y ∈ ball (0 : RealFourSpace) 1,
      Tendsto (fun n => ((shrinkingBump n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] N) y)
        atTop (𝓝 (N y)) → Tendsto c atTop (𝓝 (N y)) := by
    intro y hy ht
    rw [mem_ball_zero_iff] at hy
    have hev : ∀ᶠ n in atTop, (shrinkingBump n).rOut < 1 - ‖y‖ := hr.eventually (gt_mem_nhds (by linarith))
    refine ht.congr' ?_
    filter_upwards [hev] with n hn
    exact convolution_normed_bump_eq_convolution_zero N hN.locallyIntegrable hgrad (shrinkingBump n) y (by linarith)
  have hQ := hae.and hZ
  obtain ⟨y0, hy0b, hy0t, m, hm⟩ : ∃ y0 ∈ ball (0 : RealFourSpace) 1,
      Tendsto (fun n => ((shrinkingBump n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] N) y0)
        atTop (𝓝 (N y0)) ∧ ∃ n : ℤ, N y0 = n := by
    by_contra hne
    push Not at hne
    have h0 : volume (ball (0 : RealFourSpace) 1) = 0 :=
      measure_mono_null (fun y hy => fun h => by
        obtain ⟨h1, h2⟩ := h
        obtain ⟨n, hn⟩ := h2
        exact hne y hy h1 n hn) (ae_iff.mp hQ)
    exact (measure_ball_pos volume (0 : RealFourSpace) one_pos).ne' h0
  refine ⟨m, ?_⟩
  filter_upwards [hQ] with y hy hyb
  rw [← hm]
  exact tendsto_nhds_unique (key y hyb hy.1) (key y0 hy0b hy0t)

end ZeroWeakGradientConstancy

open ZeroWeakGradientConstancy in
theorem degreeIsInteger_of_signedAreaFormula [Fact IntegralFDerivCompMulDetEqZero] [Fact SignedAreaFormula] : DegreeIsInteger := by
  intro Ω K G hΩ hK hKΩ hG hout
  obtain ⟨N, hNi, hNZ, hN⟩ := (Fact.out : SignedAreaFormula) Ω K G hΩ hK hKΩ hG
  obtain ⟨c, hc⟩ := exists_int_ae_eq_on_ball N hNi hNZ
    (integral_fderiv_apply_mul_eq_zero (Fact.out : IntegralFDerivCompMulDetEqZero) Ω K G hΩ hK hKΩ hG hout N hN)
  refine ⟨c, fun φ hφ hs => ?_⟩
  have hz : ∀ y, y ∉ ball (0 : RealFourSpace) 1 → φ y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport (fun h => hy (hs h))
  obtain ⟨C, hC⟩ := hφ.bounded_above_of_compact_support (hasCompactSupport_of_tsupport_subset_ball φ hs)
  rw [setIntegral_eq_of_eq_zero_off_compact Ω K hΩ hK hKΩ _ ?_, hN φ hφ ⟨C, fun y => by simpa [Real.norm_eq_abs] using hC y⟩]
  · rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hc] with y hy
    by_cases hb : y ∈ ball (0 : RealFourSpace) 1
    · rw [hy hb]; ring
    · simp [hz y hb]
  · intro x hx
    have : G x ∉ ball (0 : RealFourSpace) 1 := by
      rw [mem_ball_zero_iff]; linarith [hout x hx]
    simp [hz _ this]

instance instFactDegreeIsInteger [Fact IntegralFDerivCompMulDetEqZero] [Fact SignedAreaFormula] : Fact DegreeIsInteger :=
  ⟨degreeIsInteger_of_signedAreaFormula⟩

end MonopoleEquations
