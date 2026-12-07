import MonopoleEquations.ConnectionsAndCurvature.SignTrivializationExistence
open scoped RealInnerProductSpace ContDiff Manifold Topology
noncomputable section
namespace MonopoleEquations
namespace LineBundleSignTrivialization

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {κ : TransitionCocycle 𝒜 W} {π : 𝒜.LocalFamily (W →L[ℝ] W)} {O₀ O₁ : Set X} {g₀ g₁ : ChartBasisIndex 𝒜 W → X → ℝ}

open Classical in
def trivializationSign (π : 𝒜.LocalFamily (W →L[ℝ] W)) (g₀ g₁ : ChartBasisIndex 𝒜 W → X → ℝ) (p : X) : ℝ :=
  if h : ∃ i, p ∈ nonvanishingLocus π i then g₀ h.choose p * g₁ h.choose p else 0

theorem trivializationSign_eq (h₀ : IsSignTrivialization κ π O₀ g₀) (h₁ : IsSignTrivialization κ π O₁ g₁) (H : IsLineProjectionFamily κ π) {i : ChartBasisIndex 𝒜 W} {p : X}
    (hp₀ : p ∈ O₀) (hp₁ : p ∈ O₁) (hi : p ∈ nonvanishingLocus π i) : trivializationSign π g₀ g₁ p = g₀ i p * g₁ i p := by
  have hex : ∃ i, p ∈ nonvanishingLocus π i := ⟨i, hi⟩
  rw [trivializationSign, dif_pos hex]
  exact mul_eq_mul_of_isSignTrivialization h₀ h₁ H hp₀ hp₁ hex.choose_spec hi

theorem trivializationSign_sq (h₀ : IsSignTrivialization κ π O₀ g₀) (h₁ : IsSignTrivialization κ π O₁ g₁) (H : IsLineProjectionFamily κ π) {p : X}
    (hp : p ∈ O₀ ∩ O₁) : trivializationSign π g₀ g₁ p ^ 2 = 1 := by
  obtain ⟨i, hi⟩ := exists_mem_nonvanishingLocus H p
  rw [trivializationSign_eq h₀ h₁ H hp.1 hp.2 hi, mul_pow, h₀.sq_eq_one i p ⟨hi, hp.1⟩, h₁.sq_eq_one i p ⟨hi, hp.2⟩, one_mul]

theorem continuousOn_trivializationSign (h₀ : IsSignTrivialization κ π O₀ g₀) (h₁ : IsSignTrivialization κ π O₁ g₁) (H : IsLineProjectionFamily κ π) (ho₀ : IsOpen O₀)
    (ho₁ : IsOpen O₁) : ContinuousOn (trivializationSign π g₀ g₁) (O₀ ∩ O₁) := by
  intro p hp
  obtain ⟨i, hi⟩ := exists_mem_nonvanishingLocus H p
  have hN : nonvanishingLocus π i ∩ (O₀ ∩ O₁) ∈ 𝓝 p := ((isOpen_nonvanishingLocus H i).inter (ho₀.inter ho₁)).mem_nhds ⟨hi, hp⟩
  have hc : ContinuousAt (fun q => g₀ i q * g₁ i q) p :=
    ((h₀.continuousOn i).continuousAt (((isOpen_nonvanishingLocus H i).inter ho₀).mem_nhds ⟨hi, hp.1⟩)).mul
      ((h₁.continuousOn i).continuousAt (((isOpen_nonvanishingLocus H i).inter ho₁).mem_nhds ⟨hi, hp.2⟩))
  refine (hc.congr ?_).continuousWithinAt
  filter_upwards [hN] with q hq
  exact (trivializationSign_eq h₀ h₁ H hq.2.1 hq.2.2 hq.1).symm

theorem exists_trivializationSign_eq_const (T : InversionChartPair X) (h₀ : IsSignTrivialization κ π (T.chart 0).source g₀)
    (h₁ : IsSignTrivialization κ π (T.chart 1).source g₁) (H : IsLineProjectionFamily κ π) :
    ∃ s₀ : ℝ, s₀ ^ 2 = 1 ∧ ∀ p ∈ (T.chart 0).source ∩ (T.chart 1).source, trivializationSign π g₀ g₁ p = s₀ := by
  have hsrc : ∀ y : RealFourSpace, (T.chart 0).symm y ∈ (T.chart 0).source :=
    fun y => (T.chart 0).map_target (by rw [T.chart_target_eq_univ 0]; trivial)
  have hsrc1 : ∀ y : RealFourSpace, (T.chart 0).symm y ∈ (T.chart 1).source ↔ y ≠ 0 := T.symm_mem_source_iff_ne_zero 0 1 (by decide)
  have hF : ContinuousOn (fun y => trivializationSign π g₀ g₁ ((T.chart 0).symm y)) {0}ᶜ :=
    (continuousOn_trivializationSign h₀ h₁ H (T.chart 0).open_source (T.chart 1).open_source).comp
      (continuous_chart_symm T 0).continuousOn fun y hy => ⟨hsrc y, (hsrc1 y).2 hy⟩
  have hpc : IsPreconnected ({0}ᶜ : Set RealFourSpace) :=
    (isConnected_compl_singleton_of_one_lt_rank
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace, Fintype.card_fin]; norm_num) 0).isPreconnected
  have hsq : Set.EqOn ((fun y => trivializationSign π g₀ g₁ ((T.chart 0).symm y)) ^ 2) 1 {0}ᶜ := fun y hy => by
    simp only [Pi.pow_apply, Pi.one_apply]
    exact trivializationSign_sq h₀ h₁ H ⟨hsrc y, (hsrc1 y).2 hy⟩
  have key : ∀ p ∈ (T.chart 0).source ∩ (T.chart 1).source,
      T.chart 0 p ∈ ({0}ᶜ : Set RealFourSpace) ∧ (T.chart 0).symm (T.chart 0 p) = p := fun p hp =>
    ⟨(hsrc1 _).1 (by rw [(T.chart 0).left_inv hp.1]; exact hp.2), (T.chart 0).left_inv hp.1⟩
  rcases hpc.eq_one_or_eq_neg_one_of_sq_eq hF hsq with h | h
  · refine ⟨1, by norm_num, fun p hp => ?_⟩
    have := h (key p hp).1
    simpa only [(key p hp).2, Pi.one_apply] using this
  · refine ⟨-1, by norm_num, fun p hp => ?_⟩
    have := h (key p hp).1
    simpa only [(key p hp).2, Pi.neg_apply, Pi.one_apply] using this

end LineBundleSignTrivialization
end MonopoleEquations
