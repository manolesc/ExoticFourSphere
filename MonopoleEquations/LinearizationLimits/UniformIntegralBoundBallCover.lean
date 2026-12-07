import MonopoleEquations.LinearizationLimits.DeformationOperatorEstimates
open scoped ContDiff Topology RealInnerProductSpace Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace UniformIntegralPowFourBound

theorem exists_finite_ball_cover_cthickening_subset {K U : Set RealFourSpace} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ R > 0, ∃ F : Finset RealFourSpace, (∀ z ∈ F, z ∈ K) ∧ K ⊆ (⋃ z ∈ F, ball z R) ∧
      cthickening (3 * R) K ⊆ U := by
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨t, htK, htf, hcov⟩ := finite_cover_balls_of_compact hK (show 0 < δ / 3 by positivity)
  refine ⟨δ / 3, by positivity, htf.toFinset, fun z hz => htK (htf.mem_toFinset.1 hz), ?_, ?_⟩
  · intro x hx
    have := hcov hx
    simp only [mem_iUnion] at this ⊢
    obtain ⟨z, hz, hx⟩ := this
    exact ⟨z, htf.mem_toFinset.2 hz, hx⟩
  · have : 3 * (δ / 3) = δ := by ring
    rw [this]; exact hsub

theorem continuousOn_inverse_of_isInvertible {f : ℝ × RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)} {S : Set (ℝ × RealFourSpace)} (hf : ContinuousOn f S)
    (hi : ∀ z ∈ S, (f z).IsInvertible) : ContinuousOn (fun z => (f z).inverse) S := by
  intro z hz
  have hu : IsUnit (f z) := by
    obtain ⟨e, he⟩ := hi z hz
    exact ⟨⟨f z, e.symm, by ext x; simp [← he], by ext x; simp [← he]⟩, rfl⟩
  obtain ⟨u, hu⟩ := hu
  have h1 : ContinuousAt (Ring.inverse : (RealFourSpace →L[ℝ] RealFourSpace) → (RealFourSpace →L[ℝ] RealFourSpace)) (f z) := by
    rw [← hu]; exact NormedRing.inverse_continuousAt u
  have h2 := h1.comp_continuousWithinAt (hf z hz)
  rw [ContinuousLinearMap.ringInverse_eq_inverse] at h2
  exact h2

theorem exists_norm_inverse_le_and_norm_le_of_isCompact (f : ℝ × RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)) {U L : Set RealFourSpace} (hf : ContinuousOn f (univ ×ˢ U))
    (hi : ∀ t, ∀ x ∈ U, (f (t, x)).IsInvertible) (hL : IsCompact L) (hLU : L ⊆ U) :
    ∃ Kf : ℝ, ∀ t ∈ Icc (-1 : ℝ) 2, ∀ x ∈ L, ‖(f (t, x)).inverse‖ ≤ Kf ∧ ‖f (t, x)‖ ≤ Kf := by
  have hS : Icc (-1 : ℝ) 2 ×ˢ L ⊆ univ ×ˢ U := prod_mono (subset_univ _) hLU
  have hc : ContinuousOn (fun z => (f z, (f z).inverse)) (Icc (-1 : ℝ) 2 ×ˢ L) :=
    (hf.mono hS).prodMk (continuousOn_inverse_of_isInvertible (hf.mono hS) fun z hz => by
      obtain ⟨z1, z2⟩ := z
      exact hi z1 z2 (hLU hz.2))
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hL).exists_bound_of_continuousOn hc
  refine ⟨C, fun t ht x hx => ?_⟩
  have := hC (t, x) ⟨ht, hx⟩
  exact ⟨(norm_snd_le _).trans this, (norm_fst_le _).trans this⟩

theorem setIntegral_le_sum_integral_ball_of_subset_iUnion {g : RealFourSpace → ℝ} {K U : Set RealFourSpace} {F : Finset RealFourSpace} {R : ℝ}
    (hg : ContinuousOn g U) (hg0 : ∀ x, 0 ≤ g x) (hK : IsCompact K) (hKU : K ⊆ U)
    (hcov : K ⊆ ⋃ z ∈ F, ball z R) (hb : ∀ z ∈ F, closedBall z R ⊆ U) :
    ∫ x in K, g x ≤ ∑ z ∈ F, ∫ x in ball z R, g x := by
  have hint : ∀ z ∈ F, IntegrableOn g (ball z R) := fun z hz =>
    ((hg.mono (hb z hz)).integrableOn_compact (isCompact_closedBall z R)).mono_set
      ball_subset_closedBall
  have hKi : IntegrableOn g K := (hg.mono hKU).integrableOn_compact hK
  rw [← integral_indicator hK.isClosed.measurableSet]
  have : ∀ z ∈ F, ∫ x in ball z R, g x = ∫ x, (ball z R).indicator g x := fun z _ =>
    (integral_indicator measurableSet_ball).symm
  rw [Finset.sum_congr rfl this,
    ← integral_finsetSum F (fun z hz => (hint z hz).integrable_indicator measurableSet_ball)]
  refine integral_mono (hKi.integrable_indicator hK.isClosed.measurableSet)
    (integrable_finsetSum F fun z hz => (hint z hz).integrable_indicator measurableSet_ball) ?_
  intro x
  have hnn : ∀ z ∈ F, 0 ≤ (ball z R).indicator g x := fun z _ =>
    indicator_nonneg (fun y _ => hg0 y) x
  by_cases hx : x ∈ K
  · rw [indicator_of_mem hx]
    have := hcov hx
    simp only [mem_iUnion] at this
    obtain ⟨z, hz, hxz⟩ := this
    calc g x = (ball z R).indicator g x := (indicator_of_mem hxz g).symm
      _ ≤ ∑ z ∈ F, (ball z R).indicator g x := Finset.single_le_sum hnn hz
  · rw [indicator_of_notMem hx]
    exact Finset.sum_nonneg hnn

theorem setIntegral_ball_le_of_subset {g : RealFourSpace → ℝ} {L U : Set RealFourSpace} {z : RealFourSpace} {ρ : ℝ}
    (hg : ContinuousOn g U) (hg0 : ∀ x, 0 ≤ g x) (hL : IsCompact L) (hLU : L ⊆ U)
    (hb : ball z ρ ⊆ L) : ∫ x in ball z ρ, g x ≤ ∫ x in L, g x :=
  setIntegral_mono_set ((hg.mono hLU).integrableOn_compact hL)
    (Eventually.of_forall fun x => hg0 x) hb.eventuallyLE

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
theorem isContinuous_comp {f : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsContinuous f) {g : ℝ → ℝ} (hg : Continuous g) :
    𝒜.IsContinuous (fun a x => g (f a x)) :=
  ⟨fun a b x hx => by simp only [hf.1 a b x hx], fun a => hg.comp_continuousOn (hf.2 a)⟩
theorem isContinuous_add {f g : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsContinuous f) (hg : 𝒜.IsContinuous g) :
    𝒜.IsContinuous (fun a x => f a x + g a x) :=
  ⟨fun a b x hx => by simp only [hf.1 a b x hx, hg.1 a b x hx], fun a => (hf.2 a).add (hg.2 a)⟩
end

end UniformIntegralPowFourBound
end MonopoleEquations
