import MonopoleEquations.BubbleTreeModels.SectionCoordsDistBoundAlgebra
open scoped ContDiff Topology RealInnerProductSpace
open Metric Filter Set
noncomputable section
namespace MonopoleEquations.SectionCoordsDistControl

variable {A : Type} [PseudoMetricSpace A] {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem IsBoundedAndNormSubLeMulDist.of_contDiffOn_comp_dist_controlled_time {U : Set RealFourSpace} (hU : IsOpen U) {G : ℝ × RealFourSpace → W} (hG : ContDiffOn ℝ 1 G ((univ : Set ℝ) ×ˢ U))
    {K : Set RealFourSpace} (hK : IsCompact K) (hKU : K ⊆ U) {S : Set A} {τ : A → ℝ} {C R t₀ : ℝ}
    (hτ : ∀ x ∈ S, ∀ x' ∈ S, |τ x - τ x'| ≤ C * dist x x') (hR : ∀ x ∈ S, |τ x - t₀| ≤ R) :
    IsBoundedAndNormSubLeMulDist S K (fun x y => G (τ x, y)) := by
  have hO : IsOpen ((univ : Set ℝ) ×ˢ U) := isOpen_univ.prod hU
  set T := Icc (t₀ - R) (t₀ + R)
  have hTK : IsCompact (T ×ˢ K) := isCompact_Icc.prod hK
  have hsub : T ×ˢ K ⊆ univ ×ˢ U := prod_mono (subset_univ _) hKU
  obtain ⟨M, hM⟩ := hTK.exists_bound_of_continuousOn (hG.continuousOn.mono hsub)
  obtain ⟨M', hM'⟩ := hTK.exists_bound_of_continuousOn
    ((hG.continuousOn_fderiv_of_isOpen hO le_rfl).mono hsub)
  have hmem : ∀ x ∈ S, τ x ∈ T := fun x hx => by
    have := hR x hx; rw [abs_le] at this; exact ⟨by linarith, by linarith⟩
  have hlip : ∀ y ∈ K, ∀ t ∈ T, ∀ t' ∈ T, ‖G (t, y) - G (t', y)‖ ≤ max M' 0 * ‖t - t'‖ := by
    intro y hy t ht t' ht'
    have hd : ∀ s ∈ T, HasDerivWithinAt (fun s => G (s, y)) (fderiv ℝ G (s, y) ((1 : ℝ), (0 : RealFourSpace))) T s := by
      intro s _
      have hda : DifferentiableAt ℝ G (s, y) :=
        (hG.contDiffAt (hO.mem_nhds ⟨mem_univ _, hKU hy⟩)).differentiableAt one_ne_zero
      have h2 : HasDerivAt (fun s : ℝ => (s, y)) ((1 : ℝ), (0 : RealFourSpace)) s :=
        (hasDerivAt_id s).prodMk (hasDerivAt_const s y)
      exact (hda.hasFDerivAt.comp_hasDerivAt s h2).hasDerivWithinAt
    refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd (fun s hs => ?_) (convex_Icc _ _) ht' ht
    refine ((fderiv ℝ G (s, y)).le_opNorm _).trans ?_
    have : ‖((1 : ℝ), (0 : RealFourSpace))‖ = 1 := by simp
    rw [this, mul_one]
    exact (hM' (s, y) ⟨hs, hy⟩).trans (le_max_left _ _)
  refine ⟨max M 0, max M' 0 * max C 0, le_max_right _ _, by positivity, fun x hx y hy => ⟨?_, fun x' hx' => ?_⟩⟩
  · exact (hM (τ x, y) ⟨hmem x hx, hy⟩).trans (le_max_left _ _)
  · refine (hlip y hy _ (hmem x hx) _ (hmem x' hx')).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (le_max_right _ _)
    rw [Real.norm_eq_abs]
    exact (hτ x hx x' hx').trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)

theorem norm_sub_eq_norm_iteratedFDeriv_zero_sub (f g : RealFourSpace → W) (y : RealFourSpace) :
    ‖f y - g y‖ = ‖iteratedFDeriv ℝ 0 f y - iteratedFDeriv ℝ 0 g y‖ := by
  rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := fun y => f y - g y) (x := y)]
  congr 1

theorem norm_fderiv_sub_le_norm_iteratedFDeriv_one_sub (f g : RealFourSpace → W) (y : RealFourSpace) :
    ‖fderiv ℝ f y - fderiv ℝ g y‖ ≤ ‖iteratedFDeriv ℝ 1 f y - iteratedFDeriv ℝ 1 g y‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  have := (iteratedFDeriv ℝ 1 f y - iteratedFDeriv ℝ 1 g y).le_opNorm (fun _ => v)
  simp only [ContinuousMultilinearMap.sub_apply, iteratedFDeriv_one_apply, Finset.univ_unique,
    Finset.prod_singleton] at this
  simpa using this

theorem IsBoundedAndNormSubLeMulDist.of_iteratedFDerivTwoDistBoundedOnCompacts {D : Set A} {U : Set RealFourSpace} {f : A → RealFourSpace → W} (h : IteratedFDerivTwoDistBoundedOnCompacts D U f) {K : Set RealFourSpace}
    (hK : IsCompact K) (hKU : K ⊆ U) {x₀ : A} (hx₀ : x₀ ∈ D) (hc : ContinuousOn (f x₀) K)
    (hc1 : ContinuousOn (fderiv ℝ (f x₀)) K) :
    IsBoundedAndNormSubLeMulDist (D ∩ ball x₀ 1) K f ∧ IsBoundedAndNormSubLeMulDist (D ∩ ball x₀ 1) K (fun x => fderiv ℝ (f x)) := by
  obtain ⟨C, hC⟩ := h K hKU hK
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hc
  obtain ⟨M1, hM1⟩ := hK.exists_bound_of_continuousOn hc1
  have h0 : ∀ x ∈ D, ∀ x' ∈ D, ∀ y ∈ K, ‖f x y - f x' y‖ ≤ max C 0 * dist x x' := fun x hx x' hx' y hy => by
    rw [norm_sub_eq_norm_iteratedFDeriv_zero_sub]
    exact (hC x hx x' hx' y hy 0 (by norm_num)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
  have h1 : ∀ x ∈ D, ∀ x' ∈ D, ∀ y ∈ K, ‖fderiv ℝ (f x) y - fderiv ℝ (f x') y‖ ≤ max C 0 * dist x x' :=
    fun x hx x' hx' y hy => (norm_fderiv_sub_le_norm_iteratedFDeriv_one_sub _ _ y).trans
      ((hC x hx x' hx' y hy 1 (by norm_num)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg))
  constructor
  · refine ⟨max M 0 + max C 0, max C 0, by positivity, le_max_right _ _, fun x hx y hy => ⟨?_, fun x' hx' =>
      h0 x hx.1 x' hx'.1 y hy⟩⟩
    have e1 := h0 x hx.1 x₀ hx₀ y hy
    have e2 : dist x x₀ < 1 := hx.2
    calc ‖f x y‖ = ‖f x₀ y + (f x y - f x₀ y)‖ := by congr 1; abel
      _ ≤ ‖f x₀ y‖ + ‖f x y - f x₀ y‖ := norm_add_le _ _
      _ ≤ max M 0 + max C 0 := add_le_add ((hM y hy).trans (le_max_left _ _))
          (e1.trans (mul_le_of_le_one_right (le_max_right _ _) e2.le))
  · refine ⟨max M1 0 + max C 0, max C 0, by positivity, le_max_right _ _, fun x hx y hy => ⟨?_, fun x' hx' =>
      h1 x hx.1 x' hx'.1 y hy⟩⟩
    have e1 := h1 x hx.1 x₀ hx₀ y hy
    have e2 : dist x x₀ < 1 := hx.2
    calc ‖fderiv ℝ (f x) y‖ = ‖fderiv ℝ (f x₀) y + (fderiv ℝ (f x) y - fderiv ℝ (f x₀) y)‖ := by congr 1; abel
      _ ≤ ‖fderiv ℝ (f x₀) y‖ + ‖fderiv ℝ (f x) y - fderiv ℝ (f x₀) y‖ := norm_add_le _ _
      _ ≤ max M1 0 + max C 0 := add_le_add ((hM1 y hy).trans (le_max_left _ _))
          (e1.trans (mul_le_of_le_one_right (le_max_right _ _) e2.le))

end MonopoleEquations.SectionCoordsDistControl
