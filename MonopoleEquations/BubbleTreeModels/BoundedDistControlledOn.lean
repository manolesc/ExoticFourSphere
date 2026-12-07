import MonopoleEquations.BubbleTreeModels.MomentDistEstimates
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion NNReal ENNReal
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.MomentDistControlledDependence

theorem norm_sub_le_of_fderiv_le_on_cthickening {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {K K' : Set E} {δ : ℝ} (hδ : 0 < δ) (hK' : cthickening δ K ⊆ K') {f : E → W}
    (hd : ∀ q ∈ K', DifferentiableAt ℝ f q) {M0 M1 : ℝ} (h0 : ∀ q ∈ K', ‖f q‖ ≤ M0)
    (h1 : ∀ q ∈ K', ‖fderiv ℝ f q‖ ≤ M1) :
    ∀ p ∈ K, ∀ p' ∈ K, ‖f p - f p'‖ ≤ max M1 (2 * M0 / δ) * ‖p - p'‖ := by
  intro p hp p' hp'
  have hsub : ball p δ ⊆ K' := fun q hq =>
    hK' (mem_cthickening_of_dist_le q p δ K hp (mem_ball.1 hq).le)
  by_cases h : ‖p - p'‖ < δ
  · have := (convex_ball p δ).norm_image_sub_le_of_norm_fderiv_le (fun q hq => hd q (hsub hq))
      (fun q hq => h1 q (hsub hq)) (mem_ball.2 (by rwa [dist_eq_norm, norm_sub_rev])) (mem_ball_self hδ)
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · rw [not_lt] at h
    have hM0 : 0 ≤ M0 := (norm_nonneg _).trans (h0 p (hsub (mem_ball_self hδ)))
    have e1 : ‖f p - f p'‖ ≤ 2 * M0 := by
      have := norm_sub_le (f p) (f p')
      have a1 := h0 p (hK' (self_subset_cthickening K hp))
      have a2 := h0 p' (hK' (self_subset_cthickening K hp'))
      linarith
    have e2 : 2 * M0 ≤ 2 * M0 / δ * ‖p - p'‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
      exact mul_le_mul_of_nonneg_left h (by positivity)
    exact e1.trans (e2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))

theorem norm_iteratedFDeriv_zero_sub {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (f g : RealFourSpace → W) (q : RealFourSpace) :
    ‖iteratedFDeriv ℝ 0 f q - iteratedFDeriv ℝ 0 g q‖ = ‖f q - g q‖ := by
  rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp]
  simp only [Function.comp_apply]
  rw [← map_sub, LinearIsometryEquiv.norm_map]

def IsBoundedDistControlledOn {A E W : Type} [PseudoMetricSpace A] [SeminormedAddCommGroup E] [SeminormedAddCommGroup W]
    (U : Set A) (H : Set E) (f : A → E → W) (M : ℝ) : Prop :=
  ∀ x ∈ U, ∀ x' ∈ U, ∀ p ∈ H, ∀ p' ∈ H, ‖f x p‖ ≤ M ∧ ‖f x p - f x' p'‖ ≤ M * (dist x x' + ‖p - p'‖)

theorem IsBoundedDistControlledOn.mono {A E W : Type} [PseudoMetricSpace A] [SeminormedAddCommGroup E] [SeminormedAddCommGroup W]
    {U U' : Set A} {H H' : Set E} {f : A → E → W} {M M' : ℝ} (h : IsBoundedDistControlledOn U H f M) (hU : U' ⊆ U) (hH : H' ⊆ H)
    (hM : M ≤ M') : IsBoundedDistControlledOn U' H' f M' := fun x hx x' hx' p hp p' hp' =>
  let q := h x (hU hx) x' (hU hx') p (hH hp) p' (hH hp')
  ⟨q.1.trans hM, q.2.trans (mul_le_mul_of_nonneg_right hM (by positivity))⟩

theorem IsBoundedDistControlledOn.nonneg {A E W : Type} [PseudoMetricSpace A] [SeminormedAddCommGroup E] [SeminormedAddCommGroup W]
    {U : Set A} {H : Set E} {f : A → E → W} {M : ℝ} (h : IsBoundedDistControlledOn U H f M) {x : A} (hx : x ∈ U) {p : E}
    (hp : p ∈ H) : 0 ≤ M := (norm_nonneg _).trans (h x hx x hx p hp p hp).1

theorem exists_isBoundedDistControlledOn_ball_of_jets {d : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {D : Set (StandardInnerSpace d)} {O : Set RealFourSpace}
    {f : StandardInnerSpace d → RealFourSpace → W} (hL : IteratedFDerivTwoDistBoundedOnCompacts D O f) (hO : IsOpen O) (hs : ∀ x ∈ D, ContDiffOn ℝ 1 (f x) O)
    {H : Set RealFourSpace} (hH : IsCompact H) (hHO : H ⊆ O) {x₀ : StandardInnerSpace d} (hx₀ : x₀ ∈ D) :
    ∃ M, IsBoundedDistControlledOn (D ∩ ball x₀ 1) H f M := by
  obtain ⟨δ, hδ, hK'⟩ := hH.exists_cthickening_subset_open hO hHO
  have hK'c : IsCompact (cthickening δ H) := hH.cthickening
  obtain ⟨C, hC⟩ := hL _ hK' hK'c
  have c0 : ContinuousOn (f x₀) (cthickening δ H) := ((hs x₀ hx₀).continuousOn).mono hK'
  have c1 : ContinuousOn (fderiv ℝ (f x₀)) (cthickening δ H) :=
    ((hs x₀ hx₀).continuousOn_fderiv_of_isOpen hO le_rfl).mono hK'
  obtain ⟨M0, hM0⟩ := hK'c.exists_bound_of_continuousOn c0
  obtain ⟨M1, hM1⟩ := hK'c.exists_bound_of_continuousOn c1
  have b0 : ∀ x ∈ D ∩ ball x₀ 1, ∀ q ∈ cthickening δ H, ‖f x q‖ ≤ M0 + |C| := by
    intro x hx q hq
    have e := hC x hx.1 x₀ hx₀ q hq 0 (by norm_num)
    rw [norm_iteratedFDeriv_zero_sub] at e
    have hd : dist x x₀ < 1 := hx.2
    have : C * dist x x₀ ≤ |C| := by
      nlinarith [le_abs_self C, abs_nonneg C, dist_nonneg (x := x) (y := x₀)]
    have := norm_sub_norm_le (f x q) (f x₀ q)
    linarith [hM0 q hq]
  have b1 : ∀ x ∈ D ∩ ball x₀ 1, ∀ q ∈ cthickening δ H, ‖fderiv ℝ (f x) q‖ ≤ M1 + |C| := by
    intro x hx q hq
    have e := hC x hx.1 x₀ hx₀ q hq 1 (by norm_num)
    have e2 := norm_sub_norm_le (iteratedFDeriv ℝ 1 (f x) q) (iteratedFDeriv ℝ 1 (f x₀) q)
    rw [norm_iteratedFDeriv_one, norm_iteratedFDeriv_one] at e2
    have hd : dist x x₀ < 1 := hx.2
    have : C * dist x x₀ ≤ |C| := by
      nlinarith [le_abs_self C, abs_nonneg C, dist_nonneg (x := x) (y := x₀)]
    linarith [hM1 q hq]
  obtain ⟨C0, hC0⟩ := hL _ hHO hH
  refine ⟨max (M0 + |C|) (max (max (M1 + |C|) (2 * (M0 + |C|) / δ)) |C0|), ?_⟩
  intro x hx x' hx' p hp p' hp'
  have hpK : p ∈ cthickening δ H := self_subset_cthickening (δ := δ) H hp
  refine ⟨(b0 x hx p hpK).trans (le_max_left _ _), ?_⟩
  have l1 := norm_sub_le_of_fderiv_le_on_cthickening hδ le_rfl (fun q hq => ((hs x hx.1).differentiableOn one_ne_zero q (hK' hq)).differentiableAt
    (hO.mem_nhds (hK' hq))) (b0 x hx) (b1 x hx) p hp p' hp'
  have l2 := hC0 x hx.1 x' hx'.1 p' hp' 0 (by norm_num)
  rw [norm_iteratedFDeriv_zero_sub] at l2
  have e : f x p - f x' p' = (f x p - f x p') + (f x p' - f x' p') := by abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  set Mx := max (M0 + |C|) (max (max (M1 + |C|) (2 * (M0 + |C|) / δ)) |C0|)
  have m1 : max (M1 + |C|) (2 * (M0 + |C|) / δ) ≤ Mx := (le_max_left _ _).trans (le_max_right _ _)
  have m2 : C0 ≤ Mx := (le_abs_self _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have := mul_le_mul_of_nonneg_right m1 (norm_nonneg (p - p'))
  have := mul_le_mul_of_nonneg_right m2 (dist_nonneg (x := x) (y := x'))
  nlinarith

end MonopoleEquations.MomentDistControlledDependence
