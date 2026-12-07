import MonopoleEquations.RadialAndCylinderGauges.DbarIteratedDirectionalDeriv
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace LocalDbarEstimates
open PlanarFieldEquations

lemma integrableOn_ball_of_continuousOn_ball {F : ℂ → ℝ} {z₀ : ℂ} {r R : ℝ} (hF : ContinuousOn F (ball z₀ R)) (hr : r < R) :
    IntegrableOn F (ball z₀ r) :=
  ((hF.mono (closedBall_subset_ball hr)).integrableOn_compact (isCompact_closedBall z₀ r)).mono_set
    ball_subset_closedBall

lemma setIntegral_ball_mono_radius {F : ℂ → ℝ} {z₀ : ℂ} {r R : ℝ} (hF : IntegrableOn F (ball z₀ R))
    (h0 : ∀ z ∈ ball z₀ R, 0 ≤ F z) (hr : r ≤ R) : ∫ z in ball z₀ r, F z ≤ ∫ z in ball z₀ R, F z :=
  setIntegral_mono_set hF (by
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz using h0 z hz)
    (ball_subset_ball hr).eventuallyLE

lemma setIntegral_sum_le_card_mul {S : Set ℂ} {ι : Type} (s : Finset ι) (h : ι → ℂ → ℝ)
    (hi : ∀ i ∈ s, IntegrableOn (h i) S) (b : ℝ) (hb : ∀ i ∈ s, ∫ z in S, h i z ≤ b) :
    ∫ z in S, ∑ i ∈ s, h i z ≤ s.card * b := by
  rw [integral_finsetSum s hi]
  refine (Finset.sum_le_sum hb).trans (le_of_eq ?_)
  simp

structure LinearDbarEqOnBall {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (j : ℕ) (K R : ℝ)
    (J : E →L[ℝ] E) (z₀ : ℂ) (f s : ℂ → E) (Z : ℂ → E →L[ℝ] E) (M : ℝ) : Prop where
  isOrthogonalComplexStructure : IsOrthogonalComplexStructure J
  contDiffOn_sol : ContDiffOn ℝ ∞ f (ball z₀ R)
  contDiffOn_source : ContDiffOn ℝ ∞ s (ball z₀ R)
  contDiffOn_coeff : ContDiffOn ℝ ∞ Z (ball z₀ R)
  iteratedFDerivBoundedOn_coeff : IteratedFDerivBoundedOn (j + 1) K Z (ball z₀ R)
  dbar_eq : ∀ z ∈ ball z₀ R, dbar J f z = Z z (f z) + s z
  integrableOn_sq_norm_sol : IntegrableOn (‖f ·‖ ^ 2) (ball z₀ R)
  integral_sq_norm_sol_le : ∫ z in ball z₀ R, ‖f z‖ ^ 2 ≤ M ^ 2
  bound_nonneg : 0 ≤ M
  integral_sq_iteratedFDerivNorm_source_le : ∀ i ≤ j + 1, IntegrableOn (iteratedFDerivNorm i s · ^ 2) (ball z₀ R) ∧ ∫ z in ball z₀ R, iteratedFDerivNorm i s z ^ 2 ≤ M ^ 2

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma continuousOn_iteratedFDerivNorm_sq {F : ℂ → E} {U : Set ℂ} (hF : ContDiffOn ℝ ∞ F U) (hU : IsOpen U) (k : ℕ) :
    ContinuousOn (fun x => iteratedFDerivNorm k F x ^ 2) U := (continuousOn_iteratedFDerivNorm hF hU k).pow 2

lemma dbar_iteratedDirectionalDeriv_eq (J : E →L[ℝ] E) (f : ℂ → E) (k : ℕ) (w : Fin k → Bool) :
    dbar J (iteratedDirectionalDeriv k w f) = fun z => iteratedDirectionalDeriv (k + 1) (Fin.cons false w) f z - J (iteratedDirectionalDeriv (k + 1) (Fin.cons true w) f z) := by
  funext z; rw [dbar, derivAlongReal_iteratedDirectionalDeriv, derivAlongImag_iteratedDirectionalDeriv]

lemma continuousOn_sq_norm_dbar_iteratedDirectionalDeriv (J : E →L[ℝ] E) {f : ℂ → E} {U : Set ℂ} (hf : ContDiffOn ℝ ∞ f U) (hU : IsOpen U)
    (k : ℕ) (w : Fin k → Bool) : ContinuousOn (fun z => ‖dbar J (iteratedDirectionalDeriv k w f) z‖ ^ 2) U := by
  rw [dbar_iteratedDirectionalDeriv_eq]
  exact (((contDiffOn_iteratedDirectionalDeriv hf hU _ _).continuousOn.sub (J.continuous.comp_continuousOn (contDiffOn_iteratedDirectionalDeriv hf hU _ _).continuousOn)).norm).pow 2

lemma sq_norm_dbar_iteratedDirectionalDeriv_le {j : ℕ} {K R M : ℝ} {J : E →L[ℝ] E} {z₀ : ℂ} {f s : ℂ → E} {Z : ℂ → E →L[ℝ] E}
    (H : LinearDbarEqOnBall j K R J z₀ f s Z M) (n : ℕ) (hn : n ≤ j + 1) (w : Fin n → Bool) {z : ℂ} (hz : z ∈ ball z₀ R) :
    ‖dbar J (iteratedDirectionalDeriv n w f) z‖ ^ 2 ≤ 2 * (n + 1) * (2 ^ n * |K|) ^ 2 *
      ∑ i ∈ Finset.range (n + 1), iteratedFDerivNorm (n - i) f z ^ 2 + 2 * iteratedFDerivNorm n s z ^ 2 := by
  have hU : IsOpen (ball z₀ R) := isOpen_ball
  have hZf : ContDiffOn ℝ ∞ (fun y => Z y (f y) + s y) (ball z₀ R) := (H.contDiffOn_coeff.clm_apply H.contDiffOn_sol).add H.contDiffOn_source
  have e1 : dbar J (iteratedDirectionalDeriv n w f) z = iteratedDirectionalDeriv n w (fun y => Z y (f y) + s y) z := by
    rw [dbar_iteratedDirectionalDeriv_comm J H.contDiffOn_sol hU n w z hz]
    exact iteratedDirectionalDeriv_congr hU H.dbar_eq n w z hz
  have h1 : ‖dbar J (iteratedDirectionalDeriv n w f) z‖ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (|K| * iteratedFDerivNorm (n - i) f z) + iteratedFDerivNorm n s z := by
    rw [e1]
    refine (norm_iteratedDirectionalDeriv_le hZf hU n w hz).trans (iteratedFDerivNorm_apply_add_le H.contDiffOn_sol H.contDiffOn_source H.contDiffOn_coeff hU n |K| (fun i hi y hy => ?_) hz)
    exact (H.iteratedFDerivBoundedOn_coeff i (by omega) y hy).trans (le_abs_self K)
  have h2 : (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (|K| * iteratedFDerivNorm (n - i) f z)) ^ 2 ≤
      (n + 1) * ((2 ^ n * |K|) ^ 2 * ∑ i ∈ Finset.range (n + 1), iteratedFDerivNorm (n - i) f z ^ 2) := by
    have hs := sq_sum_le_card_mul_sum_sq (s := Finset.range (n + 1))
      (f := fun i => (n.choose i : ℝ) * (|K| * iteratedFDerivNorm (n - i) f z))
    rw [Finset.card_range, Nat.cast_add, Nat.cast_one] at hs
    refine hs.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _ => ?_)
    have hc : (n.choose i : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.choose_le_two_pow n i
    have hD : 0 ≤ iteratedFDerivNorm (n - i) f z := norm_nonneg _
    have h4 : (n.choose i : ℝ) * (|K| * iteratedFDerivNorm (n - i) f z) ≤ 2 ^ n * |K| * iteratedFDerivNorm (n - i) f z := by
      calc (n.choose i : ℝ) * (|K| * iteratedFDerivNorm (n - i) f z) ≤ 2 ^ n * (|K| * iteratedFDerivNorm (n - i) f z) :=
            mul_le_mul_of_nonneg_right hc (by positivity)
        _ = _ := by ring
    calc ((n.choose i : ℝ) * (|K| * iteratedFDerivNorm (n - i) f z)) ^ 2 ≤ (2 ^ n * |K| * iteratedFDerivNorm (n - i) f z) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h4 2
      _ = _ := by ring
  have h3 : ‖dbar J (iteratedDirectionalDeriv n w f) z‖ ^ 2 ≤ 2 * (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (|K| * iteratedFDerivNorm (n - i) f z)) ^ 2 +
      2 * iteratedFDerivNorm n s z ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg ((∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (|K| * iteratedFDerivNorm (n - i) f z)) - iteratedFDerivNorm n s z)]
  nlinarith [h2, h3]

end
end LocalDbarEstimates
end MonopoleEquations
