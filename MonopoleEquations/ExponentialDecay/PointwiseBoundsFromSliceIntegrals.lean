import MonopoleEquations.ExponentialDecay.SliceIntegralExpBounds
open scoped ContDiff Topology
open MeasureTheory Filter Metric Set
noncomputable section
namespace MonopoleEquations
namespace CylinderHigherDerivBounds
open PlanarFieldEquations

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma expBoundedOnLeftHalfPlane_max_zero {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {a s₀ : ℝ} {C : ℕ → ℝ} {f : ℂ → A}
    (h : ExpBoundedOnLeftHalfPlane a s₀ C f) : ExpBoundedOnLeftHalfPlane a s₀ (fun j => max (C j) 0) f := fun j w hw =>
  (h j w hw).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)

lemma iteratedFDerivNorm_twistedDerivAlongImag_le {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {U : Set ℂ} (hU : IsOpen U) {f : ℂ → A}
    (hf : ContDiffOn ℝ ∞ f U) {w : ℂ} (hw : w ∈ U) (Y : A →L[ℝ] A) (j : ℕ) :
    iteratedFDerivNorm j (twistedDerivAlongImag Y f) w ≤ iteratedFDerivNorm (j + 1) f w + ‖Y‖ * iteratedFDerivNorm j f w := by
  have e : twistedDerivAlongImag Y f = fun x => derivAlongImag f x + (-Y) (f x) := by
    funext x; simp [twistedDerivAlongImag, sub_eq_add_neg]
  rw [e]
  refine (iteratedFDerivNorm_add_le hU (contDiffOn_fderiv_apply hU hf Complex.I) ((-Y).contDiff.comp_contDiffOn hf) hw j).trans ?_
  refine add_le_add ?_ ?_
  · have := iteratedFDerivNorm_fderiv_apply_le hU hf hw Complex.I j
    rw [Complex.norm_I, one_mul] at this; exact this
  · have := iteratedFDerivNorm_clm_apply_le hU hf hw (-Y) j
    rw [norm_neg] at this; exact this

lemma exp_two_div_three_le_three : Real.exp (2 / 3) ≤ 3 := by
  have := Real.exp_one_lt_d9
  have h2 : Real.exp (2 / 3) ≤ Real.exp 1 := Real.exp_le_exp.2 (by norm_num)
  linarith

lemma iteratedFDerivNorm_le_exp_of_sliceSqNormIntegral_le [Fact LinearDbarInteriorEstimates] (J Y : E →L[ℝ] E) (hJ : IsOrthogonalComplexStructure J) (β ρ : ℂ → E) (Cn : ℝ) (K : ℕ → ℝ) (j : ℕ)
    (hβ : ContDiffOn ℝ ∞ β (leftHalfPlane (1 / 2))) (hρ : ContDiffOn ℝ ∞ ρ (leftHalfPlane (1 / 2)))
    (heq : ∀ w ∈ leftHalfPlane (1 / 2), derivAlongReal β w = J (twistedDerivAlongImag Y β w) + ρ w)
    (hp : ∀ w ∈ leftHalfPlane 0, ‖β (w + Real.pi * Complex.I)‖ = ‖β w‖)
    (hCn : ∀ s ≤ -2, sliceSqNormIntegral β s ≤ Cn * Real.exp (2 * s / 3)) (hCn0 : 0 ≤ Cn)
    (hK : ∀ i, ∀ w ∈ leftHalfPlane (-1), iteratedFDerivNorm i ρ w ≤ K i * Real.exp (1 / 3 * w.re)) (hK0 : ∀ i, 0 ≤ K i) :
    ∃ c, ∀ w : ℂ, w.re ≤ -3 → iteratedFDerivNorm j β w ≤ c * Real.exp (1 / 3 * w.re) := by
  obtain ⟨CL, hCL⟩ := (Fact.out : LinearDbarInteriorEstimates) j (1 / 2) 1 ‖J.comp Y‖ (by norm_num) (by norm_num)
  set vB := volume.real (ball (0 : ℂ) 1)
  have hvB : 0 ≤ vB := measureReal_nonneg
  set Q := 1 + 6 * Cn + 3 * vB * ∑ i ∈ Finset.range (j + 2), K i ^ 2
  have hS : ∀ i ∈ Finset.range (j + 2), K i ^ 2 ≤ ∑ i ∈ Finset.range (j + 2), K i ^ 2 :=
    fun i hi => Finset.single_le_sum (f := fun i => K i ^ 2) (fun _ _ => sq_nonneg _) hi
  have hS0 : 0 ≤ ∑ i ∈ Finset.range (j + 2), K i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hQ1 : 1 ≤ Q := by have := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) hvB) hS0; linarith
  have hQQ : Q ≤ Q ^ 2 := by nlinarith
  refine ⟨CL * Q, fun w hw => ?_⟩
  set r := w.re
  set M := Q * Real.exp (1 / 3 * r)
  have hM0 : 0 ≤ M := mul_nonneg (by linarith) (Real.exp_pos _).le
  have hMsq : M ^ 2 = Q ^ 2 * Real.exp (2 / 3 * r) := by
    rw [mul_pow, exp_sq_eq_exp_two_mul]; ring_nf
  have he : Real.exp (2 * (r + 1) / 3) ≤ 3 * Real.exp (2 / 3 * r) := by
    rw [show 2 * (r + 1) / 3 = 2 / 3 + 2 / 3 * r by ring, Real.exp_add]
    exact mul_le_mul_of_nonneg_right exp_two_div_three_le_three (Real.exp_pos _).le
  have hsub : ball w 1 ⊆ leftHalfPlane (-2) := ball_subset_leftHalfPlane (by linarith)
  have hsub' : ball w 1 ⊆ leftHalfPlane (1 / 2) := hsub.trans (leftHalfPlane_mono (by norm_num))
  have hsub1 : ball w 1 ⊆ leftHalfPlane (-1) := hsub.trans (leftHalfPlane_mono (by norm_num))
  have hZ : IteratedFDerivBoundedOn (j + 1) ‖J.comp Y‖ (fun _ : ℂ => -(J.comp Y)) (ball w 1) := by
    intro i _ x _
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    · simp [iteratedFDeriv_const_of_ne hi.ne']
  have hdb : ∀ z ∈ ball w 1, dbar J β z = (fun _ : ℂ => -(J.comp Y)) z (β z) + ρ z := by
    intro z hz
    simp only [dbar, heq z (hsub' hz), twistedDerivAlongImag, map_sub, ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.comp_apply]
    abel
  have hL2 : IntegrableOn (fun z => ‖β z‖ ^ 2) (ball w 1) ∧ ∫ z in ball w 1, ‖β z‖ ^ 2 ≤ M ^ 2 := by
    obtain ⟨hi, hle⟩ := integral_sq_norm_ball_le_two_mul (s₁ := 0) (M := Cn * Real.exp (2 * (r + 1) / 3))
      (hβ.continuousOn.mono (leftHalfPlane_mono (by norm_num))) hp w (by linarith) fun s hs => by
        refine (hCn s (by linarith [hs.2])).trans ?_
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [hs.2])) hCn0
    refine ⟨hi, hle.trans ?_⟩
    rw [hMsq]
    have h6 : 2 * (Cn * Real.exp (2 * (r + 1) / 3)) ≤ 6 * Cn * Real.exp (2 / 3 * r) := by
      have := mul_le_mul_of_nonneg_left he hCn0; nlinarith
    have h7 : 6 * Cn ≤ Q ^ 2 := by
      have := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) hvB) hS0; nlinarith
    exact h6.trans (mul_le_mul_of_nonneg_right h7 (Real.exp_pos _).le)
  have hsrc : ∀ i ≤ j + 1, IntegrableOn (fun z => iteratedFDerivNorm i ρ z ^ 2) (ball w 1) ∧
      ∫ z in ball w 1, iteratedFDerivNorm i ρ z ^ 2 ≤ M ^ 2 := by
    intro i hi
    obtain ⟨hint, hle⟩ := integrableOn_ball_and_integral_le_of_abs_le (F := fun z => iteratedFDerivNorm i ρ z ^ 2) (z₀ := w)
      (c := K i ^ 2 * Real.exp (2 * (r + 1) / 3))
      (((continuousOn_iteratedFDerivNorm (isOpen_leftHalfPlane _) hρ i).mono hsub').pow 2) fun z hz => by
        rw [abs_of_nonneg (sq_nonneg _)]
        have h1 := hK i z (hsub1 hz)
        have h2 : Real.exp (1 / 3 * z.re) ≤ Real.exp (1 / 3 * (r + 1)) :=
          Real.exp_le_exp.2 (by linarith [re_le_of_mem_ball hz])
        have h3 : iteratedFDerivNorm i ρ z ≤ K i * Real.exp (1 / 3 * (r + 1)) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (hK0 i))
        have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
        refine h4.trans (le_of_eq ?_)
        rw [mul_pow, exp_sq_eq_exp_two_mul]; ring_nf
    refine ⟨hint, hle.trans ?_⟩
    rw [hMsq]
    have hi' : i ∈ Finset.range (j + 2) := Finset.mem_range.2 (by omega)
    have h8 : K i ^ 2 * Real.exp (2 * (r + 1) / 3) * vB ≤ 3 * vB * K i ^ 2 * Real.exp (2 / 3 * r) := by
      have := mul_le_mul_of_nonneg_left he (mul_nonneg (sq_nonneg (K i)) hvB); nlinarith
    have h9 : 3 * vB * K i ^ 2 ≤ Q ^ 2 := by
      have := mul_le_mul_of_nonneg_left (hS i hi') (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) hvB)
      nlinarith
    exact h8.trans (mul_le_mul_of_nonneg_right h9 (Real.exp_pos _).le)
  obtain ⟨hck, -⟩ := hCL E J hJ w β ρ (fun _ => -(J.comp Y)) M (hβ.mono hsub') (hρ.mono hsub')
    contDiffOn_const hZ hdb hL2 hM0 hsrc
  have := hck j le_rfl w (mem_ball_self (by norm_num))
  simp only [iteratedFDerivNorm]
  calc ‖iteratedFDeriv ℝ j β w‖ ≤ CL * M := this
    _ = CL * Q * Real.exp (1 / 3 * r) := by ring

end
end CylinderHigherDerivBounds
end MonopoleEquations
