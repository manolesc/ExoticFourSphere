import MonopoleEquations.RadialAndCylinderGauges.ScaledDerivBigOPartialDerivs
open scoped ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace ScaledIteratedDerivativeBounds
open PlanarFieldEquations

open scoped RealInnerProductSpace
section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

theorem scaledDerivBigONearOrigin_zero_of_contDiffOn_ball {ρ : ℝ} {f : ℂ → A} (hρ : 0 < ρ) (hf : ContDiffOn ℝ ∞ f (ball 0 (2 * ρ))) :
    ScaledDerivBigONearOrigin 0 ρ f := by
  refine ⟨hf.mono fun z hz => hz.1, fun j => ?_⟩
  obtain ⟨M, hM⟩ := exists_iteratedFDerivNorm_le_of_isCompact isOpen_ball hf (isCompact_closedBall 0 ρ)
    (closedBall_subset_ball (by linarith)) j
  refine ⟨ρ ^ j * max M 0, fun z hz hr => ?_⟩
  rw [Real.rpow_zero, mul_one]
  have hz' : z ∈ closedBall (0 : ℂ) ρ := mem_closedBall_zero_iff.2 hr
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hr j) ((hM z hz').trans (le_max_left _ _))
    (norm_nonneg _) (by positivity)

theorem scaledDerivBigONearOrigin_zero_and_one_sub_of_contDiffOn {ρ : ℝ} {f : ℂ → A} (hρ : 0 < ρ) (hf : ContDiffOn ℝ ∞ f (ball 0 (2 * ρ))) :
    ScaledDerivBigONearOrigin 0 ρ f ∧ ScaledDerivBigONearOrigin 1 ρ fun z => f z - f 0 := by
  refine ⟨scaledDerivBigONearOrigin_zero_of_contDiffOn_ball hρ hf, ?_⟩
  have hg : ContDiffOn ℝ ∞ (fun z => f z - f 0) (puncturedDisc (2 * ρ)) :=
    (hf.sub contDiffOn_const).mono fun z hz => hz.1
  have e1 : derivAlongReal (fun z => f z - f 0) = derivAlongReal f := by funext z; simp [derivAlongReal, fderiv_sub_const]
  have e2 : derivAlongImag (fun z => f z - f 0) = derivAlongImag f := by funext z; simp [derivAlongImag, fderiv_sub_const]
  have h1 : ScaledDerivBigONearOrigin (1 - 1) ρ (derivAlongReal (fun z => f z - f 0)) := by
    rw [sub_self, e1]; exact scaledDerivBigONearOrigin_zero_of_contDiffOn_ball hρ (contDiffOn_derivAlongReal isOpen_ball hf)
  have h2 : ScaledDerivBigONearOrigin (1 - 1) ρ (derivAlongImag (fun z => f z - f 0)) := by
    rw [sub_self, e2]; exact scaledDerivBigONearOrigin_zero_of_contDiffOn_ball hρ (contDiffOn_derivAlongImag isOpen_ball hf)
  refine scaledDerivBigONearOrigin_of_norm_le_of_partialDerivs hg ?_ h1 h2
  obtain ⟨M, hM⟩ := exists_iteratedFDerivNorm_le_of_isCompact isOpen_ball hf (isCompact_closedBall 0 ρ)
    (closedBall_subset_ball (by linarith)) 1
  have hdiff : ∀ x ∈ closedBall (0 : ℂ) ρ, DifferentiableAt ℝ f x := fun x hx =>
    (hf.differentiableOn (by simp)).differentiableAt
      (isOpen_ball.mem_nhds (closedBall_subset_ball (by linarith) hx))
  have hfd : ∀ x ∈ closedBall (0 : ℂ) ρ, ‖fderiv ℝ f x‖ ≤ M := fun x hx => by
    have := hM x hx
    simp only [iteratedFDerivNorm] at this
    rwa [norm_iteratedFDeriv_one] at this
  refine ⟨M, fun z hz hr => ?_⟩
  have := (convex_closedBall (0 : ℂ) ρ).norm_image_sub_le_of_norm_fderiv_le hdiff hfd
    (mem_closedBall_self hρ.le) (mem_closedBall_zero_iff.2 hr)
  rw [sub_zero] at this
  rwa [Real.rpow_one]

theorem scaledDerivBigONearOrigin_one_re {ρ : ℝ} (hρ : 0 < ρ) : ScaledDerivBigONearOrigin 1 ρ (fun z : ℂ => z.re) := by
  have := (scaledDerivBigONearOrigin_zero_and_one_sub_of_contDiffOn hρ (Complex.reCLM.contDiff.contDiffOn (s := ball 0 (2 * ρ)))).2
  exact scaledDerivBigONearOrigin_congr this fun z _ => by simp

theorem scaledDerivBigONearOrigin_one_im {ρ : ℝ} (hρ : 0 < ρ) : ScaledDerivBigONearOrigin 1 ρ (fun z : ℂ => z.im) := by
  have := (scaledDerivBigONearOrigin_zero_and_one_sub_of_contDiffOn hρ (Complex.imCLM.contDiff.contDiffOn (s := ball 0 (2 * ρ)))).2
  exact scaledDerivBigONearOrigin_congr this fun z _ => by simp

theorem contDiffOn_norm_rpow_puncturedPlane (b : ℝ) : ContDiffOn ℝ ∞ (fun z : ℂ => ‖z‖ ^ b) puncturedPlane := fun z hz => by
  have hz' : z ≠ 0 := by simpa [puncturedPlane] using hz
  exact ((contDiffAt_norm (𝕜 := ℝ) hz').rpow_const_of_ne (norm_ne_zero_iff.2 hz')).contDiffWithinAt

theorem sq_rpow_eq_rpow_two_mul (x b : ℝ) (hx : 0 ≤ x) : (x ^ 2) ^ b = x ^ (2 * b) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

theorem fderiv_norm_rpow_apply_of_ne_zero (b : ℝ) {z : ℂ} (hz : z ≠ 0) (v : ℂ) :
    fderiv ℝ (fun x : ℂ => ‖x‖ ^ b) z v = b * (‖z‖ ^ (b - 2) * inner ℝ z v) := by
  have hp : ‖z‖ ^ 2 ≠ 0 := by positivity
  have h := (hasStrictFDerivAt_norm_sq z).hasFDerivAt.rpow_const (p := b / 2) (Or.inl hp)
  have e : (fun x : ℂ => (‖x‖ ^ 2) ^ (b / 2)) = fun x => ‖x‖ ^ b := by
    funext x; rw [sq_rpow_eq_rpow_two_mul _ _ (norm_nonneg _)]; ring_nf
  rw [e] at h
  rw [h.fderiv, sq_rpow_eq_rpow_two_mul _ _ (norm_nonneg _)]
  simp only [ContinuousLinearMap.smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul]
  ring_nf

theorem derivAlongReal_norm_rpow (b : ℝ) {z : ℂ} (hz : z ≠ 0) :
    derivAlongReal (fun x : ℂ => ‖x‖ ^ b) z = b * (‖z‖ ^ (b - 2) * z.re) := by
  rw [derivAlongReal, fderiv_norm_rpow_apply_of_ne_zero b hz]; simp [Complex.inner]

theorem derivAlongImag_norm_rpow (b : ℝ) {z : ℂ} (hz : z ≠ 0) :
    derivAlongImag (fun x : ℂ => ‖x‖ ^ b) z = b * (‖z‖ ^ (b - 2) * z.im) := by
  rw [derivAlongImag, fderiv_norm_rpow_apply_of_ne_zero b hz]; simp [Complex.inner]

theorem scaledIteratedFDerivBigO_norm_rpow {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) :
    ∀ b : ℝ, ∀ i ≤ n, ScaledIteratedFDerivBigO b ρ i (fun z : ℂ => ‖z‖ ^ b) := by
  induction n with
  | zero =>
    intro b i hi
    obtain rfl : i = 0 := by omega
    refine scaledIteratedFDerivBigO_zero_iff.2 ⟨1, fun z hz hr => ?_⟩
    rw [one_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  | succ n ih =>
    intro b i hi
    rcases Nat.lt_or_ge i (n + 1) with h | h
    · exact ih b i (by omega)
    obtain rfl : i = n + 1 := by omega
    have hs : ContDiffOn ℝ ∞ (fun z : ℂ => ‖z‖ ^ b) (puncturedDisc (2 * ρ)) :=
      (contDiffOn_norm_rpow_puncturedPlane b).mono fun z hz => hz.2
    have hs2 : ContDiffOn ℝ ∞ (fun z : ℂ => ‖z‖ ^ (b - 2)) (puncturedDisc (2 * ρ)) :=
      (contDiffOn_norm_rpow_puncturedPlane _).mono fun z hz => hz.2
    have hre := scaledDerivBigONearOrigin_one_re hρ
    have him := scaledDerivBigONearOrigin_one_im hρ
    have hB := scaledIteratedFDerivBigO_bilinear_apply (b • ContinuousLinearMap.mul ℝ ℝ) hs2 hre.1 (fun i hi => ih (b - 2) i hi)
      (fun i _ => hre.2 i)
    have hB' := scaledIteratedFDerivBigO_bilinear_apply (b • ContinuousLinearMap.mul ℝ ℝ) hs2 him.1 (fun i hi => ih (b - 2) i hi)
      (fun i _ => him.2 i)
    rw [show b - 2 + 1 = b - 1 by ring] at hB hB'
    refine scaledIteratedFDerivBigO_succ_of_derivAlongReal_derivAlongImag hs (scaledIteratedFDerivBigO_congr (fun z hz => ?_) hB) (scaledIteratedFDerivBigO_congr (fun z hz => ?_) hB')
    · rw [derivAlongReal_norm_rpow b hz.2]; simp
    · rw [derivAlongImag_norm_rpow b hz.2]; simp

theorem scaledDerivBigONearOrigin_norm_rpow {ρ : ℝ} (hρ : 0 < ρ) (b : ℝ) : ScaledDerivBigONearOrigin b ρ (fun z : ℂ => ‖z‖ ^ b) :=
  ⟨(contDiffOn_norm_rpow_puncturedPlane b).mono fun z hz => hz.2, fun j => scaledIteratedFDerivBigO_norm_rpow hρ j b j le_rfl⟩

end
end ScaledIteratedDerivativeBounds
end MonopoleEquations
