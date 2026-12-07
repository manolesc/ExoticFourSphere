import MonopoleEquations.BubblingCompactness.ParallelTransportNormBounds
open scoped ContDiff Topology Quaternion
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace RayVelocityDifferenceBounds
variable {r s : ℕ}

section
variable {Z W : Type} [PseudoMetricSpace Z] [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem norm_iteratedFDeriv_zero_sub_eq {g h : RealFourSpace → W} (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) (p : RealFourSpace) :
    ‖iteratedFDeriv ℝ 0 g p - iteratedFDeriv ℝ 0 h p‖ = ‖g p - h p‖ := by
  rw [← iteratedFDeriv_sub_apply (hg.of_le (by exact_mod_cast le_top)).contDiffAt
    (hh.of_le (by exact_mod_cast le_top)).contDiffAt, norm_iteratedFDeriv_zero]
  rfl

theorem norm_iteratedFDeriv_one_sub_eq {g h : RealFourSpace → W} (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) (p : RealFourSpace) :
    ‖iteratedFDeriv ℝ 1 g p - iteratedFDeriv ℝ 1 h p‖ = ‖fderiv ℝ g p - fderiv ℝ h p‖ := by
  rw [← iteratedFDeriv_sub_apply (hg.of_le (by exact_mod_cast le_top)).contDiffAt
    (hh.of_le (by exact_mod_cast le_top)).contDiffAt, ← norm_iteratedFDeriv_fderiv (n := 0),
    norm_iteratedFDeriv_zero]
  congr 1
  exact fderiv_sub ((hg.differentiable (by simp)) p) ((hh.differentiable (by simp)) p)

theorem exists_norm_le_and_norm_sub_le_on_closedBall {D : Set Z} {f : Z → RealFourSpace → W} (hD : Bornology.IsBounded D)
    (hf : ∀ ζ ∈ D, ContDiff ℝ ∞ (f ζ)) (hL : IteratedFDerivTwoDistBoundedOnCompacts D univ f) (ρ : ℝ) :
    ∃ M K, 0 ≤ M ∧ 0 ≤ K ∧ ∀ ζ ∈ D, ∀ ζ' ∈ D, ∀ p ∈ closedBall (0 : RealFourSpace) ρ, ∀ p' ∈ closedBall (0 : RealFourSpace) ρ,
      ‖f ζ p‖ ≤ M ∧ ‖f ζ p - f ζ' p'‖ ≤ K * (dist ζ ζ' + ‖p - p'‖) := by
  rcases D.eq_empty_or_nonempty with rfl | ⟨ζ0, h0⟩
  · exact ⟨0, 0, le_rfl, le_rfl, by simp⟩
  obtain ⟨C, hC⟩ := hL (closedBall 0 ρ) (subset_univ _) (isCompact_closedBall 0 ρ)
  obtain ⟨B, hB⟩ := hD.subset_closedBall ζ0
  have hc0 : Continuous (f ζ0) := (hf ζ0 h0).continuous
  have hc1 : Continuous (fderiv ℝ (f ζ0)) := (hf ζ0 h0).continuous_fderiv (by simp)
  obtain ⟨M0, hM0⟩ := (isCompact_closedBall (0 : RealFourSpace) ρ).exists_bound_of_continuousOn hc0.continuousOn
  obtain ⟨M1, hM1⟩ := (isCompact_closedBall (0 : RealFourSpace) ρ).exists_bound_of_continuousOn
    hc1.continuousOn
  have hdB : ∀ ζ ∈ D, dist ζ ζ0 ≤ |B| := fun ζ hζ => (mem_closedBall.mp (hB hζ)).trans (le_abs_self _)
  have hv : ∀ ζ ∈ D, ∀ ζ' ∈ D, ∀ p ∈ closedBall (0 : RealFourSpace) ρ, ‖f ζ p - f ζ' p‖ ≤ |C| * dist ζ ζ' :=
    fun ζ hζ ζ' hζ' p hp => by
      have h := hC ζ hζ ζ' hζ' p hp 0 (by norm_num)
      rw [norm_iteratedFDeriv_zero_sub_eq (hf ζ hζ) (hf ζ' hζ')] at h
      exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) dist_nonneg)
  have hd : ∀ ζ ∈ D, ∀ p ∈ closedBall (0 : RealFourSpace) ρ, ‖fderiv ℝ (f ζ) p‖ ≤ |M1| + |C| * |B| :=
    fun ζ hζ p hp => by
      have h := hC ζ hζ ζ0 h0 p hp 1 (by norm_num)
      rw [norm_iteratedFDeriv_one_sub_eq (hf ζ hζ) (hf ζ0 h0)] at h
      have e : fderiv ℝ (f ζ) p = fderiv ℝ (f ζ0) p + (fderiv ℝ (f ζ) p - fderiv ℝ (f ζ0) p) := by abel
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add ((hM1 p hp).trans (le_abs_self _)) ?_)
      refine h.trans ?_
      exact (mul_le_mul_of_nonneg_right (le_abs_self _) dist_nonneg).trans
        (mul_le_mul_of_nonneg_left (hdB ζ hζ) (abs_nonneg _))
  refine ⟨|M0| + |C| * |B|, |C| + (|M1| + |C| * |B|), by positivity, by positivity, ?_⟩
  intro ζ hζ ζ' hζ' p hp p' hp'
  constructor
  · have e : f ζ p = f ζ0 p + (f ζ p - f ζ0 p) := by abel
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ((hM0 p hp).trans (le_abs_self _)) ?_)
    exact (hv ζ hζ ζ0 h0 p hp).trans (mul_le_mul_of_nonneg_left (hdB ζ hζ) (abs_nonneg _))
  · have h2 : ‖f ζ' p - f ζ' p'‖ ≤ (|M1| + |C| * |B|) * ‖p - p'‖ :=
      Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun x _ => ((hf ζ' hζ').differentiable (by simp)) x) (fun x hx => hd ζ' hζ' x hx)
        (convex_closedBall 0 ρ) hp' hp
    have e : f ζ p - f ζ' p' = (f ζ p - f ζ' p) + (f ζ' p - f ζ' p') := by abel
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add (hv ζ hζ ζ' hζ' p hp) h2).trans ?_)
    have : 0 ≤ |M1| + |C| * |B| := by positivity
    nlinarith [dist_nonneg (x := ζ) (y := ζ'), norm_nonneg (p - p'), abs_nonneg C]
end

theorem exists_norm_sub_le_mul_on_sphere_of_isClutchingMap {g : RealFourSpace → GaugeAmbientAlgebra r s} (hg : IsClutchingMap g) (ρ : ℝ) (hρ : 0 ≤ ρ) : ∃ M, 0 ≤ M ∧
    ∀ Y ∈ closedBall (0 : RealFourSpace) ρ, ∀ θ ∈ sphere (0 : RealFourSpace) 1, ∀ θ' ∈ sphere (0 : RealFourSpace) 1, ‖θ - θ'‖ < 1 / 2 →
      ‖g (Y + (2 * ρ + 2) • θ) - g (Y + (2 * ρ + 2) • θ')‖ ≤ M * ‖θ - θ'‖ := by
  set S : Set RealFourSpace := closedBall 0 (3 * ρ + 2) ∩ {p | 1 ≤ ‖p‖}
  have hS : IsCompact S := (isCompact_closedBall 0 _).inter_right (isClosed_le continuous_const continuous_norm)
  have hS0 : S ⊆ {0}ᶜ := fun p hp h0 => by
    have := hp.2; simp only [mem_setOf_eq] at this; rw [mem_singleton_iff.mp h0, norm_zero] at this
    linarith
  have hc : ContinuousOn (fderiv ℝ g) {0}ᶜ :=
    hg.1.continuousOn_fderiv_of_isOpen isOpen_compl_singleton (by simp)
  obtain ⟨M0, hM0⟩ := hS.exists_bound_of_continuousOn (hc.mono hS0)
  refine ⟨|M0| * (2 * ρ + 2), by positivity, ?_⟩
  intro Y hY θ hθ θ' hθ' hδ
  rw [mem_closedBall, dist_zero_right] at hY
  rw [mem_sphere, dist_zero_right] at hθ hθ'
  set p := Y + (2 * ρ + 2) • θ
  set p' := Y + (2 * ρ + 2) • θ'
  have hseg : segment ℝ p p' ⊆ S := by
    rintro z ⟨a, b, ha, hb, hab, rfl⟩
    have ea : a = 1 - b := by linarith
    subst ea
    have e : (1 - b) • p + b • p' = Y + (2 * ρ + 2) • (θ + b • (θ' - θ)) := by
      simp only [p, p']; module
    rw [e]
    have hb1 : b ≤ 1 := by linarith
    have hw1 : 1 / 2 ≤ ‖θ + b • (θ' - θ)‖ := by
      have h1 := norm_sub_le (θ + b • (θ' - θ)) (b • (θ' - θ))
      rw [add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb, norm_sub_rev] at h1
      nlinarith [norm_nonneg (θ - θ')]
    have hw2 : ‖θ + b • (θ' - θ)‖ ≤ 1 := by
      have e2 : θ + b • (θ' - θ) = (1 - b) • θ + b • θ' := by module
      rw [e2]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith),
        abs_of_nonneg hb, hθ, hθ']
      linarith
    have hn := norm_smul (2 * ρ + 2) (θ + b • (θ' - θ))
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)] at hn
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall, dist_zero_right]
      refine (norm_add_le _ _).trans ?_
      rw [hn]; nlinarith
    · show 1 ≤ ‖Y + (2 * ρ + 2) • (θ + b • (θ' - θ))‖
      have := norm_sub_norm_le ((2 * ρ + 2) • (θ + b • (θ' - θ))) (-Y)
      have e3 : (2 * ρ + 2) • (θ + b • (θ' - θ)) - -Y = Y + (2 * ρ + 2) • (θ + b • (θ' - θ)) := by abel
      rw [e3, norm_neg] at this
      rw [hn] at this; nlinarith
  have hdiff : ∀ z ∈ segment ℝ p p', DifferentiableAt ℝ g z := fun z hz =>
    (hg.1.differentiableOn (by simp)).differentiableAt
      (isOpen_compl_singleton.mem_nhds (hS0 (hseg hz)))
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le hdiff
    (fun z hz => (hM0 z (hseg hz)).trans (le_abs_self _)) (convex_segment p p')
    (right_mem_segment ℝ p p') (left_mem_segment ℝ p p')
  have e : p - p' = (2 * ρ + 2) • (θ - θ') := by simp only [p, p']; module
  rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ 2 * ρ + 2 by linarith)] at h
  simpa [mul_assoc] using h

end RayVelocityDifferenceBounds
end MonopoleEquations
