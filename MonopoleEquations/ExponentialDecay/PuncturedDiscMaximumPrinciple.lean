import MonopoleEquations.ExponentialDecay.PuncturedPlaneBarrierBounds
open scoped ContDiff Topology
open Filter Metric
noncomputable section
namespace MonopoleEquations
namespace PuncturedPlaneBarrier
open PlanarFieldEquations

theorem isOpen_puncturedPlane_inter_ball (R : ℝ) : IsOpen (puncturedPlane ∩ ball (0 : ℂ) (R + 1)) :=
  (isOpen_compl_singleton : IsOpen ({0}ᶜ : Set ℂ)).inter isOpen_ball

theorem mem_puncturedPlane_inter_ball {R : ℝ} {x : ℂ} (hx : x ≠ 0) (h : ‖x‖ ≤ R) : x ∈ puncturedPlane ∩ ball (0 : ℂ) (R + 1) :=
  ⟨hx, by simp only [mem_ball, dist_zero_right]; linarith⟩

theorem apply_le_max_add_mul_add_logBarrier {Λ R : ℝ} (hΛ : 0 < Λ) (hR : 0 < R) {N f : ℂ → ℝ} {M B K : ℝ} (hK : 0 ≤ K)
    (hN : ContDiffOn ℝ 1 N (puncturedPlane ∩ ball 0 (R + 1))) (hf : ContDiffOn ℝ 2 f (puncturedPlane ∩ ball 0 (R + 1)))
    (hNb : ∀ z ∈ puncturedPlane ∩ ball 0 (R + 1), 1 ≤ Λ * N z ∧ |derivAlongReal N z| + |derivAlongImag N z| ≤ Λ * ‖z‖)
    (hS : ∃ S, ∀ z ∈ puncturedPlane, ‖z‖ ≤ R → f z ≤ S) (hB : ∀ z : ℂ, ‖z‖ = R → f z ≤ B)
    (hsub : ∀ z ∈ puncturedPlane, ‖z‖ < R → M < f z → -K ≤ divWeightedGrad N f z)
    {z0 : ℂ} (hz0 : z0 ≠ 0) (hz0R : ‖z0‖ ≤ R) {d : ℝ} (hd : 0 < d) :
    f z0 ≤ max M B + Real.exp (Λ * (Λ * R + 1) * R) ^ 2 / (Λ * (Λ * R + 1)) * K +
      d * ((2 * Λ + 1) * Real.exp (Λ * (Λ * R + 1) * R) ^ 2 / (Λ * (Λ * R + 1)) +
        Real.log (R ^ 2) - logBarrier z0) := by
  obtain ⟨S, hS⟩ := hS
  have hl0 : 0 < Λ * (Λ * R + 1) := by positivity
  obtain ⟨l, hl⟩ : ∃ l, l = Λ * (Λ * R + 1) := ⟨_, rfl⟩
  have hE0 : 0 < Real.exp (Λ * (Λ * R + 1) * R) := Real.exp_pos _
  obtain ⟨c, hcdef⟩ : ∃ c, c = (K + d * (2 * Λ + 1)) * Real.exp (Λ * (Λ * R + 1) * R) / (Λ * (Λ * R + 1)) :=
    ⟨_, rfl⟩
  have hc : 0 ≤ c := by rw [hcdef]; positivity
  rw [← hl] at hl0 ⊢
  rw [← hl] at hE0 hcdef
  have hlow := fun (n a b : ℝ) (z : ℂ) (h1 : z ≠ 0) (h2 : ‖z‖ ≤ R) (h3 : 1 ≤ Λ * n)
      (h4 : |a| + |b| ≤ Λ * ‖z‖) => add_le_barrier_drift_terms Λ R d K n a b z hΛ hR hd hK h1 h2 h3 h4
  rw [← hl] at hlow
  simp only [← hcdef] at hlow
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (l * R) := ⟨_, rfl⟩
  rw [← hE] at hE0 hcdef ⊢
  let F : ℂ → ℝ := fun x => f x + combinedBarrier c d l x
  have hbound : ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ R → F x ≤ S + c * E + d * logBarrier x := by
    intro x h1 h2
    have e1 := hS x h1 h2
    have e2 := mul_le_mul_of_nonneg_left (inv_exp_le_expBarrier_le_exp hl0 h2).2 hc
    rw [← hE] at e2
    simp only [F, combinedBarrier]
    linarith
  obtain ⟨T, hT⟩ : ∃ T, T = (|S + c * E - F z0| + 1) / (2 * d) := ⟨_, rfl⟩
  have hr : ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ Real.exp (-T) → logBarrier x ≤ -(2 * T) := by
    intro x h1 h2
    have e1 : Real.log ‖x‖ ≤ -T := by
      have := Real.log_le_log (norm_pos_iff.2 h1) h2
      rwa [Real.log_exp] at this
    rw [logBarrier, normSq_eq, Real.log_pow]
    push_cast
    linarith
  have hsmall : ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ Real.exp (-T) → ‖x‖ ≤ R → F x < F z0 := by
    intro x h1 h2 h3
    have e1 := hbound x h1 h3
    have e2 := mul_le_mul_of_nonneg_left (hr x h1 h2) hd.le
    have e3 : d * -(2 * T) = -(|S + c * E - F z0| + 1) := by
      rw [hT]; field_simp
    have e4 := le_abs_self (S + c * E - F z0)
    linarith
  obtain ⟨r0, hr0⟩ : ∃ r0, r0 = min (Real.exp (-T)) ‖z0‖ := ⟨_, rfl⟩
  have hr0p : 0 < r0 := by rw [hr0]; exact lt_min (Real.exp_pos _) (norm_pos_iff.2 hz0)
  have hr01 : r0 ≤ Real.exp (-T) := by rw [hr0]; exact min_le_left _ _
  have hr02 : r0 ≤ ‖z0‖ := by rw [hr0]; exact min_le_right _ _
  let A : Set ℂ := closedBall 0 R \ ball 0 r0
  have hAc : IsCompact A := (isCompact_closedBall 0 R).diff isOpen_ball
  have hA : ∀ x ∈ A, x ≠ 0 ∧ ‖x‖ ≤ R := by
    intro x hx
    have e1 : ‖x‖ ≤ R := by simpa using hx.1
    have e2 : r0 ≤ ‖x‖ := by simpa using hx.2
    exact ⟨norm_pos_iff.1 (by linarith), e1⟩
  have hz0A : z0 ∈ A := ⟨by simpa using hz0R, by simpa using hr02⟩
  have hFc : ContinuousOn F A := by
    intro x hx
    obtain ⟨h1, h2⟩ := hA x hx
    have e1 : ContinuousAt f x :=
      (hf.contDiffAt ((isOpen_puncturedPlane_inter_ball R).mem_nhds (mem_puncturedPlane_inter_ball h1 h2))).continuousAt
    have e2 : ContinuousAt (combinedBarrier c d l) x := (hasFDerivAt_combinedBarrier c d l h1).continuousAt
    exact (e1.add e2).continuousWithinAt
  obtain ⟨z1, hz1A, hmax⟩ := hAc.exists_isMaxOn ⟨z0, hz0A⟩ hFc
  obtain ⟨hz1, hz1R⟩ := hA z1 hz1A
  have hge : F z0 ≤ F z1 := hmax hz0A
  have hglob : ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ R → F x ≤ F z1 := by
    intro x h1 h2
    by_cases h3 : ‖x‖ < r0
    · exact (hsmall x h1 (by linarith) h2).le.trans hge
    · exact hmax (show x ∈ A from ⟨by simpa using h2, by simpa using h3⟩)
  have hf1 : f z1 ≤ max M B := by
    rcases hz1R.lt_or_eq with h | h
    · by_contra hcon
      have hMf : M < f z1 := lt_of_le_of_lt (le_max_left _ _) (not_le.1 hcon)
      have hUn : puncturedPlane ∩ ball (0 : ℂ) R ∈ 𝓝 z1 :=
        ((isOpen_compl_singleton : IsOpen ({0}ᶜ : Set ℂ)).inter isOpen_ball).mem_nhds
          ⟨hz1, by simpa using h⟩
      have hloc : IsLocalMax F z1 := by
        filter_upwards [hUn] with x hx
        exact hglob x hx.1 (by have := hx.2; simp only [mem_ball, dist_zero_right] at this; exact this.le)
      have hzU := mem_puncturedPlane_inter_ball hz1 hz1R
      have hNz := hNb z1 hzU
      have hNp : 0 < N z1 := by
        by_contra hn
        have := mul_nonpos_of_nonneg_of_nonpos hΛ.le (not_lt.1 hn)
        linarith [hNz.1]
      have hi := divWeightedGrad_add_le_zero_of_isLocalMax N f c d l z1 hz1
        ((hN.contDiffAt ((isOpen_puncturedPlane_inter_ball R).mem_nhds hzU)).differentiableAt (by norm_num))
        (hf.contDiffAt ((isOpen_puncturedPlane_inter_ball R).mem_nhds hzU)) hloc hNp
      have h2 := hlow (N z1) (derivAlongReal N z1) (derivAlongImag N z1) z1 hz1 hz1R hNz.1 hNz.2
      have h3 := hsub z1 hz1 h hMf
      linarith
    · exact (hB z1 h).trans (le_max_right _ _)
  have w0 : 0 ≤ c * expBarrier l z0 := mul_nonneg hc (Real.exp_pos _).le
  have w1 := mul_le_mul_of_nonneg_left (inv_exp_le_expBarrier_le_exp hl0 hz1R).2 hc
  rw [← hE] at w1
  have b1 : logBarrier z1 ≤ Real.log (R ^ 2) := by
    rw [logBarrier]
    refine Real.log_le_log (normSq_pos hz1) ?_
    rw [normSq_eq]
    exact pow_le_pow_left₀ (norm_nonneg _) hz1R 2
  have b2 := mul_le_mul_of_nonneg_left b1 hd.le
  have hF : f z0 + (c * expBarrier l z0 + d * logBarrier z0) ≤ f z1 + (c * expBarrier l z1 + d * logBarrier z1) := hge
  have hcE : c * E = E ^ 2 / l * K + d * ((2 * Λ + 1) * E ^ 2 / l) := by
    rw [hcdef]; field_simp
  nlinarith

theorem apply_le_max_add_mul {Λ R : ℝ} (hΛ : 0 < Λ) (hR : 0 < R) {N f : ℂ → ℝ} {M B K : ℝ} (hK : 0 ≤ K)
    (hN : ContDiffOn ℝ 1 N (puncturedPlane ∩ ball 0 (R + 1))) (hf : ContDiffOn ℝ 2 f (puncturedPlane ∩ ball 0 (R + 1)))
    (hNb : ∀ z ∈ puncturedPlane ∩ ball 0 (R + 1), 1 ≤ Λ * N z ∧ |derivAlongReal N z| + |derivAlongImag N z| ≤ Λ * ‖z‖)
    (hS : ∃ S, ∀ z ∈ puncturedPlane, ‖z‖ ≤ R → f z ≤ S) (hB : ∀ z : ℂ, ‖z‖ = R → f z ≤ B)
    (hsub : ∀ z ∈ puncturedPlane, ‖z‖ < R → M < f z → -K ≤ divWeightedGrad N f z)
    {z0 : ℂ} (hz0 : z0 ≠ 0) (hz0R : ‖z0‖ ≤ R) :
    f z0 ≤ max M B + Real.exp (Λ * (Λ * R + 1) * R) ^ 2 / (Λ * (Λ * R + 1)) * K := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨D, hD⟩ : ∃ D, D = (2 * Λ + 1) * Real.exp (Λ * (Λ * R + 1) * R) ^ 2 / (Λ * (Λ * R + 1)) +
      Real.log (R ^ 2) - logBarrier z0 := ⟨_, rfl⟩
  have hp : 0 < |D| + 1 := by positivity
  have h := apply_le_max_add_mul_add_logBarrier hΛ hR hK hN hf hNb hS hB hsub hz0 hz0R (d := ε / (|D| + 1)) (by positivity)
  rw [← hD] at h
  have e : ε / (|D| + 1) * D ≤ ε := by
    have e1 : D ≤ |D| + 1 := by linarith [le_abs_self D]
    have e2 := mul_le_mul_of_nonneg_left e1 (by positivity : 0 ≤ ε / (|D| + 1))
    have e3 : ε / (|D| + 1) * (|D| + 1) = ε := by field_simp
    linarith
  linarith
end PuncturedPlaneBarrier

open PlanarFieldEquations PuncturedPlaneBarrier in
theorem puncturedDiscMaximumPrinciple : PuncturedDiscMaximumPrinciple := by
  intro Λ R hR
  rcases le_or_gt Λ 0 with hΛ | hΛ
  · refine ⟨0, le_rfl, ?_⟩
    intro N f M B K _ _ _ hNb
    exfalso
    have hz : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
    have hn : ‖(R : ℂ)‖ = R := by simp [abs_of_pos hR]
    obtain ⟨h1, h2⟩ := hNb (R : ℂ) (mem_puncturedPlane_inter_ball hz hn.le)
    rw [hn] at h2
    have h3 : 0 ≤ Λ * R := le_trans (by positivity) h2
    have h4 : Λ = 0 := by
      by_contra hne
      have : Λ < 0 := lt_of_le_of_ne hΛ hne
      nlinarith
    rw [h4] at h1
    linarith
  · refine ⟨Real.exp (Λ * (Λ * R + 1) * R) ^ 2 / (Λ * (Λ * R + 1)), by positivity, ?_⟩
    intro N f M B K hK hN hf hNb hS hB hsub z hz hzR
    exact apply_le_max_add_mul hΛ hR hK hN hf hNb hS hB hsub hz hzR

instance instFactPuncturedDiscMaximumPrinciple : Fact PuncturedDiscMaximumPrinciple := ⟨puncturedDiscMaximumPrinciple⟩
end MonopoleEquations
