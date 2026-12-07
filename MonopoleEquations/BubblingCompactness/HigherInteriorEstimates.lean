import MonopoleEquations.BubblingCompactness.UnitBallJetBoundInduction
open scoped ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace JetBoundInduction

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem le_mul_pow_of_pow_mul_le {p J C t q : ℝ} (k : ℕ) (hp : 0 < p) (h : p ^ (2 * k + 4) * J ≤ C * (p * t) ^ 4)
    (hq : p⁻¹ ≤ q) (hC : 0 ≤ C) : J ≤ C * t ^ 4 * q ^ (2 * k) := by
  have h1 : p ^ 4 * (p ^ (2 * k) * J) ≤ p ^ 4 * (C * t ^ 4) := by
    calc p ^ 4 * (p ^ (2 * k) * J) = p ^ (2 * k + 4) * J := by ring
      _ ≤ C * (p * t) ^ 4 := h
      _ = p ^ 4 * (C * t ^ 4) := by ring
  have h2 := le_of_mul_le_mul_left h1 (by positivity)
  have hpi : 0 ≤ p⁻¹ := inv_nonneg.2 hp.le
  calc J = (p⁻¹) ^ (2 * k) * (p ^ (2 * k) * J) := by
        rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hp.ne', one_pow, one_mul]
    _ ≤ (p⁻¹) ^ (2 * k) * (C * t ^ 4) := mul_le_mul_of_nonneg_left h2 (pow_nonneg hpi _)
    _ ≤ q ^ (2 * k) * (C * t ^ 4) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hpi hq _) (mul_nonneg hC (by positivity))
    _ = C * t ^ 4 * q ^ (2 * k) := by ring

theorem jetNormSq_le_of_unitBallJetBound (P : QuaternionicRepresentation r s V) (τ : GaugeFactor r s → ℝ) (hP : P.IsQuaternionicUnitary) (hRes : RescalingProperties) (K : ℝ)
    (k : ℕ) (C : ℝ) (hC : 1 ≤ C) (hcl : UnitBallJetBound P τ K k C) (D : LocalConfiguration r s V) (x : RealFourSpace) (ρ t : ℝ)
    (hD : D.IsSmooth) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hU : ball x ρ ⊆ D.domain) (hFr : FrameBoundedOn D.frame (ball x ρ) 1 K)
    (hBg : D.BackgroundJetBoundOn P τ (k + 3) (ball x ρ) t) (h0 : ∀ y ∈ ball x ρ, D.jetNormSq P 0 y ≤ t ^ 4)
    (ht : 0 < t) : D.jetNormSq P k x ≤ C * t ^ 4 * (t + 1 / ρ) ^ (2 * k) := by
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = min ρ t⁻¹ := ⟨_, rfl⟩
  have hp0 : 0 < p := by rw [hp]; exact lt_min hρ (inv_pos.2 ht)
  have hpρ : p ≤ ρ := by rw [hp]; exact min_le_left _ _
  have hpt : p ≤ t⁻¹ := by rw [hp]; exact min_le_right _ _
  have hp1 : p ≤ 1 := hpρ.trans hρ1
  have hpinv : p⁻¹ ≤ t + 1 / ρ := by
    rcases min_choice ρ t⁻¹ with h | h <;> rw [hp, h]
    · rw [one_div]; linarith
    · rw [inv_inv]; have : 0 ≤ 1 / ρ := by positivity
      linarith
  obtain ⟨hrescale, hBgR, _, hjet, -, -, -, -, hFrR, -, -⟩ := hRes r s V P τ hP D x p hp0
  have hmaps : ∀ y ∈ ball (0 : RealFourSpace) 1, x + p • y ∈ ball x ρ := by
    intro y hy
    rw [mem_ball_zero_iff] at hy
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hp0.le]
    calc p * ‖y‖ < p * 1 := mul_lt_mul_of_pos_left hy hp0
      _ ≤ ρ := by rw [mul_one]; exact hpρ
  have ht' : 0 < p * t := mul_pos hp0 ht
  have ht'1 : p * t ≤ 1 := by
    calc p * t ≤ t⁻¹ * t := mul_le_mul_of_nonneg_right hpt ht.le
      _ = 1 := inv_mul_cancel₀ ht.ne'
  have hU' : ball 0 1 ⊆ (D.rescale x p).domain := fun y hy => hU (hmaps y hy)
  have hFr' : FrameBoundedOn (D.rescale x p).frame (ball 0 1) 1 K :=
    frameBoundedOn_mono (hFrR (ball x ρ) 1 K hp1 hFr) fun y hy => hmaps y hy
  have hBg' : (D.rescale x p).BackgroundJetBoundOn P τ (k + 3) (ball 0 1) (p * t) := by
    intro y hy
    refine ⟨(hBgR (k + 3) y t).2 (hBg _ (hmaps y hy)).1, ?_⟩
    show ‖p • D.spinor (x + p • y)‖ ≤ p * t
    rw [norm_smul, Real.norm_of_nonneg hp0.le]
    exact mul_le_mul_of_nonneg_left (hBg _ (hmaps y hy)).2 hp0.le
  have h0' : ∀ y ∈ ball (0 : RealFourSpace) 1, (D.rescale x p).jetNormSq P 0 y ≤ (p * t) ^ 4 := by
    intro y hy
    rw [hjet 0 y]
    calc p ^ (2 * 0 + 4) * D.jetNormSq P 0 (x + p • y) ≤ p ^ (2 * 0 + 4) * t ^ 4 :=
          mul_le_mul_of_nonneg_left (h0 _ (hmaps y hy)) (by positivity)
      _ = (p * t) ^ 4 := by ring
  have key := hcl (D.rescale x p) (p * t) (hrescale hD) ht' ht'1 hU' hFr' hBg' h0' k le_rfl 0
    (mem_ball_self (by positivity))
  rw [hjet k 0, smul_zero, add_zero] at key
  exact le_mul_pow_of_pow_mul_le k hp0 key hpinv (by linarith)

end JetBoundInduction

theorem higherInteriorEstimates [Fact GradientInteriorEstimate] [Fact JetNormSqSecondDerivLowerBound] [Fact RescalingProperties] : HigherInteriorEstimates := by
  intro r s V _ _ _ P τ hP K k
  obtain ⟨C, hC, hcl⟩ := JetBoundInduction.exists_unitBallJetBound P τ hP (Fact.out : GradientInteriorEstimate)
    (Fact.out : JetNormSqSecondDerivLowerBound) K k
  refine ⟨C, by linarith, ?_⟩
  intro D x ρ t hD hρ hρ1 hU hFr hBg h0
  have ht0 : 0 ≤ t := (hBg x (mem_ball_self hρ)).1.nonneg
  have hmain : ∀ ε : ℝ, ε ∈ Ioi (0 : ℝ) →
      D.jetNormSq P k x ≤ C * (t + ε) ^ 4 * ((t + ε) + 1 / ρ) ^ (2 * k) := by
    intro ε hε
    have hε' : 0 < ε := hε
    exact JetBoundInduction.jetNormSq_le_of_unitBallJetBound P τ hP (Fact.out : RescalingProperties) K k C hC hcl D x ρ (t + ε) hD hρ hρ1
      hU hFr (fun y hy => ⟨JetBoundInduction.backgroundJetBound_mono_scale (hBg y hy).1 (by linarith),
        (hBg y hy).2.trans (by linarith)⟩)
      (fun y hy => (h0 y hy).trans (pow_le_pow_left₀ ht0 (by linarith) 4)) (by linarith)
  have hc : ContinuousAt (fun ε : ℝ => C * (t + ε) ^ 4 * ((t + ε) + 1 / ρ) ^ (2 * k)) 0 := by
    fun_prop
  have hlim := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have := ge_of_tendsto hlim (eventually_nhdsWithin_of_forall hmain)
  simpa only [add_zero] using this

instance instFactHigherInteriorEstimates [Fact GradientInteriorEstimate] [Fact JetNormSqSecondDerivLowerBound]
    [Fact RescalingProperties] : Fact HigherInteriorEstimates := ⟨higherInteriorEstimates⟩

end MonopoleEquations
