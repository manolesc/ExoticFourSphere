import MonopoleEquations.BubblingCompactness.SmallEnergyDyadicBallBoundInduction
open scoped ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace RescaledJetBoundInduction

theorem le_of_smallEnergyDyadicBallBound (K : ℝ) (C : ℕ → ℝ → ℝ) (k : ℕ) (M : ℝ) (hM : 1 ≤ M)
    (hcl : SmallEnergyDyadicBallBound K C k k M) (e : Frame) (j : ℕ → RealFourSpace → ℝ) (x : RealFourSpace) (ρ t : ℝ) (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (hFr : FrameBoundedOn e (ball x ρ) 1 K) (hB : JetDensityInequalities C k e (ball x ρ) t j)
    (h0 : ∀ y ∈ ball x ρ, j 0 y ≤ t ^ 4) (ht : 0 < t) :
    j k x ≤ M * t ^ 4 * (t + 1 / ρ) ^ (2 * k) := by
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
  have ht' : 0 < p * t := mul_pos hp0 ht
  have ht'1 : p * t ≤ 1 := by
    calc p * t ≤ t⁻¹ * t := mul_le_mul_of_nonneg_right hpt ht.le
      _ = 1 := inv_mul_cancel₀ ht.ne'
  have h0' : ∀ y ∈ ball (0 : RealFourSpace) 1, rescaleAt j x p 0 y ≤ (p * t) ^ 4 := by
    intro y hy
    show p ^ (2 * 0 + 4) * j 0 (x + p • y) ≤ (p * t) ^ 4
    calc p ^ (2 * 0 + 4) * j 0 (x + p • y) ≤ p ^ (2 * 0 + 4) * t ^ 4 :=
          mul_le_mul_of_nonneg_left (h0 _ (mapsTo_add_smul_unitBall hp0 hpρ hy)) (by positivity)
      _ = (p * t) ^ 4 := by ring
  have key := hcl (AffineRescaling.rescaledFrame e x p) (rescaleAt j x p) (p * t) ht' ht'1 (frameBoundedOn_rescaledFrame hFr hp0 hpρ hp1)
    (jetDensityInequalities_rescaleAt hB hp0 hpρ) h0' k le_rfl 0 (mem_ball_self (by positivity))
  simp only [rescaleAt, smul_zero, add_zero] at key
  exact le_mul_pow_four_mul_pow_of_pow_mul_le k hp0 key hpinv (by linarith)

end RescaledJetBoundInduction

theorem higherJetRegularity_of_gradientInteriorEstimate [Fact GradientInteriorEstimate] : HigherJetRegularity := by
  intro K C k
  obtain ⟨M, hM, hcl⟩ := RescaledJetBoundInduction.exists_smallEnergyDyadicBallBound (Fact.out : GradientInteriorEstimate) K C k k le_rfl
  refine ⟨M, by linarith, ?_⟩
  intro e j x ρ t hρ hρ1 hFr hB h0
  have ht0 : 0 ≤ t := hB.scale_nonneg
  have hmain : ∀ ε : ℝ, ε ∈ Ioi (0 : ℝ) →
      j k x ≤ M * (t + ε) ^ 4 * ((t + ε) + 1 / ρ) ^ (2 * k) := by
    intro ε hε
    have hε' : 0 < ε := hε
    exact RescaledJetBoundInduction.le_of_smallEnergyDyadicBallBound K C k M hM hcl e j x ρ (t + ε) hρ hρ1 hFr
      (RescaledJetBoundInduction.jetDensityInequalities_mono hB (by linarith))
      (fun y hy => (h0 y hy).trans (pow_le_pow_left₀ ht0 (by linarith) 4)) (by linarith)
  have hc : ContinuousAt (fun ε : ℝ => M * (t + ε) ^ 4 * ((t + ε) + 1 / ρ) ^ (2 * k)) 0 := by
    fun_prop
  have hlim := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have := ge_of_tendsto hlim (eventually_nhdsWithin_of_forall hmain)
  simpa only [add_zero] using this

instance instFactHigherJetRegularity [Fact GradientInteriorEstimate] : Fact HigherJetRegularity := ⟨higherJetRegularity_of_gradientInteriorEstimate⟩

end MonopoleEquations
