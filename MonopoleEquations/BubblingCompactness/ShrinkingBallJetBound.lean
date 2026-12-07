import MonopoleEquations.BubblingCompactness.PerturbedSolutionStatements
import MonopoleEquations.BubblingCompactness.JetBoundRealInequalities
open scoped ContDiff
open Metric Set
noncomputable section
namespace MonopoleEquations
namespace ShrinkingBallJetBound
open JetBoundInduction

def JetBoundOnShrinkingBall (K M ρ : ℝ) (C : ℕ → ℝ → ℝ → ℝ) (k m : ℕ) (Mm : ℝ) : Prop :=
  ∀ (e : Frame) (j : ℕ → RealFourSpace → ℝ) (x : RealFourSpace), FrameBoundedOn e (ball x ρ) 1 K →
    JetDensityInequalitiesOfLowerJets C k e (ball x ρ) j → (∀ y ∈ ball x ρ, j 0 y ≤ M) →
    ∀ i ≤ m, ∀ y ∈ ball x (ρ * (1 / 2) ^ m), j i y ≤ Mm

theorem jetBoundOnShrinkingBall_zero (K M ρ : ℝ) (C : ℕ → ℝ → ℝ → ℝ) (k : ℕ) :
    JetBoundOnShrinkingBall K M ρ C k 0 (max M 1) := by
  intro e j x _ _ h0 i hi y hy
  obtain rfl : i = 0 := by omega
  rw [pow_zero, mul_one] at hy
  exact (h0 y hy).trans (le_max_left _ _)

theorem jet_sub_le_frameSumSecondDeriv_of_bound {C : ℕ → ℝ → ℝ → ℝ} {k : ℕ} {e : Frame} {S : Set RealFourSpace} {j : ℕ → RealFourSpace → ℝ}
    (m : ℕ) (hm : m + 1 ≤ k) (Mm B : ℝ) (z : RealFourSpace) (hW : JetDensityInequalitiesOfLowerJets C k e S j) (hM : 1 ≤ Mm)
    (hB1 : max (C m 1 Mm) 0 * Mm ^ (2 * m + 6) ≤ B) (hB2 : 2 * max (C (m + 1) 1 Mm) 0 ≤ B)
    (hz : z ∈ S) (hIH : ∀ i ≤ m, j i z ≤ Mm) :
    j (m + 1) z - B ≤ frameSumSecondDeriv e (j m) z ∧
      j (m + 1 + 1) z - B * (1 + j (m + 1) z * √(j (m + 1) z)) ≤ frameSumSecondDeriv e (j (m + 1)) z := by
  have hM0 : 0 ≤ Mm := by linarith
  have hg : 0 ≤ j (m + 1) z := hW.nonneg (m + 1) z hz
  constructor
  · have h1 := hW.frameSumSecondDeriv_ge m (by omega) 1 one_pos Mm z hz Mm hM (fun i hi => hIH i hi.le)
      ((hIH m le_rfl).trans (le_self_pow₀ hM (by omega)))
    have hQ : 0 ≤ Mm ^ (2 * m + 6) := pow_nonneg hM0 _
    have := mul_le_mul_of_nonneg_right (le_max_left (C m 1 Mm) 0) hQ
    linarith
  · obtain ⟨σ, hσ0, hσ⟩ := exists_nonneg_pow_eq (j (m + 1) z) hg (2 * m + 6) (by omega)
    have hT1 : (1 : ℝ) ≤ max 1 σ := le_max_left _ _
    have hgT : j (m + 1) z ≤ (max 1 σ) ^ (2 * (m + 1) + 4) := by
      rw [show 2 * (m + 1) + 4 = 2 * m + 6 by ring, ← hσ]
      exact pow_le_pow_left₀ hσ0 (le_max_right _ _) _
    have h2 := hW.frameSumSecondDeriv_ge (m + 1) hm 1 one_pos Mm z hz (max 1 σ) hT1
      (fun i hi => hIH i (by omega)) hgT
    obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 1 + j (m + 1) z * √(j (m + 1) z) := ⟨_, rfl⟩
    rw [← hu]
    have hu1 : 1 ≤ u := by
      have := mul_nonneg hg (Real.sqrt_nonneg (j (m + 1) z)); linarith
    have hs : σ ^ (2 * m + 8) ≤ u := by
      have := pow_le_mul_one_add_mul_sqrt_of_pow_eq m one_pos le_rfl hg hσ0 (by rw [one_mul]; exact hσ)
      rw [one_mul, ← hu] at this
      exact this
    have hQ : (max 1 σ) ^ (2 * (m + 1) + 6) ≤ 2 * u := by
      have := max_pow_le_pow_add_pow 1 σ zero_le_one hσ0 (2 * (m + 1) + 6)
      rw [one_pow, show 2 * (m + 1) + 6 = 2 * m + 8 by ring] at this
      rw [show 2 * (m + 1) + 6 = 2 * m + 8 by ring]
      linarith
    have hQ0 : 0 ≤ (max 1 σ) ^ (2 * (m + 1) + 6) := pow_nonneg (by linarith) _
    have hc0 : 0 ≤ max (C (m + 1) 1 Mm) 0 := le_max_right _ _
    have h3 := mul_le_mul_of_nonneg_right (le_max_left (C (m + 1) 1 Mm) 0) hQ0
    have h4 := mul_le_mul_of_nonneg_left hQ hc0
    have h5 := mul_le_mul_of_nonneg_right hB2 (by linarith : 0 ≤ u)
    linarith

theorem jetBoundOnShrinkingBall_succ (hShi : GradientInteriorEstimate) (K M ρ : ℝ) (C : ℕ → ℝ → ℝ → ℝ) (k m : ℕ) (hm : m + 1 ≤ k)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (Mm : ℝ) (hM : 1 ≤ Mm) (h : JetBoundOnShrinkingBall K M ρ C k m Mm) :
    ∃ M', 1 ≤ M' ∧ JetBoundOnShrinkingBall K M ρ C k (m + 1) M' := by
  have hM0 : 0 ≤ Mm := by linarith
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = max (C m 1 Mm) 0 * Mm ^ (2 * m + 6) +
      2 * max (C (m + 1) 1 Mm) 0 := ⟨_, rfl⟩
  have hB1 : max (C m 1 Mm) 0 * Mm ^ (2 * m + 6) ≤ B := by
    rw [hB]; exact le_add_of_nonneg_right (mul_nonneg zero_le_two (le_max_right _ _))
  have hB2 : 2 * max (C (m + 1) 1 Mm) 0 ≤ B := by
    rw [hB]; exact le_add_of_nonneg_left (mul_nonneg (le_max_right _ _) (by positivity))
  obtain ⟨Cs, _, hCs⟩ := hShi K Mm B
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = ρ * (1 / 2) ^ (m + 1) := ⟨_, rfl⟩
  refine ⟨max Mm (Cs / r ^ 2), le_max_of_le_left hM, ?_⟩
  intro e j x hFr hW h0 i hi y hy
  have hIH := h e j x hFr hW h0
  have hr0 : 0 < r := by rw [hr]; positivity
  have hhalf : r + r = ρ * (1 / 2) ^ m := by rw [hr]; ring
  have hball : ball x (ρ * (1 / 2) ^ (m + 1)) ⊆ ball x (ρ * (1 / 2) ^ m) := by
    rw [← hr, ← hhalf]; exact ball_subset_ball (by linarith)
  rcases Nat.lt_or_ge i (m + 1) with hij | hij
  · exact (hIH i (by omega) y (hball hy)).trans (le_max_left _ _)
  obtain rfl : i = m + 1 := by omega
  rw [← hr] at hy
  have hsub : ball y r ⊆ ball x (ρ * (1 / 2) ^ m) := by
    intro z hz
    rw [mem_ball] at hz hy ⊢
    calc dist z x ≤ dist z y + dist y x := dist_triangle _ _ _
      _ < r + r := add_lt_add hz hy
      _ = ρ * (1 / 2) ^ m := hhalf
  have hle : ρ * (1 / 2) ^ m ≤ ρ :=
    mul_le_of_le_one_right hρ.le (pow_le_one₀ (by norm_num) (by norm_num))
  have hsubU : ball y r ⊆ ball x ρ := hsub.trans (ball_subset_ball hle)
  have hr1 : r ≤ 1 := by
    have : r ≤ ρ * (1 / 2) ^ m := by linarith
    linarith
  have key := hCs e (j m) (j (m + 1)) (j (m + 1 + 1)) y r hr0 hr1 (isSmoothOn_ball_of_subset hW.frame_isSmoothOn hsubU)
    (frameBoundedOn_mono hFr hsubU) ((hW.contDiffOn m).mono hsubU) ((hW.contDiffOn (m + 1)).mono hsubU)
    (fun z hz => by
      have hzU := hsubU hz
      have hI : ∀ i ≤ m, j i z ≤ Mm := fun i hi => hIH i hi z (hsub hz)
      obtain ⟨h1, h2⟩ := jet_sub_le_frameSumSecondDeriv_of_bound m hm Mm B z hW hM hB1 hB2 hzU hI
      exact ⟨hW.nonneg m z hzU, hI m le_rfl, hW.nonneg (m + 1) z hzU,
        hW.nonneg (m + 1 + 1) z hzU, h1, h2, hW.frameGradientSq_le m (by omega) z hzU,
        hW.frameGradientSq_le (m + 1) hm z hzU⟩)
  exact key.trans (le_max_right _ _)

theorem exists_jetBoundOnShrinkingBall (hShi : GradientInteriorEstimate) (K M ρ : ℝ) (C : ℕ → ℝ → ℝ → ℝ) (k : ℕ) (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) : ∀ m ≤ k, ∃ Mm, 1 ≤ Mm ∧ JetBoundOnShrinkingBall K M ρ C k m Mm := by
  intro m
  induction m with
  | zero => exact fun _ => ⟨max M 1, le_max_right _ _, jetBoundOnShrinkingBall_zero K M ρ C k⟩
  | succ m ih =>
    intro hm
    obtain ⟨Mm, hMm, h⟩ := ih (by omega)
    exact jetBoundOnShrinkingBall_succ hShi K M ρ C k m hm hρ hρ1 Mm hMm h

end ShrinkingBallJetBound

theorem higherJetInteriorBound_of_gradientInteriorEstimate [Fact GradientInteriorEstimate] : HigherJetInteriorBound := by
  refine ⟨?_, ?_⟩
  · intro C N e S j h
    refine ⟨h.frame_isSmoothOn, zero_le_one, h.contDiffOn, h.nonneg, fun k hk => h.frameGradientSq_le k (by omega), ?_⟩
    intro k hk ε hε x hx t ht hi
    obtain rfl : k = 0 := by omega
    exact h.frameSumSecondDeriv_ge 0 (Nat.zero_le _) ε hε 0 x hx t ht (fun i hi' => absurd hi' (Nat.not_lt_zero _))
      (hi 0 le_rfl)
  · intro K M ρ C k hρ hρ1
    obtain ⟨Mk, _, hcl⟩ :=
      ShrinkingBallJetBound.exists_jetBoundOnShrinkingBall (Fact.out : GradientInteriorEstimate) K M ρ C k hρ hρ1 k le_rfl
    exact ⟨Mk, fun e j x hFr hW h0 =>
      hcl e j x hFr hW h0 k le_rfl x (mem_ball_self (by positivity))⟩

instance instFactHigherJetInteriorBound [Fact GradientInteriorEstimate] : Fact HigherJetInteriorBound := ⟨higherJetInteriorBound_of_gradientInteriorEstimate⟩

end MonopoleEquations
