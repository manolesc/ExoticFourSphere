import MonopoleEquations.BubblingCompactness.JetDensityInequalities
import MonopoleEquations.BubblingCompactness.AffineRescaling
import MonopoleEquations.BubblingCompactness.JetBoundRealInequalities
open scoped ContDiff
open Metric Set
noncomputable section
namespace MonopoleEquations
namespace RescaledJetBoundInduction

theorem jetDensityInequalities_mono {C : ℕ → ℝ → ℝ} {N : ℕ} {e : Frame} {S : Set RealFourSpace} {κ κ' : ℝ}
    {j : ℕ → RealFourSpace → ℝ} (h : JetDensityInequalities C N e S κ j) (hk : κ ≤ κ') : JetDensityInequalities C N e S κ' j :=
  ⟨h.frame_isSmoothOn, h.scale_nonneg.trans hk, h.contDiffOn, h.nonneg, h.frameGradientSq_le,
    fun k hkN ε hε x hx t ht hi => h.le_frameSumSecondDeriv k hkN ε hε x hx t (hk.trans ht) hi⟩

theorem directionalDeriv_rescaledFrame_smul_comp (e : Frame) (x : RealFourSpace) (p c : ℝ) (i : Fin 4) (u : RealFourSpace → ℝ) (y : RealFourSpace) :
    (AffineRescaling.rescaledFrame e x p).directionalDeriv i (fun y => c * u (x + p • y)) y = c * p * e.directionalDeriv i u (x + p • y) := by
  have h := AffineRescaling.directionalDeriv_rescaledFrame (A := ℝ) (u' := fun y => c * u (x + p • y)) (u := u) e x p c i
    (fun _ => by simp) y
  rw [h, smul_eq_mul]

theorem frameSumSecondDeriv_rescaledFrame (e : Frame) (x : RealFourSpace) (p c : ℝ) (u : RealFourSpace → ℝ) (y : RealFourSpace) :
    frameSumSecondDeriv (AffineRescaling.rescaledFrame e x p) (fun y => c * u (x + p • y)) y =
      c * p ^ 2 * frameSumSecondDeriv e u (x + p • y) := by
  unfold frameSumSecondDeriv
  have h1 : ∀ i, (AffineRescaling.rescaledFrame e x p).directionalDeriv i (fun y => c * u (x + p • y)) =
      fun y => (c * p) * e.directionalDeriv i u (x + p • y) := fun i => funext fun y => directionalDeriv_rescaledFrame_smul_comp e x p c i u y
  simp only [h1, directionalDeriv_rescaledFrame_smul_comp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

theorem frameGradientSq_rescaledFrame (e : Frame) (x : RealFourSpace) (p c : ℝ) (u : RealFourSpace → ℝ) (y : RealFourSpace) :
    frameGradientSq (AffineRescaling.rescaledFrame e x p) (fun y => c * u (x + p • y)) y =
      (c * p) ^ 2 * frameGradientSq e u (x + p • y) := by
  unfold frameGradientSq
  simp only [directionalDeriv_rescaledFrame_smul_comp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

theorem mapsTo_add_smul_unitBall {x : RealFourSpace} {p ρ : ℝ} (hp : 0 < p) (hpρ : p ≤ ρ) :
    MapsTo (fun y : RealFourSpace => x + p • y) (ball 0 1) (ball x ρ) := by
  intro y hy
  rw [mem_ball_zero_iff] at hy
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hp.le]
  calc p * ‖y‖ < p * 1 := mul_lt_mul_of_pos_left hy hp
    _ ≤ ρ := by rw [mul_one]; exact hpρ

def rescaleAt (j : ℕ → RealFourSpace → ℝ) (x : RealFourSpace) (p : ℝ) : ℕ → RealFourSpace → ℝ :=
  fun k y => p ^ (2 * k + 4) * j k (x + p • y)

theorem jetDensityInequalities_rescaleAt {C : ℕ → ℝ → ℝ} {N : ℕ} {e : Frame} {x : RealFourSpace} {ρ t p : ℝ}
    {j : ℕ → RealFourSpace → ℝ} (h : JetDensityInequalities C N e (ball x ρ) t j) (hp : 0 < p) (hpρ : p ≤ ρ) :
    JetDensityInequalities C N (AffineRescaling.rescaledFrame e x p) (ball 0 1) (p * t) (rescaleAt j x p) := by
  have hm := mapsTo_add_smul_unitBall (x := x) hp hpρ
  have ha : ContDiff ℝ ∞ (fun y : RealFourSpace => x + p • y) := by fun_prop
  refine ⟨⟨isOpen_ball, h.frame_isSmoothOn.contDiffOn.comp ha.contDiffOn hm, fun y hy => h.frame_isSmoothOn.isInvertible _ (hm hy)⟩,
    mul_nonneg hp.le h.scale_nonneg, fun k => contDiffOn_const.mul ((h.contDiffOn k).comp ha.contDiffOn hm),
    fun k y hy => mul_nonneg (by positivity) (h.nonneg k _ (hm hy)), ?_, ?_⟩
  · intro k hk y hy
    have hg := h.frameGradientSq_le k hk _ (hm hy)
    show frameGradientSq (AffineRescaling.rescaledFrame e x p) (fun y => p ^ (2 * k + 4) * j k (x + p • y)) y ≤
      4 * (p ^ (2 * k + 4) * j k (x + p • y)) * (p ^ (2 * (k + 1) + 4) * j (k + 1) (x + p • y))
    rw [frameGradientSq_rescaledFrame]
    have hq : 0 ≤ (p ^ (2 * k + 4) * p) ^ 2 := sq_nonneg _
    calc (p ^ (2 * k + 4) * p) ^ 2 * frameGradientSq e (j k) (x + p • y)
        ≤ (p ^ (2 * k + 4) * p) ^ 2 * (4 * j k (x + p • y) * j (k + 1) (x + p • y)) :=
          mul_le_mul_of_nonneg_left hg hq
      _ = _ := by ring
  · intro k hk ε hε y hy T hT hi
    set T' := T / p with hT'
    have hTT : T = p * T' := by rw [hT']; field_simp
    have ht' : t ≤ T' := by
      rw [hT', le_div_iff₀ hp]; linarith [mul_comm p t]
    have hi' : ∀ i ≤ k, j i (x + p • y) ≤ T' ^ (2 * i + 4) := by
      intro i hik
      have := hi i hik
      simp only [rescaleAt] at this
      rw [hTT, mul_pow] at this
      exact le_of_mul_le_mul_left this (by positivity)
    have hb := h.le_frameSumSecondDeriv k hk ε hε _ (hm hy) T' ht' hi'
    show (2 - ε) * (p ^ (2 * (k + 1) + 4) * j (k + 1) (x + p • y)) - C k ε * T ^ (2 * k + 6) ≤
      frameSumSecondDeriv (AffineRescaling.rescaledFrame e x p) (fun y => p ^ (2 * k + 4) * j k (x + p • y)) y
    rw [frameSumSecondDeriv_rescaledFrame, hTT]
    have hq : 0 ≤ p ^ (2 * k + 6) := by positivity
    have := mul_le_mul_of_nonneg_left hb hq
    calc (2 - ε) * (p ^ (2 * (k + 1) + 4) * j (k + 1) (x + p • y)) - C k ε * (p * T') ^ (2 * k + 6)
        = p ^ (2 * k + 6) * ((2 - ε) * j (k + 1) (x + p • y) - C k ε * T' ^ (2 * k + 6)) := by
          ring
      _ ≤ p ^ (2 * k + 6) * frameSumSecondDeriv e (j k) (x + p • y) := this
      _ = _ := by ring

theorem frameBoundedOn_rescaledFrame {e : Frame} {x : RealFourSpace} {ρ p K : ℝ} (hF : FrameBoundedOn e (ball x ρ) 1 K)
    (hp : 0 < p) (hpρ : p ≤ ρ) (hp1 : p ≤ 1) : FrameBoundedOn (AffineRescaling.rescaledFrame e x p) (ball 0 1) 1 K := by
  intro y hy
  have hy' := mapsTo_add_smul_unitBall (x := x) hp hpρ hy
  exact ⟨(hF _ hy').1, fun i hi =>
    (AffineRescaling.norm_iteratedFDeriv_comp_affine_le x hp hp1 e i y).trans ((hF _ hy').2 i hi)⟩

theorem le_mul_pow_four_mul_pow_of_pow_mul_le {p J C t q : ℝ} (k : ℕ) (hp : 0 < p) (h : p ^ (2 * k + 4) * J ≤ C * (p * t) ^ 4)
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

end RescaledJetBoundInduction
end MonopoleEquations
