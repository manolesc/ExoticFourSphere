import MonopoleEquations.WeightedAnalysis.ExponentialWeightFamilies
open scoped Topology ContDiff
open Filter
noncomputable section
namespace MonopoleEquations
namespace WeightCalculus
open WeightedPuncturedPlane

variable [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus]

theorem isScaledDerivBoundedFamily_of_isWeightFamily {m : ℝ → ℂ → ℝ} {m₀ : ℂ → ℝ} {p : ℝ} (hm : IsWeightFamily m)
    (h0 : ∀ z ∈ originComplement, 0 < m₀ z)
    (hT : ∀ T, ∃ C, ∀ t, |t| ≤ T → ∀ z ∈ originComplement, m t z ≤ C * m₀ z)
    (htip : ∀ q : ℝ, ∃ C, ∀ z ∈ originComplement, ‖z‖ ≤ 1 → m₀ z ≤ C * slowWeight z ^ q)
    (hglob : ∃ C, ∀ z ∈ originComplement, m₀ z ≤ C * slowWeight z ^ p)
    (hfar : ∀ t t', ∀ z, 1 ≤ ‖z‖ → m t z = m t' z) : IsScaledDerivBoundedFamily p m := by
  refine ⟨hm.contDiffOn, fun i k T => ?_⟩
  obtain ⟨C1, hC1⟩ := hm.scaledJetNormSq_iteratedDeriv_le i k T
  obtain ⟨C2, hC2⟩ := hT T
  obtain ⟨C3, hC3⟩ := htip (p - i)
  obtain ⟨C4, hC4⟩ := hglob
  refine ⟨|C1| * C2 ^ 2 * (C3 ^ 2 + C4 ^ 2), fun t ht z hz => ?_⟩
  have hmpos := hm.pos t z hz
  have hm0 := h0 z hz
  have hrp : ∀ q : ℝ, slowWeight z ^ (2 * q) = (slowWeight z ^ q) ^ 2 := fun q => by
    rw [mul_comm 2 q, Real.rpow_mul (slowWeight_pos z).le, Real.rpow_two]
  have hmm : m t z ^ 2 ≤ C2 ^ 2 * m₀ z ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hmpos.le (hC2 t ht z hz) 2
  have hb1 : scaledJetNormSq k (fun w => iteratedDeriv i (fun s => m s w) t) z ≤
      |C1| * slowWeight z ^ (2 * i) * m t z ^ 2 :=
    (hC1 t ht z hz).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _)
      (pow_nonneg (slowWeight_pos z).le _)) (sq_nonneg _))
  have hC34 : 0 ≤ C3 ^ 2 + C4 ^ 2 := by positivity
  have hA : 0 ≤ |C1| * C2 ^ 2 := by positivity
  have hR : 0 ≤ slowWeight z ^ (2 * p) := Real.rpow_nonneg (slowWeight_pos z).le _
  have hm₀_sq : m₀ z ^ 2 ≤ C4 ^ 2 * slowWeight z ^ (2 * p) := by
    rw [hrp p, ← mul_pow]; exact pow_le_pow_left₀ hm0.le (hC4 z hz) 2
  by_cases hi : i = 0
  · subst hi
    calc _ ≤ |C1| * slowWeight z ^ (2 * 0) * m t z ^ 2 := hb1
      _ = |C1| * m t z ^ 2 := by simp
      _ ≤ |C1| * (C2 ^ 2 * (C4 ^ 2 * slowWeight z ^ (2 * p))) :=
        mul_le_mul_of_nonneg_left (hmm.trans (mul_le_mul_of_nonneg_left hm₀_sq (sq_nonneg _)))
          (abs_nonneg _)
      _ ≤ |C1| * C2 ^ 2 * (C3 ^ 2 + C4 ^ 2) * slowWeight z ^ (2 * p) := by
        nlinarith [mul_nonneg (mul_nonneg hA (sq_nonneg C3)) hR]
  rcases le_or_gt ‖z‖ 1 with hz1 | hz1
  · have g3 : m₀ z ^ 2 ≤ C3 ^ 2 * (slowWeight z ^ (p - i)) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hm0.le (hC3 z hz hz1) 2
    have hri : slowWeight z ^ (2 * i) * (slowWeight z ^ (p - (i:ℝ))) ^ 2 = slowWeight z ^ (2 * p) := by
      have : slowWeight z ^ (2 * i) = (slowWeight z ^ (i:ℝ)) ^ 2 := by
        rw [Real.rpow_natCast, ← pow_mul, mul_comm]
      rw [this, ← mul_pow, ← Real.rpow_add (slowWeight_pos z), show (i:ℝ) + (p - i) = p by ring, hrp p]
    calc _ ≤ |C1| * slowWeight z ^ (2 * i) * m t z ^ 2 := hb1
      _ ≤ |C1| * slowWeight z ^ (2 * i) * (C2 ^ 2 * (C3 ^ 2 * (slowWeight z ^ (p - i)) ^ 2)) :=
        mul_le_mul_of_nonneg_left (hmm.trans (mul_le_mul_of_nonneg_left g3 (sq_nonneg _)))
          (mul_nonneg (abs_nonneg _) (pow_nonneg (slowWeight_pos z).le _))
      _ = |C1| * C2 ^ 2 * C3 ^ 2 * (slowWeight z ^ (2 * i) * (slowWeight z ^ (p - (i:ℝ))) ^ 2) := by ring
      _ = |C1| * C2 ^ 2 * C3 ^ 2 * slowWeight z ^ (2 * p) := by rw [hri]
      _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hA (sq_nonneg C4)) hR]
  · have hev : (fun w => iteratedDeriv i (fun s => m s w) t) =ᶠ[𝓝 z] fun _ => (0:ℝ) := by
      have hO : IsOpen {w : ℂ | 1 < ‖w‖} := isOpen_lt continuous_const continuous_norm
      filter_upwards [hO.mem_nhds hz1] with w hw
      have e : (fun s => m s w) = fun _ => m 0 w := funext fun s => hfar s 0 w (le_of_lt hw)
      rw [e, iteratedDeriv_const, if_neg hi]
    rw [((Fact.out : ScaledJetCalculus) ℝ ℝ ℝ k).2.1 _ _ z hev, scaledJetNormSq_const, norm_zero, zero_pow two_ne_zero]
    exact mul_nonneg (mul_nonneg hA hC34) hR

end WeightCalculus

open WeightedPuncturedPlane WeightCalculus in
theorem weightCalculus_of_scaleFunctionsProperties [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] : WeightClassProperties :=
  ⟨isWeight_one, fun _ _ hm hm' => isWeight_mul hm hm', fun _ a hm => isWeight_rpow hm a,
    fun _ hm => isWeight_inv hm, fun _ p C hm h => isScaledDerivBounded_of_isWeight hm p C h, fun _ hm i => isScaledDerivBounded_zero_scaledLogDeriv hm i,
    isWeight_cosh_re, isWeight_cosh_im, isWeight_lengthScale_two_mul, isScaledDerivBounded_tanh_re, isScaledDerivBounded_tanh_im,
    fun _ hm => isWeightFamily_const hm, fun _ _ hm hm' => isWeightFamily_mul hm hm',
    fun _ hm t => isWeight_of_isWeightFamily hm t, fun _ ha => ⟨isWeightFamily_lengthScale_rpow ha, isWeightFamily_lengthScale_two_mul_rpow ha⟩,
    fun _ _ _ hm h0 hT htip hglob hfar => isScaledDerivBoundedFamily_of_isWeightFamily hm h0 hT htip hglob hfar⟩

instance instFactWeightEstimates [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] : Fact WeightClassProperties := ⟨weightCalculus_of_scaleFunctionsProperties⟩

end MonopoleEquations
