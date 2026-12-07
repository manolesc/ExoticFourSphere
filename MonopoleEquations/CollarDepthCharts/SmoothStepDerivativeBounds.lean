import MonopoleEquations.CollarDepthCharts.SmoothRampSoftCap
open scoped ContDiff Topology Real
open Set Filter
noncomputable section
namespace MonopoleEquations.SmoothRampCap
open MonopoleEquations.BubbleGluing

theorem contDiff_smoothStep : ContDiff ℝ ∞ smoothStep := Real.smoothTransition.contDiff

theorem differentiable_smoothStep : Differentiable ℝ smoothStep := contDiff_smoothStep.differentiable (by simp)

theorem exists_bound_iteratedDeriv_smoothStep (i : ℕ) : ∃ M, 0 ≤ M ∧ ∀ x, |iteratedDeriv i smoothStep x| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((ContDiff.continuous_iteratedDeriv' i (contDiff_infty.1 contDiff_smoothStep i)).continuousOn)
  refine ⟨max M 1, le_max_of_le_right zero_le_one, fun x => ?_⟩
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · rw [← Real.norm_eq_abs]; exact (hM x hx).trans (le_max_left _ _)
  · rcases i with _ | i
    · simp only [iteratedDeriv_zero]
      rw [abs_of_nonneg (Real.smoothTransition.nonneg x)]
      exact (Real.smoothTransition.le_one x).trans (le_max_right _ _)
    · have hz : iteratedDeriv (i + 1) smoothStep x = 0 := by
        simp only [mem_Icc, not_and_or, not_le] at hx
        rcases hx with h | h
        · have he : smoothStep =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
            filter_upwards [Iio_mem_nhds h] with y hy
            exact Real.smoothTransition.zero_of_nonpos hy.le
          rw [he.iteratedDeriv_eq, iteratedDeriv_const]; simp
        · have he : smoothStep =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
            filter_upwards [Ioi_mem_nhds h] with y hy
            exact Real.smoothTransition.one_of_one_le hy.le
          rw [he.iteratedDeriv_eq, iteratedDeriv_const]; simp
      rw [hz, abs_zero]; exact le_max_of_le_right zero_le_one

theorem exists_uniform_bound_iteratedDeriv_smoothStep : ∃ M, 0 ≤ M ∧ ∀ i ≤ 15, ∀ x, |iteratedDeriv i smoothStep x| ≤ M := by
  choose M hM0 hM using exists_bound_iteratedDeriv_smoothStep
  refine ⟨∑ i ∈ Finset.range 16, M i, Finset.sum_nonneg fun i _ => hM0 i, fun i hi x => (hM i x).trans ?_⟩
  exact Finset.single_le_sum (fun j _ => hM0 j) (Finset.mem_range.2 (by omega))

theorem abs_iteratedDeriv_log_le (k : ℕ) (hk : k ≤ 14) (t : ℝ) (ht : t ∈ Icc (1 / 2 : ℝ) 2) :
    |iteratedDeriv (k + 1) Real.log t| ≤ 32 ^ (k + 1) := by
  have ht0 : 0 < t := by linarith [ht.1]
  rw [iteratedDeriv_succ', Real.deriv_log', iteratedDeriv_eq_iterate]
  have hinv : (Inv.inv : ℝ → ℝ) = fun y => y ^ (-1 : ℤ) := by funext y; simp
  rw [hinv, iter_deriv_zpow, abs_mul]
  have h1 : |∏ i ∈ Finset.range k, (((-1 : ℤ) : ℝ) - (i : ℝ))| ≤ 16 ^ k := by
    rw [Finset.abs_prod]
    refine (Finset.prod_le_prod (g := fun _ => (16 : ℝ)) (fun i _ => abs_nonneg _) fun i hi => ?_).trans
      (by simp)
    have hi' : (i : ℝ) ≤ 14 := by exact_mod_cast (by have := Finset.mem_range.1 hi; omega : i ≤ 14)
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    rw [abs_le]; push_cast; constructor <;> linarith
  have hti : t⁻¹ ≤ 2 := by rw [inv_eq_one_div, div_le_iff₀ ht0]; linarith [ht.1]
  have h2 : |t ^ ((-1 : ℤ) - (k : ℤ))| ≤ 2 ^ (k + 1) := by
    rw [show ((-1 : ℤ) - (k : ℤ)) = -((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
      ← inv_pow, abs_pow, abs_of_pos (inv_pos.2 ht0)]
    exact pow_le_pow_left₀ (inv_nonneg.2 ht0.le) hti _
  have h3 : (16 : ℝ) ^ k * 2 ^ (k + 1) = 2 * 32 ^ k := by
    rw [pow_succ, show (32 : ℝ) = 16 * 2 by norm_num, mul_pow]; ring
  have h4 : (0 : ℝ) ≤ 32 ^ k := by positivity
  calc _ ≤ (16 : ℝ) ^ k * 2 ^ (k + 1) := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    _ ≤ 32 ^ (k + 1) := by rw [h3, pow_succ]; nlinarith

theorem abs_log_le_one_of_mem_Icc (t : ℝ) (ht : t ∈ Icc (1 / 2 : ℝ) 2) : |Real.log t| ≤ 1 := by
  have ht0 : 0 < t := by linarith [ht.1]
  have h1 := Real.log_le_sub_one_of_pos ht0
  have h2 := Real.log_le_sub_one_of_pos (inv_pos.2 ht0)
  rw [Real.log_inv] at h2
  have hti : t⁻¹ ≤ 2 := by rw [inv_eq_one_div, div_le_iff₀ ht0]; linarith [ht.1]
  rw [abs_le]; constructor <;> linarith [ht.2]

def fifteenthOrderBoundConstant (M : ℝ) : ℝ := (Nat.factorial 15 : ℝ) * 2 ^ 15 * M * 32 ^ 15

theorem abs_iteratedDeriv_smoothStep_comp_log_le {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ i ≤ 15, ∀ x, |iteratedDeriv i smoothStep x| ≤ M)
    (b c : ℝ) (hc0 : 0 ≤ c) (hc : c ≤ 2) (t : ℝ) (ht : t ∈ Icc (1 / 2 : ℝ) 2) (j : ℕ) (hj1 : 1 ≤ j)
    (hj : j ≤ 15) : |iteratedDeriv j (fun t => smoothStep (c * Real.log t + b)) t| ≤ fifteenthOrderBoundConstant M * c := by
  have ht0 : 0 < t := by linarith [ht.1]
  set G : ℝ → ℝ := fun u => -smoothStep b + smoothStep (c * u + b) with hG
  have hfun : (fun t => smoothStep (c * Real.log t + b)) = fun t => smoothStep b + (G ∘ Real.log) t := by
    funext t; simp [hG]
  have hGcd : ContDiffOn ℝ (j : ℕ∞ω) G univ :=
    (contDiff_const.add ((contDiff_infty.1 contDiff_smoothStep j).comp
      ((contDiff_const.mul contDiff_id).add contDiff_const))).contDiffOn
  have hlog : ContDiffOn ℝ (j : ℕ∞ω) Real.log (Ioi 0) := Real.contDiffOn_log.mono fun x hx => hx.ne'
  rw [hfun, iteratedDeriv_const_add (by omega), ← Real.norm_eq_abs,
    ← norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    ← iteratedFDerivWithin_of_isOpen (f := G ∘ Real.log) j isOpen_Ioi (mem_Ioi.2 ht0)]
  have hC0 : 0 ≤ 2 ^ 15 * M * c := by positivity
  refine (norm_iteratedFDerivWithin_comp_le (C := 2 ^ 15 * M * c) (D := 32) hGcd hlog le_rfl
    uniqueDiffOn_univ (uniqueDiffOn_Ioi 0) (mapsTo_univ _ _) (mem_Ioi.2 ht0) ?_ ?_).trans ?_
  · intro i hi
    rw [iteratedFDerivWithin_univ, norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    rcases i with _ | i
    · rw [iteratedDeriv_zero]
      have hL := Convex.norm_image_sub_le_of_norm_deriv_le (f := smoothStep) (C := M) (s := univ)
        (fun x _ => differentiable_smoothStep x) (fun x _ => by
          rw [← iteratedDeriv_one, Real.norm_eq_abs]; exact hM 1 (by norm_num) x)
        convex_univ (mem_univ b) (mem_univ (c * Real.log t + b))
      simp only [Real.norm_eq_abs, add_sub_cancel_right] at hL
      have hlt := abs_log_le_one_of_mem_Icc t ht
      have e : G (Real.log t) = smoothStep (c * Real.log t + b) - smoothStep b := by simp [hG]; ring
      rw [e]
      refine hL.trans ?_
      rw [abs_mul, abs_of_nonneg hc0]
      have : M * (c * |Real.log t|) ≤ M * c := by
        apply mul_le_mul_of_nonneg_left _ hM0; nlinarith [abs_nonneg (Real.log t)]
      refine this.trans ?_
      have : (1 : ℝ) ≤ 2 ^ 15 := by norm_num
      nlinarith [mul_nonneg hM0 hc0]
    · have e1 : iteratedDeriv (i + 1) G = iteratedDeriv (i + 1) (fun u => smoothStep (c * u + b)) := by
        funext u; simp only [hG]; exact iteratedDeriv_const_add (by omega) _
      have e2 : iteratedDeriv (i + 1) (fun u => smoothStep (c * u + b)) =
          fun u => c ^ (i + 1) * iteratedDeriv (i + 1) smoothStep (c * u + b) := by
        have := iteratedDeriv_comp_const_mul (n := i + 1) (f := fun v => smoothStep (v + b))
          ((contDiff_infty.1 contDiff_smoothStep (i + 1)).comp (contDiff_id.add contDiff_const)) c
        rw [this, iteratedDeriv_comp_add_const (i + 1) smoothStep b]
      rw [e1, e2, abs_mul, abs_pow, abs_of_nonneg hc0]
      have hb := hM (i + 1) (by omega) (c * Real.log t + b)
      have hci : c ^ i ≤ 2 ^ 15 := (pow_le_pow_left₀ hc0 hc i).trans
        (pow_le_pow_right₀ (by norm_num) (by omega))
      have hci0 : 0 ≤ c ^ i := pow_nonneg hc0 i
      rw [pow_succ]
      calc c ^ i * c * |iteratedDeriv (i + 1) smoothStep (c * Real.log t + b)| ≤ 2 ^ 15 * c * M :=
            mul_le_mul (mul_le_mul_of_nonneg_right hci hc0) hb (abs_nonneg _) (by positivity)
        _ = 2 ^ 15 * M * c := by ring
  · intro i hi1 hij
    rw [iteratedFDerivWithin_of_isOpen i isOpen_Ioi (mem_Ioi.2 ht0),
      norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    exact abs_iteratedDeriv_log_le k (by omega) t ht
  · have h1 : ((Nat.factorial j : ℕ) : ℝ) ≤ (Nat.factorial 15 : ℕ) := by exact_mod_cast Nat.factorial_le hj
    have h2 : (32 : ℝ) ^ j ≤ 32 ^ 15 := pow_le_pow_right₀ (by norm_num) hj
    calc ((Nat.factorial j : ℕ) : ℝ) * (2 ^ 15 * M * c) * 32 ^ j
        ≤ (Nat.factorial 15 : ℕ) * (2 ^ 15 * M * c) * 32 ^ 15 :=
          mul_le_mul (mul_le_mul_of_nonneg_right h1 hC0) h2 (by positivity) (by positivity)
      _ = fifteenthOrderBoundConstant M * c := by unfold fifteenthOrderBoundConstant; ring

end MonopoleEquations.SmoothRampCap
