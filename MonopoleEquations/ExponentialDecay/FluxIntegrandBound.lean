import MonopoleEquations.ExponentialDecay.FluxRadialTestFunction
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Filter Metric Set
noncomputable section
namespace MonopoleEquations
namespace FluxCutoffIntegration
open PlanarFieldEquations

theorem abs_div_norm_mul_sub_le {d a b : ℝ} (z : ℂ) : |d / ‖z‖ * (z.re * a - z.im * b)| ≤ |d| * (|a| + |b|) := by
  by_cases hz : z = 0
  · subst hz; simp; positivity
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [abs_mul, abs_div, abs_of_pos hn]
  have h1 : |z.re * a - z.im * b| ≤ ‖z‖ * (|a| + |b|) := by
    calc |z.re * a - z.im * b| ≤ |z.re * a| + |z.im * b| := abs_sub _ _
      _ = |z.re| * |a| + |z.im| * |b| := by rw [abs_mul, abs_mul]
      _ ≤ ‖z‖ * |a| + ‖z‖ * |b| := by
          gcongr
          · exact Complex.abs_re_le_norm z
          · exact Complex.abs_im_le_norm z
      _ = _ := by ring
  calc |d| / ‖z‖ * |z.re * a - z.im * b| ≤ |d| / ‖z‖ * (‖z‖ * (|a| + |b|)) := by gcongr
    _ = _ := by field_simp

theorem abs_fluxIntegrand_le {aT aH : ℂ → ℝ} {y Ct K ρ L : ℝ} (hK : ∀ x, |deriv smoothTransition x| ≤ K) (hK0 : 0 ≤ K) (hCt : 0 ≤ Ct)
    (htip : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 / 2 →
      |aT z - z.im / ‖z‖ ^ 2 * y| + |aH z + z.re / ‖z‖ ^ 2 * y| ≤ Ct * ‖z‖ ^ (1 / 10 : ℝ) / ‖z‖)
    (hρ : 0 < ρ) (hρ2 : ρ ≤ 1 / 2) (hL : 1 ≤ L) (z : ℂ) :
    |fluxIntegrand ρ L aT aH z + y * (deriv (innerCutoff ρ) ‖z‖ / ‖z‖)| ≤
      (ball (0 : ℂ) ρ).indicator (fun _ => 4 * K / ρ * (Ct * ρ ^ (1 / 10 : ℝ) * (2 / ρ))) z +
      {z : ℂ | L ≤ ‖z‖}.indicator (fun z => K * (|aT z| + |aH z|)) z := by
  have i1 : 0 ≤ (ball (0 : ℂ) ρ).indicator (fun _ => 4 * K / ρ * (Ct * ρ ^ (1 / 10 : ℝ) * (2 / ρ))) z :=
    Set.indicator_nonneg (fun _ _ => by positivity) z
  have i2 : 0 ≤ {z : ℂ | L ≤ ‖z‖}.indicator (fun z => K * (|aT z| + |aH z|)) z :=
    Set.indicator_nonneg (fun _ _ => by positivity) z
  by_cases hz : z = 0
  · subst hz; simp [fluxIntegrand]; linarith
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rcases le_or_gt ‖z‖ (1 / 2) with h12 | h12
  · have hd : deriv (annularCutoff ρ L) ‖z‖ = deriv (innerCutoff ρ) ‖z‖ := deriv_annularCutoff_eq_inner_of_lt (by linarith)
    have hsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have key : z.re * (z.re / ‖z‖ ^ 2 * y) + z.im * (z.im / ‖z‖ ^ 2 * y) = y := by
      have : z.re * (z.re / ‖z‖ ^ 2 * y) + z.im * (z.im / ‖z‖ ^ 2 * y) =
          (z.re ^ 2 + z.im ^ 2) / ‖z‖ ^ 2 * y := by ring
      rw [this, ← hsq, div_self (by positivity), one_mul]
    have halg : fluxIntegrand ρ L aT aH z + y * (deriv (innerCutoff ρ) ‖z‖ / ‖z‖) =
        deriv (innerCutoff ρ) ‖z‖ / ‖z‖ * (z.re * (aH z + z.re / ‖z‖ ^ 2 * y) - z.im * (aT z - z.im / ‖z‖ ^ 2 * y)) := by
      simp only [fluxIntegrand, hd]
      linear_combination -(deriv (innerCutoff ρ) ‖z‖ / ‖z‖) * key
    rw [halg]
    refine (abs_div_norm_mul_sub_le z).trans ?_
    by_cases hf : deriv (innerCutoff ρ) ‖z‖ = 0
    · simp [hf]; linarith
    have hr1 : ρ / 2 ≤ ‖z‖ := by
      by_contra h; exact hf (deriv_innerCutoff_eq_zero hρ (Or.inl (by linarith)))
    have hr2 : ‖z‖ ≤ 3 * ρ / 4 := by
      by_contra h; exact hf (deriv_innerCutoff_eq_zero hρ (Or.inr (by linarith)))
    have hb : z ∈ ball (0 : ℂ) ρ := by simp; linarith
    rw [Set.indicator_of_mem hb]
    have e := htip z hz h12
    have hpow : ‖z‖ ^ (1 / 10 : ℝ) ≤ ρ ^ (1 / 10 : ℝ) := Real.rpow_le_rpow hn.le (by linarith) (by norm_num)
    have hinv : 1 / ‖z‖ ≤ 2 / ρ := by rw [div_le_div_iff₀ hn hρ]; linarith
    have e2 : Ct * ‖z‖ ^ (1 / 10 : ℝ) / ‖z‖ ≤ Ct * ρ ^ (1 / 10 : ℝ) * (2 / ρ) := by
      calc Ct * ‖z‖ ^ (1 / 10 : ℝ) / ‖z‖ = Ct * ‖z‖ ^ (1 / 10 : ℝ) * (1 / ‖z‖) := by ring
        _ ≤ Ct * ρ ^ (1 / 10 : ℝ) * (2 / ρ) := by gcongr
    have e3 : |aH z + z.re / ‖z‖ ^ 2 * y| + |aT z - z.im / ‖z‖ ^ 2 * y| ≤
        Ct * ρ ^ (1 / 10 : ℝ) * (2 / ρ) := by linarith
    calc |deriv (innerCutoff ρ) ‖z‖| * (|aH z + z.re / ‖z‖ ^ 2 * y| + |aT z - z.im / ‖z‖ ^ 2 * y|)
        ≤ 4 * K / ρ * (Ct * ρ ^ (1 / 10 : ℝ) * (2 / ρ)) :=
          mul_le_mul (abs_deriv_innerCutoff_le hρ hK _) e3 (by positivity) (by positivity)
      _ ≤ _ := by linarith
  · have hf1 : deriv (innerCutoff ρ) ‖z‖ = 0 := deriv_innerCutoff_eq_zero hρ (Or.inr (by linarith))
    have hd : deriv (annularCutoff ρ L) ‖z‖ = deriv (outerCutoff L) ‖z‖ := deriv_annularCutoff_eq_outer_of_lt hρ (by linarith)
    simp only [fluxIntegrand, hd, hf1, zero_div, mul_zero, add_zero]
    refine (abs_div_norm_mul_sub_le z).trans ?_
    by_cases hL' : L ≤ ‖z‖
    · rw [Set.indicator_of_mem (show z ∈ {z : ℂ | L ≤ ‖z‖} from hL')]
      have := mul_le_mul_of_nonneg_right (abs_deriv_outerCutoff_le (L := L) hK ‖z‖)
        (by positivity : (0 : ℝ) ≤ |aH z| + |aT z|)
      linarith
    · rw [deriv_outerCutoff_eq_zero (Or.inl (by linarith))]; simp; linarith

end FluxCutoffIntegration
end MonopoleEquations
