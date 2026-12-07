import MonopoleEquations.WeightedAnalysis.FamilyTimeDerivative
open scoped Topology ContDiff
open Set Filter
noncomputable section
namespace MonopoleEquations
namespace SmoothFamilyMultiplicationOperator

theorem norm_timeLinearizationError_le {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {U : Set ℂ} {G : ℝ × ℂ → V}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G (univ ×ˢ U)) {x : ℂ} (hx : x ∈ U) (t h M : ℝ)
    (hM : ∀ s ∈ Metric.closedBall t |h|, ‖timeDeriv (timeDeriv G) (s, x)‖ ≤ M) :
    ‖timeLinearizationError G t h x‖ ≤ M * h ^ 2 := by
  have hts : t ∈ Metric.closedBall t |h| := Metric.mem_closedBall_self (abs_nonneg h)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM t hts)
  have hths : t + h ∈ Metric.closedBall t |h| := by
    rw [Metric.mem_closedBall, Real.dist_eq, add_sub_cancel_left]
  have hd1 : ∀ r ∈ Metric.closedBall t |h|, ‖timeDeriv G (r, x) - timeDeriv G (t, x)‖ ≤ M * |h| := by
    intro r hr
    have hder : ∀ s ∈ Metric.closedBall t |h|, HasDerivWithinAt (fun s => timeDeriv G (s, x))
        (timeDeriv (timeDeriv G) (s, x)) (Metric.closedBall t |h|) s :=
      fun s _ => (hasDerivAt_slice_timeDeriv hU (contDiffOn_timeDeriv hU hG) hx s).hasDerivWithinAt
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f' := fun s => timeDeriv (timeDeriv G) (s, x))
      hder hM (convex_closedBall t |h|) hts hr
    refine this.trans (mul_le_mul_of_nonneg_left ?_ hM0)
    rw [Metric.mem_closedBall, Real.dist_eq] at hr
    rwa [Real.norm_eq_abs]
  have hder : ∀ r ∈ Metric.closedBall t |h|, HasDerivWithinAt (fun r => G (r, x) - r • timeDeriv G (t, x))
      (timeDeriv G (r, x) - timeDeriv G (t, x)) (Metric.closedBall t |h|) r := fun r _ => by
    have := (hasDerivAt_slice_timeDeriv hU hG hx r).sub ((hasDerivAt_id' r).smul_const (timeDeriv G (t, x)))
    rw [one_smul] at this
    exact this.hasDerivWithinAt
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hd1 (convex_closedBall t _) hts hths
  rw [add_sub_cancel_left, Real.norm_eq_abs] at this
  calc ‖timeLinearizationError G t h x‖ = ‖G (t + h, x) - (t + h) • timeDeriv G (t, x) - (G (t, x) - t • timeDeriv G (t, x))‖ := by
        congr 1; simp only [timeLinearizationError, add_smul]; abel
    _ ≤ M * |h| * |h| := this
    _ = M * h ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

theorem norm_iteratedFDeriv_timeLinearizationError_le {U : Set ℂ} (hU : IsOpen U) (j : ℕ) : ∀ (V : Type) [NormedAddCommGroup V]
    [NormedSpace ℝ V] (G : ℝ × ℂ → V), ContDiffOn ℝ ∞ G (univ ×ˢ U) → ∀ x ∈ U, ∀ t h M : ℝ,
    (∀ s ∈ Metric.closedBall t |h|, ‖iteratedFDeriv ℝ j (fun w => timeDeriv (timeDeriv G) (s, w)) x‖ ≤ M) →
    ‖iteratedFDeriv ℝ j (timeLinearizationError G t h) x‖ ≤ M * h ^ 2 := by
  induction j with
  | zero =>
    intro V _ _ G hG x hx t h M hM
    rw [norm_iteratedFDeriv_zero]
    exact norm_timeLinearizationError_le hU hG hx t h M fun s hs => by simpa [norm_iteratedFDeriv_zero] using hM s hs
  | succ j ih =>
    intro V _ _ G hG x hx t h M hM
    rw [← norm_iteratedFDeriv_fderiv]
    have heq : fderiv ℝ (timeLinearizationError G t h) =ᶠ[𝓝 x] timeLinearizationError (spaceFderiv G) t h := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact fderiv_timeLinearizationError hU hG hy t h
    rw [(heq.iteratedFDeriv ℝ j).eq_of_nhds]
    refine ih (ℂ →L[ℝ] V) (spaceFderiv G) (contDiffOn_spaceFderiv hU hG) x hx t h M fun s hs => ?_
    have h2 : (fun w => timeDeriv (timeDeriv (spaceFderiv G)) (s, w)) =ᶠ[𝓝 x] fderiv ℝ (fun w => timeDeriv (timeDeriv G) (s, w)) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      rw [timeDeriv_timeDeriv_spaceFderiv_comm hU hG (z := (s, y)) hy]
      exact (hasFDerivAt_slice_spaceFderiv hU (contDiffOn_timeDeriv hU (contDiffOn_timeDeriv hU hG)) hy s).fderiv.symm
    rw [(h2.iteratedFDeriv ℝ j).eq_of_nhds, norm_iteratedFDeriv_fderiv]
    exact hM s hs

end SmoothFamilyMultiplicationOperator
end MonopoleEquations
