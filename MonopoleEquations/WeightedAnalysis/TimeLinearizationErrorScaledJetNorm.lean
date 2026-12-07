import MonopoleEquations.WeightedAnalysis.MultiplicationParamDeriv
open scoped Topology ContDiff RealInnerProductSpace
open Set Filter
noncomputable section
namespace MonopoleEquations
namespace SmoothFamilyMultiplicationOperator
open WeightedPuncturedPlane

theorem exists_scaledJetNormSq_timeLinearizationError_le {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (hr : ∀ z, 0 ≤ slowWeight z)
    (hl : ∀ z, 0 < lengthScale z) {p : ℝ} {B : ℝ → ℂ → A} (hB : IsScaledDerivBoundedFamily p B) (k : ℕ) (t : ℝ) :
    ∃ D, 0 ≤ D ∧ ∀ h : ℝ, |h| ≤ 1 → ∀ z ∈ originComplement,
      scaledJetNormSq k (timeLinearizationError (fun q : ℝ × ℂ => B q.1 q.2) t h) z ≤ D * h ^ 4 * slowWeight z ^ (2 * p) := by
  obtain ⟨C0, hC0⟩ := hB.scaledJetNormSq_iteratedDeriv_le 2 k (|t| + 1)
  refine ⟨((k : ℝ) + 1) * max C0 0, by positivity, fun h hh z hz => ?_⟩
  have hX0 : 0 ≤ max C0 0 * slowWeight z ^ (2 * p) := mul_nonneg (le_max_right _ _) (Real.rpow_nonneg (hr z) _)
  have hX : ∀ s ∈ Metric.closedBall t |h|,
      scaledJetNormSq k (fun w => timeDeriv (timeDeriv fun q : ℝ × ℂ => B q.1 q.2) (s, w)) z ≤ max C0 0 * slowWeight z ^ (2 * p) := by
    intro s hs
    have hs' : |s| ≤ |t| + 1 := by
      rw [Metric.mem_closedBall, Real.dist_eq] at hs
      have := abs_sub_abs_le_abs_sub s t
      linarith
    have he : (fun w => timeDeriv (timeDeriv fun q : ℝ × ℂ => B q.1 q.2) (s, w)) =ᶠ[𝓝 z]
        fun w => iteratedDeriv 2 (fun r => B r w) s := by
      filter_upwards [isOpen_puncturedPlane.mem_nhds hz] with w hw
      exact (congrFun (iteratedDeriv_slice_eq_timeDeriv_iterate isOpen_puncturedPlane hw 2 (fun q : ℝ × ℂ => B q.1 q.2) hB.contDiffOn) s).symm
    rw [scaledJetNormSq_congr he]
    exact (hC0 s hs' z hz).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (hr z) _))
  have hterm : ∀ j ∈ Finset.range (k + 1),
      (lengthScale z ^ j * ‖iteratedFDeriv ℝ j (timeLinearizationError (fun q : ℝ × ℂ => B q.1 q.2) t h) z‖) ^ 2 ≤
        max C0 0 * slowWeight z ^ (2 * p) * h ^ 4 := by
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hlj : 0 < lengthScale z ^ j := pow_pos (hl z) j
    have hb := norm_iteratedFDeriv_timeLinearizationError_le isOpen_puncturedPlane j A (fun q : ℝ × ℂ => B q.1 q.2) hB.contDiffOn z hz t h
      (√(max C0 0 * slowWeight z ^ (2 * p)) / lengthScale z ^ j) fun s hs => by
        have h1 := (le_abs_self _).trans (Real.abs_le_sqrt ((sq_lengthScale_pow_mul_norm_iteratedFDeriv_le hjk _ z).trans (hX s hs)))
        rw [le_div_iff₀ hlj]
        linarith [h1, mul_comm (lengthScale z ^ j)
          ‖iteratedFDeriv ℝ j (fun w => timeDeriv (timeDeriv fun q : ℝ × ℂ => B q.1 q.2) (s, w)) z‖]
    have h2 : lengthScale z ^ j * ‖iteratedFDeriv ℝ j (timeLinearizationError (fun q : ℝ × ℂ => B q.1 q.2) t h) z‖ ≤
        √(max C0 0 * slowWeight z ^ (2 * p)) * h ^ 2 := by
      calc _ ≤ lengthScale z ^ j * (√(max C0 0 * slowWeight z ^ (2 * p)) / lengthScale z ^ j * h ^ 2) :=
            mul_le_mul_of_nonneg_left hb hlj.le
        _ = _ := by field_simp
    calc _ ≤ (√(max C0 0 * slowWeight z ^ (2 * p)) * h ^ 2) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h2 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt hX0]; ring
  unfold scaledJetNormSq
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast; ring

end SmoothFamilyMultiplicationOperator
end MonopoleEquations
