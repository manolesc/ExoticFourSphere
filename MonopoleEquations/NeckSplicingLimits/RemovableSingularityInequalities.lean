import MonopoleEquations.NeckSplicingLimits.RemovableSingularityLocalBounds
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace PunctureDecayEstimates

theorem norm_le_sqrt_div_sq_of_sq_le_div_pow_four {W : Type} [NormedAddCommGroup W] {u : RealFourSpace → W} {z : RealFourSpace} {M r1 : ℝ}
    (h1 : ∀ y, 0 < ‖y - z‖ → ‖y - z‖ ≤ r1 → ‖u y‖ ^ 2 ≤ M / ‖y - z‖ ^ 4) :
    ∀ y, 0 < ‖y - z‖ → ‖y - z‖ ≤ r1 → ‖u y‖ ≤ √M / ‖y - z‖ ^ 2 := by
  intro y hy hyr
  have h := Real.sqrt_le_sqrt (h1 y hy hyr)
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_div' _ (by positivity),
    show ‖y - z‖ ^ 4 = (‖y - z‖ ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)] at h
  exact h

theorem firstOrderOperator_zero_conn_eq_sub {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] (γ : Fin 4 → W →L[ℝ] W') (e : Frame)
    (b : RealFourSpace → W →L[ℝ] W') (h : RealFourSpace → W') (u : RealFourSpace → W) (x : RealFourSpace) (hx : firstOrderOperatorWithPotential e γ b u x = h x) :
    covariantFirstOrderOperator e (0 : Connection W) γ u x = h x - b x (u x) := by
  rw [← hx]
  simp [covariantFirstOrderOperator, covariantDerivAlong, firstOrderOperatorWithPotential]

theorem le_div_sq_of_forall_small_le {X C m Q r : ℝ} (hr : 0 < r)
    (h : ∀ a, 0 < a → a < r → X ≤ C * (m * (a / r) ^ (1 / 4 : ℝ) + Q) / r ^ 2) :
    X ≤ C * Q / r ^ 2 := by
  have hc : Continuous (fun a : ℝ => C * (m * (a / r) ^ (1 / 4 : ℝ) + Q) / r ^ 2) := by
    have := Real.continuous_rpow_const (q := (1 / 4 : ℝ)) (by norm_num)
    exact (continuous_const.mul ((continuous_const.mul (this.comp (continuous_id.div_const r))).add
      continuous_const)).div_const _
  have hT := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have h0 : C * (m * (0 / r) ^ (1 / 4 : ℝ) + Q) / r ^ 2 = C * Q / r ^ 2 := by
    simp
  rw [h0] at hT
  refine ge_of_tendsto hT ?_
  filter_upwards [Ioo_mem_nhdsGT hr] with a ha
  exact h a ha.1 ha.2

theorem mul_le_div_of_mul_le {c t ε r : ℝ} (hr : 0 < r) (ht : 0 ≤ t) (hc : c * r ≤ ε) : c * t ≤ ε * t / r := by
  rw [le_div_iff₀ hr]; nlinarith

theorem one_le_rpow_of_le_one_of_nonpos {r p : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hp : p ≤ 0) : 1 ≤ r ^ p :=
  Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr hr1 hp

theorem rpow_two_sub_four {r : ℝ} (hr : 0 < r) : r ^ ((2 : ℝ) - 4) = 1 / r ^ 2 := by
  rw [show (2 : ℝ) - 4 = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr.le, Real.rpow_natCast]
  ring

end PunctureDecayEstimates
end MonopoleEquations
