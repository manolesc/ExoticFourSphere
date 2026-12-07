import MonopoleEquations.LinearizationLimits.WordSpanProjectorThickening
open scoped ContDiff Topology RealInnerProductSpace Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SubsolutionSupBound

theorem frameSumSecondDeriv_eq_divCovariantDeriv_add [Fact FrameSumSecondDerivRules] [Fact LocalMaxAndSecondDerivInCoordinates] {e : Frame} {U : Set RealFourSpace} {v : RealFourSpace → ℝ}
    (he : e.IsSmoothOn U) (hv : ContDiffOn ℝ ∞ v U) {x : RealFourSpace} (hx : x ∈ U) :
    frameSumSecondDeriv e v x = divCovariantDeriv e (0 : Connection ℝ) v x + ∑ i, ∑ k, e.connectionCoeff i i k x * e.directionalDeriv k v x := by
  have hL := (@Fact.out FrameSumSecondDerivRules _ e U he).2.2.2 v hv x hx
  have hca : ContDiffAt ℝ 2 v x :=
    (hv.contDiffAt (he.isOpen.mem_nhds hx)).of_le (show (2 : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)
  have hM := (@Fact.out LocalMaxAndSecondDerivInCoordinates _).traceSecondCovariantDeriv_eq_sum_fderiv (A := ℝ) he x hx hca
  rw [hL, hM, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_sub, map_sum, map_smul, smul_eq_mul, Frame.directionalDeriv]
  ring

theorem neg_le_frameSumSecondDeriv_normSq_of_inner_ge [Fact ScalarIdentities] [Fact FrameSumSecondDerivRules] [Fact LocalMaxAndSecondDerivInCoordinates] [Fact CovariantDerivCommutatorIdentities] {W : Type}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] {e : Frame} {U : Set RealFourSpace} {Γ : Connection W}
    {u : RealFourSpace → W} (he : e.IsSmoothOn U) (hΓ : Γ.IsMetricOn U) (hu : ContDiffOn ℝ ∞ u U) {x : RealFourSpace}
    (hx : x ∈ U) {Λ C : ℝ} (hΛ : ∀ i k, |e.connectionCoeff i i k x| ≤ Λ)
    (hC : -(C * (1 + ‖u x‖ ^ 2)) ≤ ⟪divCovariantDeriv e Γ u x, u x⟫) :
    -((2 * |C| + 128 * Λ ^ 2) * (1 + ‖u x‖ ^ 2)) ≤ frameSumSecondDeriv e (fun y => ‖u y‖ ^ 2) x := by
  have hv : ContDiffOn ℝ ∞ (fun y => ‖u y‖ ^ 2) U := hu.norm_sq ℝ
  rw [frameSumSecondDeriv_eq_divCovariantDeriv_add he hv hx, (@Fact.out ScalarIdentities _).traceSecondCovariantDeriv_normSq he hΓ hu x hx]
  have hcc := ((@Fact.out CovariantDerivCommutatorIdentities _) W e U Γ u he hΓ.contDiffOn hu).2.2 hΓ x hx
  set a := ‖u x‖ with ha
  set g := ‖covariantDeriv e Γ u x‖ with hg
  have ha0 : 0 ≤ a := norm_nonneg _
  have hg0 : 0 ≤ g := norm_nonneg _
  have hΛ0 : 0 ≤ Λ := (abs_nonneg _).trans (hΛ 0 0)
  have hd : ∀ k, |e.directionalDeriv k (fun y => ‖u y‖ ^ 2) x| ≤ 2 * a * g := by
    intro k
    rw [hcc.1 k, abs_mul, abs_two, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_) zero_le_two
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (covariantDeriv e Γ u x) k) ha0
  have hterm : ∀ i k, -(Λ * (2 * a * g)) ≤ e.connectionCoeff i i k x * e.directionalDeriv k (fun y => ‖u y‖ ^ 2) x := by
    intro i k
    have h1 : |e.connectionCoeff i i k x * e.directionalDeriv k (fun y => ‖u y‖ ^ 2) x| ≤ Λ * (2 * a * g) := by
      rw [abs_mul]
      exact mul_le_mul (hΛ i k) (hd k) (abs_nonneg _) hΛ0
    linarith [neg_abs_le (e.connectionCoeff i i k x * e.directionalDeriv k (fun y => ‖u y‖ ^ 2) x)]
  have hsum : -(16 * (Λ * (2 * a * g))) ≤
      ∑ i, ∑ k, e.connectionCoeff i i k x * e.directionalDeriv k (fun y => ‖u y‖ ^ 2) x := by
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hterm i k
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    push_cast at this
    linarith
  have hCa : -(|C| * (1 + a ^ 2)) ≤ -(C * (1 + a ^ 2)) := by
    have : C * (1 + a ^ 2) ≤ |C| * (1 + a ^ 2) :=
      mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    linarith
  have hsq : 0 ≤ 2 * (g - 8 * Λ * a) ^ 2 := by positivity
  have hΛa : 0 ≤ 128 * Λ ^ 2 := by positivity
  nlinarith

end SubsolutionSupBound
end MonopoleEquations
