import MonopoleEquations.BubbleTreeModels.EnergyMeasureConvergence
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion Uniformity
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace EnergyMeasureConvergence

theorem integral_eq_abs_det_mul_integral_comp (f : RealFourSpace →L[ℝ] RealFourSpace) (hf : f.det ≠ 0) (c : RealFourSpace) (F : RealFourSpace → ℝ) :
    ∫ u, F u = |f.det| * ∫ w, F (c + f w) := by
  obtain ⟨L, rfl⟩ : ∃ L : RealFourSpace ≃L[ℝ] RealFourSpace, (L : RealFourSpace →L[ℝ] RealFourSpace) = f :=
    ⟨(LinearMap.equivOfDetNeZero (f : RealFourSpace →ₗ[ℝ] RealFourSpace) hf).toContinuousLinearEquiv, by ext; rfl⟩
  have h := integral_comp_add_linearEquiv L c F
  simp only [ContinuousLinearEquiv.coe_coe] at h ⊢
  rw [h, ← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.2 hf), one_mul]

theorem mul_star_eq_one_and_star_mul_eq_one {p : ℍ} (hp : ‖p‖ = 1) : p * star p = 1 ∧ star p * p = 1 := by
  have h : Quaternion.normSq p = 1 := by rw [Quaternion.normSq_eq_norm_mul_self, hp, one_mul]
  refine ⟨?_, ?_⟩
  · rw [Quaternion.self_mul_star, h, Quaternion.coe_one]
  · rw [Quaternion.star_mul_self, h, Quaternion.coe_one]

theorem norm_eq_one_of_mem_unitary {r s : ℕ} {x : SpinGaugeMonoid r s} (hx : x ∈ unitary (SpinGaugeMonoid r s)) : ‖x.1‖ = 1 ∧ ‖x.2.1‖ = 1 := by
  have h : star x * x = 1 := hx.1
  have h1 : star x.1 * x.1 = 1 := congrArg Prod.fst h
  have h2 : star x.2.1 * x.2.1 = 1 := congrArg (fun y => y.2.1) h
  have key : ∀ p : ℍ, star p * p = 1 → ‖p‖ = 1 := fun p hp => by
    rw [Quaternion.star_mul_self, ← Quaternion.coe_one, Quaternion.coe_inj,
      Quaternion.normSq_eq_norm_mul_self] at hp
    nlinarith [norm_nonneg p]
  exact ⟨key _ h1, key _ h2⟩

theorem leftRightMulCLM_inverse [Fact LeftRightMulIsDoubleCover] {p q : ℍ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    (leftRightMulCLM p q).inverse = leftRightMulCLM (star p) (star q) := by
  have hA := (‹Fact LeftRightMulIsDoubleCover›).out
  refine ContinuousLinearMap.inverse_eq ?_ ?_
  · have := hA.1 p q (star p) (star q)
    rw [(mul_star_eq_one_and_star_mul_eq_one hp).1, (mul_star_eq_one_and_star_mul_eq_one hq).1, hA.2.1] at this
    exact this.symm
  · have := hA.1 (star p) (star q) p q
    rw [(mul_star_eq_one_and_star_mul_eq_one hp).2, (mul_star_eq_one_and_star_mul_eq_one hq).2, hA.2.1] at this
    exact this.symm

theorem norm_leftRightMulCLM_apply [Fact LeftRightMulIsDoubleCover] {p q : ℍ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (v : RealFourSpace) : ‖leftRightMulCLM p q v‖ = ‖v‖ :=
  ((‹Fact LeftRightMulIsDoubleCover›).out.2.2.1 p q hp hq).1 v

theorem leftRightMulCLM_det [Fact LeftRightMulIsDoubleCover] {p q : ℍ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) : (leftRightMulCLM p q).det = 1 :=
  ((‹Fact LeftRightMulIsDoubleCover›).out.2.2.1 p q hp hq).2.1

def plateauFunction (ρ : ℝ) (w : RealFourSpace) : ℝ := min 1 (max 0 (ρ + 1 - ‖w‖))

theorem continuous_plateauFunction (ρ : ℝ) : Continuous (plateauFunction ρ) := by unfold plateauFunction; fun_prop

theorem plateauFunction_eq_zero_of_lt_norm (ρ : ℝ) {w : RealFourSpace} (hw : ρ + 1 < ‖w‖) : plateauFunction ρ w = 0 := by
  unfold plateauFunction
  rw [max_eq_left (by linarith)]; simp

theorem hasCompactSupport_plateauFunction (ρ : ℝ) : HasCompactSupport (plateauFunction ρ) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : RealFourSpace) (ρ + 1)) fun w hw => plateauFunction_eq_zero_of_lt_norm ρ (by
    simpa [mem_closedBall, dist_zero_right, not_le] using hw)

theorem plateauFunction_nonneg (ρ : ℝ) (w : RealFourSpace) : 0 ≤ plateauFunction ρ w := by
  unfold plateauFunction; exact le_min zero_le_one (le_max_left _ _)

theorem plateauFunction_eq_one_of_norm_le (ρ : ℝ) {w : RealFourSpace} (hw : ‖w‖ ≤ ρ) : plateauFunction ρ w = 1 := by
  unfold plateauFunction
  rw [max_eq_right (by linarith)]
  exact min_eq_left (by linarith)

theorem eventually_half_mul_norm_le_norm_apply {κ : Type} {l' : Filter κ} {G : κ → RealFourSpace →L[ℝ] RealFourSpace} {G0 : RealFourSpace →L[ℝ] RealFourSpace} {c : ℝ} (hc : 0 < c)
    (hG : Tendsto G l' (𝓝 G0)) (h0 : ∀ v, ‖G0 v‖ = c * ‖v‖) :
    ∀ᶠ n in l', ∀ v, c / 2 * ‖v‖ ≤ ‖G n v‖ := by
  filter_upwards [hG.eventually (Metric.ball_mem_nhds G0 (half_pos hc))] with n hn v
  have h1 : ‖(G n - G0) v‖ ≤ c / 2 * ‖v‖ := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [← dist_eq_norm]; exact (Metric.mem_ball.1 hn).le
  have h2 : ‖G0 v‖ ≤ ‖G n v‖ + ‖(G n - G0) v‖ := by
    have : G0 v = G n v - (G n - G0) v := by simp
    rw [this]; exact norm_sub_le _ _
  rw [h0] at h2
  linarith

end EnergyMeasureConvergence
end MonopoleEquations
