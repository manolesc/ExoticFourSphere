import MonopoleEquations.NeckSplicingLimits.ChartExtendByZero
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace PointMassConcentration

def clampedTent (x₀ : RealFourSpace) (c δ : ℝ) (x : RealFourSpace) : ℝ := max 0 (min 1 (c - ‖x - x₀‖ / δ))

theorem continuous_clampedTent (x₀ : RealFourSpace) (c δ : ℝ) : Continuous (clampedTent x₀ c δ) :=
  continuous_const.max (continuous_const.min
    (continuous_const.sub ((continuous_id.sub continuous_const).norm.div_const δ)))

theorem clampedTent_nonneg (x₀ : RealFourSpace) (c δ : ℝ) (x : RealFourSpace) : 0 ≤ clampedTent x₀ c δ x := le_max_left _ _

theorem clampedTent_le_one (x₀ : RealFourSpace) (c δ : ℝ) (x : RealFourSpace) : clampedTent x₀ c δ x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem clampedTent_self (x₀ : RealFourSpace) {c : ℝ} (hc : 1 ≤ c) (δ : ℝ) : clampedTent x₀ c δ x₀ = 1 := by
  simp [clampedTent, hc]

theorem clampedTent_eq_zero_of_le_norm_sub {x₀ x : RealFourSpace} {c δ : ℝ} (hδ : 0 < δ) (hx : c * δ ≤ ‖x - x₀‖) : clampedTent x₀ c δ x = 0 := by
  have : c - ‖x - x₀‖ / δ ≤ 0 := by
    rw [sub_nonpos, le_div_iff₀ hδ]; exact hx
  unfold clampedTent
  exact max_eq_left ((min_le_right _ _).trans this)

theorem clampedTent_eq_one_of_norm_sub_le {x₀ x : RealFourSpace} {c δ : ℝ} (hδ : 0 < δ) (hx : ‖x - x₀‖ ≤ (c - 1) * δ) : clampedTent x₀ c δ x = 1 := by
  have : 1 ≤ c - ‖x - x₀‖ / δ := by
    have : ‖x - x₀‖ / δ ≤ c - 1 := by rw [div_le_iff₀ hδ]; exact hx
    linarith
  unfold clampedTent
  rw [min_eq_left this]; simp

theorem tsupport_clampedTent_subset_closedBall {x₀ : RealFourSpace} {c δ : ℝ} (hδ : 0 < δ) :
    tsupport (clampedTent x₀ c δ) ⊆ closedBall x₀ (c * δ) := by
  refine closure_minimal (fun x hx => ?_) isClosed_closedBall
  by_contra h
  rw [mem_closedBall, not_le, dist_eq_norm] at h
  exact hx (clampedTent_eq_zero_of_le_norm_sub hδ h.le)

theorem abs_integral_mul_le_of_tsupport_subset_closedBall {u' : RealFourSpace → ℝ} {x₀ : RealFourSpace} {r₀ C ρ : ℝ} (hC : ∀ x ∈ closedBall x₀ r₀, ‖u' x‖ ≤ C)
    (hρ : 0 ≤ ρ) (hρr : ρ ≤ r₀) {Ψ : RealFourSpace → ℝ} (hΨ0 : ∀ x, 0 ≤ Ψ x) (hΨ1 : ∀ x, Ψ x ≤ 1)
    (hs : tsupport Ψ ⊆ closedBall x₀ ρ) :
    |∫ x, Ψ x * u' x| ≤ C * (ρ ^ 4 * volume.real (ball (0 : RealFourSpace) 1)) := by
  have h1 : ∫ x, Ψ x * u' x = ∫ x in closedBall x₀ ρ, Ψ x * u' x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro x hx
    have : Ψ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hs h)
    simp [this]
  rw [h1, ← Real.norm_eq_abs]
  have hv : volume.real (closedBall x₀ ρ) = ρ ^ 4 * volume.real (ball (0 : RealFourSpace) 1) := by
    rw [Measure.addHaar_real_closedBall volume x₀ hρ]; simp
  rw [← hv]
  refine norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top fun x hx => ?_
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hΨ0 x)]
  have := hC x (closedBall_subset_closedBall hρr hx)
  calc Ψ x * ‖u' x‖ ≤ 1 * ‖u' x‖ := by gcongr; exact hΨ1 x
    _ ≤ C := by linarith

theorem setIntegral_ball_le_integral_clampedTent_mul {u : RealFourSpace → ℝ} {x₀ : RealFourSpace} {δ : ℝ} (hδ : 0 < δ)
    (hu : ContinuousOn u (closedBall x₀ (2 * δ))) (hu0 : ∀ x ∈ closedBall x₀ (2 * δ), 0 ≤ u x) :
    ∫ x in ball x₀ δ, u x ≤ ∫ x, clampedTent x₀ 2 δ x * u x := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall x₀ (2 * δ)) (μ := volume)
    (f := fun x => clampedTent x₀ 2 δ x * u x) (fun x hx => by
    rw [mem_closedBall, not_le, dist_eq_norm] at hx
    rw [clampedTent_eq_zero_of_le_norm_sub hδ hx.le, zero_mul])]
  have h1 : ∫ x in ball x₀ δ, u x = ∫ x in ball x₀ δ, clampedTent x₀ 2 δ x * u x := by
    refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
    rw [mem_ball, dist_eq_norm] at hx
    rw [clampedTent_eq_one_of_norm_sub_le hδ (by linarith), one_mul]
  rw [h1]
  have hc : ContinuousOn (fun x => clampedTent x₀ 2 δ x * u x) (closedBall x₀ (2 * δ)) :=
    (continuous_clampedTent x₀ 2 δ).continuousOn.mul hu
  refine setIntegral_mono_set (hc.integrableOn_compact (isCompact_closedBall _ _)) ?_ ?_
  · refine (ae_restrict_iff' measurableSet_closedBall).2 (Eventually.of_forall fun x hx => ?_)
    exact mul_nonneg (clampedTent_nonneg _ _ _ _) (hu0 x hx)
  · exact Eventually.of_forall fun x hx => closedBall_subset_closedBall (by linarith)
      (ball_subset_closedBall hx)

theorem integral_clampedTent_mul_le_setIntegral_ball {u : RealFourSpace → ℝ} {x₀ : RealFourSpace} {δ : ℝ} (hδ : 0 < δ)
    (hu : ContinuousOn u (closedBall x₀ δ)) (hu0 : ∀ x ∈ closedBall x₀ δ, 0 ≤ u x) :
    ∫ x, clampedTent x₀ 1 δ x * u x ≤ ∫ x in ball x₀ δ, u x := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball x₀ δ) (fun x hx => by
    rw [mem_ball, not_lt, dist_eq_norm] at hx
    rw [clampedTent_eq_zero_of_le_norm_sub hδ (by linarith), zero_mul])]
  have hi : IntegrableOn u (ball x₀ δ) :=
    (hu.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hc : ContinuousOn (fun x => clampedTent x₀ 1 δ x * u x) (closedBall x₀ δ) :=
    (continuous_clampedTent x₀ 1 δ).continuousOn.mul hu
  refine setIntegral_mono_on ((hc.integrableOn_compact (isCompact_closedBall _ _)).mono_set
    ball_subset_closedBall) hi measurableSet_ball fun x hx => ?_
  have h0 := hu0 x (ball_subset_closedBall hx)
  calc clampedTent x₀ 1 δ x * u x ≤ 1 * u x := by gcongr; exact clampedTent_le_one _ _ _ _
    _ = u x := one_mul _

end PointMassConcentration
end MonopoleEquations
