import MonopoleEquations.NeckSplicingLimits.ClampedTentFunction
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace PointMassConcentration

theorem massConcentratesAt_of_tendsto_integral_mul {ι : Type} {l : Filter ι} {u : ι → RealFourSpace → ℝ} {u' : RealFourSpace → ℝ} {x₀ : RealFourSpace} {r₀ Mq : ℝ}
    (hr₀ : 0 < r₀)
    (hu : ∀ᶠ n in l, ContinuousOn (u n) (closedBall x₀ r₀) ∧ ∀ x ∈ closedBall x₀ r₀, 0 ≤ u n x)
    (hu' : ContinuousOn u' (closedBall x₀ r₀))
    (hlim : ∀ ρ, 0 < ρ → ρ < r₀ → ∀ Ψ : RealFourSpace → ℝ, Continuous Ψ → tsupport Ψ ⊆ closedBall x₀ ρ →
      Tendsto (fun n => ∫ x, Ψ x * u n x) l (𝓝 ((∫ x, Ψ x * u' x) + Mq * Ψ x₀))) :
    MassConcentratesAt l u (fun _ => x₀) (fun _ => 1) Mq := by
  intro η hη
  obtain ⟨C, hC⟩ := (isCompact_closedBall x₀ r₀).exists_bound_of_continuousOn hu'
  set V := volume.real (ball (0 : RealFourSpace) 1) with hVdef
  have hV : 0 ≤ V := measureReal_nonneg
  set C' := max C 0 with hC'def
  have hC' : ∀ x ∈ closedBall x₀ r₀, ‖u' x‖ ≤ C' := fun x hx => (hC x hx).trans (le_max_left _ _)
  have hC'0 : 0 ≤ C' := le_max_right _ _
  have hK : 0 < C' * V + 1 := by positivity
  set κ := η / (4 * (C' * V + 1)) with hκ
  have hκ0 : 0 < κ := by positivity
  set δ₀ := min (r₀ / 4) (min (1 / 2) κ) with hδ₀def
  have hδ₀ : 0 < δ₀ := lt_min (by positivity) (lt_min (by norm_num) hκ0)
  refine ⟨δ₀, hδ₀, fun δ hδ => ?_⟩
  obtain ⟨hδ0, hδle⟩ := hδ
  have hδ1 : δ ≤ r₀ / 4 := hδle.trans (min_le_left _ _)
  have hδ2 : δ ≤ 1 / 2 := hδle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ3 : δ ≤ κ := hδle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have h2δ : 2 * δ < r₀ := by linarith
  have hsmall : ∀ ρ, 0 ≤ ρ → ρ ≤ 2 * δ → C' * (ρ ^ 4 * V) ≤ η / 2 := by
    intro ρ h0 h1
    have hρ1 : ρ ≤ 1 := by linarith
    have hp : ρ ^ 4 ≤ ρ := pow_le_of_le_one h0 hρ1 (by norm_num)
    have hρκ : ρ ≤ 2 * κ := by linarith
    have hkey : 2 * κ * (C' * V + 1) = η / 2 := by rw [hκ]; field_simp; ring
    calc C' * (ρ ^ 4 * V) ≤ C' * (ρ * V) := by gcongr
      _ = ρ * (C' * V) := by ring
      _ ≤ (2 * κ) * (C' * V + 1) := by
          apply mul_le_mul hρκ (by linarith) (by positivity) (by positivity)
      _ = η / 2 := hkey
  have ts2 : tsupport (clampedTent x₀ 2 δ) ⊆ closedBall x₀ (2 * δ) := tsupport_clampedTent_subset_closedBall hδ0
  have ts1 : tsupport (clampedTent x₀ 1 δ) ⊆ closedBall x₀ δ := by
    simpa using tsupport_clampedTent_subset_closedBall (x₀ := x₀) (c := 1) hδ0
  have hup := hlim (2 * δ) (by positivity) h2δ (clampedTent x₀ 2 δ) (continuous_clampedTent _ _ _) ts2
  have hlo := hlim δ hδ0 (by linarith) (clampedTent x₀ 1 δ) (continuous_clampedTent _ _ _) ts1
  have bup := abs_integral_mul_le_of_tsupport_subset_closedBall hC' (by positivity) h2δ.le (clampedTent_nonneg x₀ 2 δ) (clampedTent_le_one x₀ 2 δ) ts2
  have blo := abs_integral_mul_le_of_tsupport_subset_closedBall hC' hδ0.le (by linarith) (clampedTent_nonneg x₀ 1 δ) (clampedTent_le_one x₀ 1 δ) ts1
  have sup := hsmall (2 * δ) (by positivity) le_rfl
  have slo := hsmall δ hδ0.le (by linarith)
  rw [clampedTent_self x₀ (by norm_num) δ, mul_one] at hup hlo
  have bup' := (abs_le.1 bup).2
  have blo' := (abs_le.1 blo).1
  have e1 : ∀ᶠ n in l, ∫ x, clampedTent x₀ 2 δ x * u n x < (∫ x, clampedTent x₀ 2 δ x * u' x) + Mq + η / 2 :=
    hup.eventually (gt_mem_nhds (by linarith))
  have e2 : ∀ᶠ n in l, (∫ x, clampedTent x₀ 1 δ x * u' x) + Mq - η / 2 < ∫ x, clampedTent x₀ 1 δ x * u n x :=
    hlo.eventually (lt_mem_nhds (by linarith))
  filter_upwards [hu, e1, e2] with n hn h1 h2
  have c1 := setIntegral_ball_le_integral_clampedTent_mul hδ0 (hn.1.mono (closedBall_subset_closedBall h2δ.le))
    (fun x hx => hn.2 x (closedBall_subset_closedBall h2δ.le hx))
  have c2 := integral_clampedTent_mul_le_setIntegral_ball hδ0 (hn.1.mono (closedBall_subset_closedBall (by linarith)))
    (fun x hx => hn.2 x (closedBall_subset_closedBall (by linarith) hx))
  show |(∫ x in ball x₀ (δ * 1), u n x) - Mq| ≤ η
  rw [mul_one, abs_le]
  constructor <;> linarith

end PointMassConcentration
end MonopoleEquations
