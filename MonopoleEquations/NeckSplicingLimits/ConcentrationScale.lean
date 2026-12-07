import MonopoleEquations.NeckSplicingLimits.ConcentrationRadiusSelection
open scoped Topology
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
open ConcentrationRadiusSelection

theorem existsConcentrationScale : ExistsConcentrationScale := by
  intro ι l u z₀ τ y ρ M ε δ₁ hτ hpos hy hρ hconc hε hM hδ₁
  obtain ⟨δ₀, hδ₀, hc⟩ := hconc (ε / 4) (by positivity)
  have hδ : 0 < min δ₀ (min δ₁ (τ / 2)) := lt_min hδ₀ (lt_min hδ₁ (by positivity))
  set δ := min δ₀ (min δ₁ (τ / 2)) with hδdef
  have hδδ₀ : δ ≤ δ₀ := min_le_left _ _
  have hδδ₁ : δ ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hδτ : δ ≤ τ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hyd : ∀ᶠ n in l, dist (y n) z₀ < τ / 4 := Metric.tendsto_nhds.1 hy (τ / 4) (by positivity)
  have hG : ∀ᶠ n in l, (ContinuousOn (u n) (ball z₀ τ) ∧ ∀ x ∈ ball z₀ τ, 0 ≤ u n x) ∧
      (0 < ρ n ∧ ρ n ≤ 1) ∧ dist (y n) z₀ < τ / 4 ∧
      |(∫ x in ball (y n) (δ * ρ n), u n x) - M| ≤ ε / 4 :=
    hpos.and (hρ.and (hyd.and (hc δ ⟨hδ, hδδ₀⟩)))
  have hex : ∀ n, ∃ p : ℝ × RealFourSpace, 0 < p.1 ∧ (((ContinuousOn (u n) (ball z₀ τ) ∧
      ∀ x ∈ ball z₀ τ, 0 ≤ u n x) ∧ (0 < ρ n ∧ ρ n ≤ 1) ∧ dist (y n) z₀ < τ / 4 ∧
      |(∫ x in ball (y n) (δ * ρ n), u n x) - M| ≤ ε / 4) →
      (∫ x in ball (y n) (δ * ρ n) \ ball p.2 p.1, u n x) ≤ ε ∧
      ∀ t z', (∫ x in ball (y n) (δ * ρ n) \ ball z' t, u n x) ≤ ε → p.1 < 2 * t) := by
    intro n
    by_cases hn : ((ContinuousOn (u n) (ball z₀ τ) ∧
      ∀ x ∈ ball z₀ τ, 0 ≤ u n x) ∧ (0 < ρ n ∧ ρ n ≤ 1) ∧ dist (y n) z₀ < τ / 4 ∧
      |(∫ x in ball (y n) (δ * ρ n), u n x) - M| ≤ ε / 4)
    · obtain ⟨⟨hcont, _⟩, ⟨_, hρ1⟩, hyn, hI⟩ := hn
      obtain ⟨lam, z, h0, h1, h2⟩ := exists_minimal_radius_setIntegral_diff_ball_le (u n) (y n) hε.le
        (hcont.mono (closedBall_subset_ball_of_dist_lt hyn hρ1 hδ hδτ)) (by linarith [(abs_le.1 hI).1])
      exact ⟨(lam, z), h0, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨(1, 0), one_pos, fun h => absurd h hn⟩
  choose p hp using hex
  have key : ∀ δ', 0 < δ' → δ' ≤ δ → ∀ᶠ n in l, (p n).1 < 2 * (δ' * ρ n) ∧
      ‖(p n).2 - y n‖ < (p n).1 + δ' * ρ n ∧ 0 < ρ n := by
    intro δ' h0 hle
    filter_upwards [hG, hc δ' ⟨h0, hle.trans hδδ₀⟩] with n hn hn'
    have hpn := (hp n).2 hn
    obtain ⟨⟨hcont, hnn⟩, ⟨hρ0, hρ1⟩, hyn, hI⟩ := hn
    have hsub := closedBall_subset_ball_of_dist_lt hyn hρ1 hδ hδτ
    obtain ⟨a, b⟩ := lt_two_mul_and_norm_sub_lt_add_of_minimal (u n) (y n) (p n).2 (mul_le_mul_of_nonneg_right hle hρ0.le)
      (hcont.mono hsub) (fun x hx => hnn x (hsub hx)) hI hn' hε hM hpn.1 hpn.2
    exact ⟨a, b, hρ0⟩
  refine ⟨δ, ⟨hδ, hδδ₁⟩, fun n => (p n).2, fun n => (p n).1, fun n => (hp n).1, ?_, ?_, ?_⟩
  · refine Metric.tendsto_nhds.2 fun e he => ?_
    have h3 : 0 < min δ (e / 3) := lt_min hδ (by positivity)
    filter_upwards [key _ h3 (min_le_left _ _)] with n ⟨h1, _, hρ0⟩
    have hm : min δ (e / 3) ≤ e / 3 := min_le_right _ _
    have hl : 0 < (p n).1 := (hp n).1
    rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos hl hρ0), div_lt_iff₀ hρ0]
    nlinarith [mul_le_mul_of_nonneg_right hm hρ0.le]
  · refine Metric.tendsto_nhds.2 fun e he => ?_
    have h3 : 0 < min δ (e / 3) := lt_min hδ (by positivity)
    filter_upwards [key _ h3 (min_le_left _ _)] with n ⟨h1, h2, hρ0⟩
    have hm : min δ (e / 3) ≤ e / 3 := min_le_right _ _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (norm_nonneg _) hρ0.le),
      div_lt_iff₀ hρ0]
    nlinarith [mul_le_mul_of_nonneg_right hm hρ0.le]
  · filter_upwards [hG] with n hn
    have hpn := (hp n).2 hn
    refine ⟨hn.2.2.2.trans (by linarith), hpn.1, fun z' => ?_⟩
    by_contra h
    push Not at h
    have := hpn.2 _ z' h
    linarith

instance instFactExistsConcentrationScale : Fact ExistsConcentrationScale := ⟨existsConcentrationScale⟩

end MonopoleEquations
