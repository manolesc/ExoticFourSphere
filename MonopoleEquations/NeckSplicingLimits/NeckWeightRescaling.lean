import MonopoleEquations.NeckSplicingLimits.EnergyDensityContinuity
open scoped ContDiff Topology
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace EnergyConcentrationBounds

theorem rpow_div_two_sq {x θ : ℝ} (hx : 0 ≤ x) : (x ^ (θ / 2)) ^ 2 = x ^ θ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

theorem sqrt_neckWeight_le {θ a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    √(neckWeight θ a b t) ≤ neckWeight (θ / 2) a b t := by
  unfold neckWeight
  have h1 : 0 ≤ a / t := div_nonneg ha ht
  have h2 : 0 ≤ t / b := div_nonneg ht hb
  have p1 : 0 ≤ (a / t) ^ (θ / 2) := Real.rpow_nonneg h1 _
  have p2 : 0 ≤ (t / b) ^ (θ / 2) := Real.rpow_nonneg h2 _
  rw [Real.sqrt_le_iff]
  refine ⟨add_nonneg p1 p2, ?_⟩
  rw [add_sq, rpow_div_two_sq h1, rpow_div_two_sq h2]
  nlinarith [mul_nonneg p1 p2]

theorem neckWeight_rescale {θ a b t R : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (ht : 0 < t) (hR : 0 < R) :
    neckWeight θ a b t = R⁻¹ ^ θ * neckWeight θ (R * a) (b / R) t := by
  unfold neckWeight
  have e1 : a / t = R⁻¹ * (R * a / t) := by field_simp
  have e2 : t / b = R⁻¹ * (t / (b / R)) := by field_simp
  rw [e1, e2, Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity)]
  ring

theorem neckPointwiseDecay_sqrt_of_le {ι : Type} {l : Filter ι} {f : ι → RealFourSpace → ℝ} {z : ι → RealFourSpace} {lam ρ : ι → ℝ}
    {δ θ C' : ℝ} (hθ : 0 < θ) (hC' : 0 < C') (hδ : 0 < δ)
    (h : ∀ᶠ n in l, 0 < lam n ∧ 0 < ρ n ∧ ∀ y, 2 * lam n ≤ ‖y - z n‖ → ‖y - z n‖ ≤ δ * ρ n / 2 / 2 →
      f n y ≤ C' * neckWeight θ (lam n) (δ * ρ n / 2) ‖y - z n‖ / ‖y - z n‖ ^ 4) :
    NeckPointwiseDecay l (fun n x => √(f n x)) z lam ρ := by
  refine ⟨θ / 2, by positivity, fun η hη => ?_⟩
  set R : ℝ := max 2 ((√C' / η) ^ (2 / θ)) with hRdef
  have hR2 : 2 ≤ R := le_max_left _ _
  have hR : 0 < R := by linarith
  have hRη : √C' * R⁻¹ ^ (θ / 2) ≤ η := by
    have hq : 0 ≤ √C' / η := div_nonneg (Real.sqrt_nonneg _) hη.le
    have h1 : √C' / η ≤ R ^ (θ / 2) := by
      calc √C' / η = ((√C' / η) ^ (2 / θ)) ^ (θ / 2) := by
            rw [← Real.rpow_mul hq, show 2 / θ * (θ / 2) = 1 by field_simp, Real.rpow_one]
        _ ≤ R ^ (θ / 2) := Real.rpow_le_rpow (Real.rpow_nonneg hq _) (le_max_right _ _) (by positivity)
    have hRp : 0 < R ^ (θ / 2) := Real.rpow_pos_of_pos hR _
    rw [Real.inv_rpow hR.le, ← div_eq_mul_inv, div_le_iff₀ hRp]
    rw [div_le_iff₀ hη] at h1
    linarith
  refine ⟨R, hR, δ / (2 * R), by positivity, ?_⟩
  filter_upwards [h] with n ⟨hl, hρ, hb⟩ x hx
  simp only [annulus, Set.mem_sdiff, mem_ball, mem_closedBall, not_le, dist_eq_norm] at hx
  obtain ⟨hx1, hx2⟩ := hx
  set t := ‖x - z n‖ with ht
  have htpos : 0 < t := lt_trans (by positivity) hx2
  have hlo : 2 * lam n ≤ t := by nlinarith
  have hhi : t ≤ δ * ρ n / 2 / 2 := by
    have : δ / (2 * R) * ρ n ≤ δ * ρ n / 2 / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have : 0 < δ * ρ n := by positivity
      nlinarith
    linarith
  have hf := hb x hlo hhi
  have hb' : (0 : ℝ) < δ * ρ n / 2 := by positivity
  have hω := sqrt_neckWeight_le (θ := θ) hl.le hb'.le htpos.le
  rw [neckWeight_rescale (θ := θ / 2) (R := R) hl.le hb' htpos hR] at hω
  have hbR : δ * ρ n / 2 / R = δ / (2 * R) * ρ n := by field_simp
  rw [hbR] at hω
  set ω' := neckWeight (θ / 2) (R * lam n) (δ / (2 * R) * ρ n) t
  have hω'0 : 0 ≤ ω' := by
    simp only [ω', neckWeight]; positivity
  calc √(f n x) ≤ √(C' * neckWeight θ (lam n) (δ * ρ n / 2) t / t ^ 4) := Real.sqrt_le_sqrt hf
    _ = √C' * √(neckWeight θ (lam n) (δ * ρ n / 2) t) / t ^ 2 := by
        rw [Real.sqrt_div' _ (by positivity), Real.sqrt_mul hC'.le,
          show t ^ 4 = (t ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    _ ≤ √C' * (R⁻¹ ^ (θ / 2) * ω') / t ^ 2 := by gcongr
    _ = (√C' * R⁻¹ ^ (θ / 2)) * ω' / t ^ 2 := by ring
    _ ≤ η * ω' / t ^ 2 := by gcongr

end EnergyConcentrationBounds
end MonopoleEquations
