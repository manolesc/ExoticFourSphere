import MonopoleEquations.NeckSplicingLimits.NeckWeightPointwiseBounds
open scoped Topology
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace NeckWeightIntegrals

theorem measurableSet_annulus (z : RealFourSpace) (c d : ℝ) : MeasurableSet (annulus z c d) :=
  measurableSet_ball.diff measurableSet_closedBall

theorem integrableOn_annulus_of_continuousOn {F : Type} [NormedAddCommGroup F] {f : RealFourSpace → F} {z : RealFourSpace} {c d c' d' : ℝ}
    (hf : ContinuousOn f (annulus z c d)) (hc : c < c') (hd : d' < d) : IntegrableOn f (annulus z c' d') := by
  have hK : IsCompact (closedBall z d' \ ball z c') := (isCompact_closedBall z d').diff isOpen_ball
  have hKs : closedBall z d' \ ball z c' ⊆ annulus z c d := by
    intro y ⟨h1, h2⟩
    rw [mem_closedBall] at h1; rw [mem_ball, not_lt] at h2
    exact ⟨mem_ball.2 (by linarith), fun h => by rw [mem_closedBall] at h; linarith⟩
  refine ((hf.mono hKs).integrableOn_compact hK).mono_set ?_
  intro y ⟨h1, h2⟩
  rw [mem_ball] at h1; rw [mem_closedBall, not_le] at h2
  exact ⟨mem_closedBall.2 h1.le, fun h => by rw [mem_ball] at h; linarith⟩

def unitBallVolume : ℝ := volume.real (ball (0 : RealFourSpace) 1)

theorem unitBallVolume_pos : 0 < unitBallVolume := by
  unfold unitBallVolume; rw [measureReal_def]
  exact ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne

theorem integral_annulus_norm_sub_rpow (z : RealFourSpace) {c d p : ℝ} (hc : 0 < c) (hcd : c ≤ d) (hp : p ≠ -4) :
    ∫ y in annulus z c d, ‖y - z‖ ^ p = 4 * unitBallVolume * ((d ^ (p + 4) - c ^ (p + 4)) / (p + 4)) := by
  have h1 : ∫ y in annulus z c d, ‖y - z‖ ^ p =
      ∫ y, (Ioo c d).indicator (fun t : ℝ => t ^ p) ‖y - z‖ := by
    rw [← integral_indicator (measurableSet_annulus z c d)]
    congr 1; ext y
    by_cases h : y ∈ annulus z c d
    · have h' := mem_annulus.1 h
      rw [indicator_of_mem h, indicator_of_mem (show ‖y - z‖ ∈ Ioo c d from h')]
    · have h' : ‖y - z‖ ∉ Ioo c d := fun h2 => h (mem_annulus.2 h2)
      rw [indicator_of_notMem h, indicator_of_notMem h']
  rw [h1, integral_sub_right_eq_self (fun x : RealFourSpace => (Ioo c d).indicator (fun t : ℝ => t ^ p) ‖x‖) z,
    integral_fun_norm_addHaar volume (fun t => (Ioo c d).indicator (fun t : ℝ => t ^ p) t),
    finrank_euclideanSpace_fin]
  have h2 : ∫ y in Ioi (0 : ℝ), y ^ (4 - 1) • (Ioo c d).indicator (fun t : ℝ => t ^ p) y =
      ∫ y in Ioo c d, y ^ (p + 3) := by
    have e1 : (fun y : ℝ => y ^ (4 - 1) • (Ioo c d).indicator (fun t : ℝ => t ^ p) y) =
        (Ioo c d).indicator (fun t : ℝ => t ^ (p + 3)) := by
      ext y
      by_cases hy : y ∈ Ioo c d
      · rw [indicator_of_mem hy, indicator_of_mem hy, smul_eq_mul]
        have hy0 : 0 < y := hc.trans hy.1
        rw [Real.rpow_add hy0, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        norm_num; ring
      · rw [indicator_of_notMem hy, indicator_of_notMem hy, smul_zero]
    rw [e1, setIntegral_indicator measurableSet_Ioo]
    have e2 : Ioi (0 : ℝ) ∩ Ioo c d = Ioo c d := by
      ext y; simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
      constructor
      · rintro ⟨_, h⟩; exact h
      · rintro h; exact ⟨hc.trans h.1, h⟩
    rw [e2]
  rw [h2, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hcd,
    integral_rpow (Or.inr ⟨by intro h; apply hp; linarith, by
      rw [Set.uIcc_of_le hcd]; intro h; linarith [h.1]⟩)]
  rw [nsmul_eq_mul, smul_eq_mul, unitBallVolume]
  have e3 : p + 3 + 1 = p + 4 := by ring
  rw [e3]; push_cast; ring

theorem integrableOn_annulus_norm_sub_rpow (z : RealFourSpace) {a b p : ℝ} (ha : 0 < a) : IntegrableOn (fun y : RealFourSpace => ‖y - z‖ ^ p) (annulus z a b) := by
  refine integrableOn_annulus_of_continuousOn (c := a / 2) (d := |b| + 1) ?_ (by linarith) ?_
  · refine ((continuous_norm.comp (continuous_id.sub continuous_const)).continuousOn).rpow_const ?_
    intro y hy
    exact Or.inl (lt_trans (by positivity) (mem_annulus.1 hy).1).ne'
  · linarith [le_abs_self b]

def neckWeightSqBound (z : RealFourSpace) (θ a b : ℝ) (y : RealFourSpace) : ℝ :=
  2 * a ^ (2 * θ) * ‖y - z‖ ^ (-(2 * θ) - 4) + 2 * b ^ (-(2 * θ)) * ‖y - z‖ ^ (2 * θ - 4)

theorem integrableOn_neckWeightSqBound (z : RealFourSpace) {θ a b : ℝ} (ha : 0 < a) : IntegrableOn (neckWeightSqBound z θ a b) (annulus z a b) :=
  ((integrableOn_annulus_norm_sub_rpow z ha).const_mul _).add ((integrableOn_annulus_norm_sub_rpow z ha).const_mul _)

theorem integral_neckWeightSqBound_le (z : RealFourSpace) {θ a b : ℝ} (hθ : 0 < θ) (ha : 0 < a) (hab : a ≤ b) :
    ∫ y in annulus z a b, neckWeightSqBound z θ a b y ≤ 8 * unitBallVolume / θ := by
  have hb : 0 < b := by linarith
  unfold neckWeightSqBound
  rw [integral_add ((integrableOn_annulus_norm_sub_rpow z ha).const_mul _) ((integrableOn_annulus_norm_sub_rpow z ha).const_mul _),
    integral_const_mul, integral_const_mul, integral_annulus_norm_sub_rpow z ha hab (by linarith),
    integral_annulus_norm_sub_rpow z ha hab (by linarith), show -(2 * θ) - 4 + 4 = -(2 * θ) by ring,
    show 2 * θ - 4 + 4 = 2 * θ by ring, Real.rpow_neg hb.le, Real.rpow_neg ha.le]
  have hA : 0 < a ^ (2 * θ) := by positivity
  have hB : 0 < b ^ (2 * θ) := by positivity
  have hV := unitBallVolume_pos
  have e : 2 * a ^ (2 * θ) * (4 * unitBallVolume * (((b ^ (2 * θ))⁻¹ - (a ^ (2 * θ))⁻¹) / -(2 * θ))) +
      2 * (b ^ (2 * θ))⁻¹ * (4 * unitBallVolume * ((b ^ (2 * θ) - a ^ (2 * θ)) / (2 * θ))) =
      8 * unitBallVolume / θ * (1 - a ^ (2 * θ) / b ^ (2 * θ)) := by
    field_simp; ring
  rw [e]
  have : 0 ≤ a ^ (2 * θ) / b ^ (2 * θ) := by positivity
  have : 0 < 8 * unitBallVolume / θ := by positivity
  nlinarith

end NeckWeightIntegrals
end MonopoleEquations
