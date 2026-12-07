import MonopoleEquations.BubblingCompactness.EnergyDensityInversion
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace EnergyDensity
variable {r s : ℕ}

variable (v : TwoChartConnection r s)

theorem continuous_antiSelfDualEnergyDensity (A : GaugePotential r s) (hA : ContDiff ℝ ∞ A) : Continuous (antiSelfDualEnergyDensity Frame.flat A) :=
  (contDiff_norm_sq ℝ (n := 0)).continuous.comp (contDiff_antiSelfDualFieldStrength_flat A hA).continuous

theorem exists_energyDensity_le_mul_inv_one_add_sq_norm_pow (h : v.IsSmoothAntiSelfDual) : ∃ C, ∀ y, v.energyDensity y ≤ C * (1 + ‖y‖ ^ 2)⁻¹ ^ 4 := by
  obtain ⟨M0, hM0⟩ := (isCompact_closedBall (0 : RealFourSpace) 1).exists_bound_of_continuousOn
    (contDiff_energyDensity v h).continuous.continuousOn
  obtain ⟨M1, hM1⟩ := (isCompact_closedBall (0 : RealFourSpace) 1).exists_bound_of_continuousOn
    (continuous_antiSelfDualEnergyDensity _ h.contDiff_potentialAtInfinity).continuousOn
  refine ⟨16 * (|M0| + |M1|), fun y => ?_⟩
  have hpos : 0 < 1 + ‖y‖ ^ 2 := by positivity
  have hw : 0 ≤ (1 + ‖y‖ ^ 2)⁻¹ ^ 4 := by positivity
  by_cases hy : ‖y‖ ≤ 1
  · have e1 : v.energyDensity y ≤ |M0| := by
      have := hM0 y (mem_closedBall_zero_iff.2 hy)
      rw [Real.norm_eq_abs] at this
      linarith [le_abs_self (v.energyDensity y), le_abs_self M0]
    have hq : 1 / 2 ≤ (1 + ‖y‖ ^ 2)⁻¹ := by
      rw [inv_eq_one_div]
      apply one_div_le_one_div_of_le hpos
      nlinarith [norm_nonneg y]
    have h16 : (1 / 16 : ℝ) ≤ (1 + ‖y‖ ^ 2)⁻¹ ^ 4 := by
      have := pow_le_pow_left₀ (by norm_num) hq 4
      norm_num at this ⊢; linarith
    nlinarith [abs_nonneg M0, abs_nonneg M1]
  · push Not at hy
    have hy0 : y ≠ 0 := by intro h0; rw [h0, norm_zero] at hy; linarith
    rw [energyDensity_eq_antiSelfDualEnergyDensity_inversion_div v h y hy0]
    have hq : ‖quaternionNegInv y‖ ≤ 1 := by
      rw [((quaternionNegInv_involutive_norm_contDiffOn).1 y).2]; exact inv_le_one_of_one_le₀ hy.le
    have e1 : antiSelfDualEnergyDensity Frame.flat v.potentialAtInfinity (quaternionNegInv y) ≤ |M1| := by
      have := hM1 (quaternionNegInv y) (mem_closedBall_zero_iff.2 hq)
      rw [Real.norm_eq_abs] at this
      linarith [le_abs_self (antiSelfDualEnergyDensity Frame.flat v.potentialAtInfinity (quaternionNegInv y)), le_abs_self M1]
    have hy8 : 0 < ‖y‖ ^ 8 := by positivity
    have key : (‖y‖ ^ 8)⁻¹ ≤ 16 * (1 + ‖y‖ ^ 2)⁻¹ ^ 4 := by
      have h2 : 1 + ‖y‖ ^ 2 ≤ 2 * ‖y‖ ^ 2 := by nlinarith
      have h3 : (1 + ‖y‖ ^ 2) ^ 4 ≤ 16 * ‖y‖ ^ 8 := by
        calc (1 + ‖y‖ ^ 2) ^ 4 ≤ (2 * ‖y‖ ^ 2) ^ 4 := pow_le_pow_left₀ hpos.le h2 4
          _ = 16 * ‖y‖ ^ 8 := by ring
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ hy8]
      linarith
    have e0 : 0 ≤ antiSelfDualEnergyDensity Frame.flat v.potentialAtInfinity (quaternionNegInv y) := sq_nonneg _
    calc antiSelfDualEnergyDensity Frame.flat v.potentialAtInfinity (quaternionNegInv y) / ‖y‖ ^ 8 = antiSelfDualEnergyDensity Frame.flat v.potentialAtInfinity (quaternionNegInv y) * (‖y‖ ^ 8)⁻¹ :=
          div_eq_mul_inv _ _
      _ ≤ |M1| * (16 * (1 + ‖y‖ ^ 2)⁻¹ ^ 4) := mul_le_mul e1 key (by positivity) (abs_nonneg _)
      _ ≤ 16 * (|M0| + |M1|) * (1 + ‖y‖ ^ 2)⁻¹ ^ 4 := by nlinarith [abs_nonneg M0]

theorem integrable_inv_one_add_sq_norm_pow_three : Integrable (fun y : RealFourSpace => (1 + ‖y‖ ^ 2)⁻¹ ^ 3) := by
  have := integrable_rpow_neg_one_add_norm_sq (E := RealFourSpace) (μ := volume) (r := 6) (by simp; norm_num)
  refine this.congr (Eventually.of_forall fun y => ?_)
  have hpos : 0 < 1 + ‖y‖ ^ 2 := by positivity
  show (1 + ‖y‖ ^ 2) ^ (-(6 : ℝ) / 2) = (1 + ‖y‖ ^ 2)⁻¹ ^ 3
  rw [show -(6 : ℝ) / 2 = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos.le, Real.rpow_natCast,
    inv_pow]

theorem continuous_one_add_sq_norm : Continuous (fun y : RealFourSpace => 1 + ‖y‖ ^ 2) := continuous_const.add (continuous_norm.pow 2)

theorem integrable_energyDensity_mul_one_add_sq_norm (h : v.IsSmoothAntiSelfDual) : Integrable (fun y => v.energyDensity y * (1 + ‖y‖ ^ 2)) := by
  obtain ⟨C, hC⟩ := exists_energyDensity_le_mul_inv_one_add_sq_norm_pow v h
  refine (integrable_inv_one_add_sq_norm_pow_three.const_mul C).mono' ((contDiff_energyDensity v h).continuous.mul continuous_one_add_sq_norm).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  have hpos : 0 < 1 + ‖y‖ ^ 2 := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (energyDensity_nonneg v y) hpos.le)]
  calc v.energyDensity y * (1 + ‖y‖ ^ 2) ≤ C * (1 + ‖y‖ ^ 2)⁻¹ ^ 4 * (1 + ‖y‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (hC y) hpos.le
    _ = C * (1 + ‖y‖ ^ 2)⁻¹ ^ 3 := by field_simp

theorem integrable_energyDensity (h : v.IsSmoothAntiSelfDual) : Integrable v.energyDensity :=
  (integrable_energyDensity_mul_one_add_sq_norm v h).mono' (contDiff_energyDensity v h).continuous.aestronglyMeasurable (Eventually.of_forall fun y => by
    rw [Real.norm_eq_abs, abs_of_nonneg (energyDensity_nonneg v y)]
    nlinarith [mul_nonneg (energyDensity_nonneg v y) (sq_nonneg ‖y‖)])

theorem integrable_energyDensity_smul (h : v.IsSmoothAntiSelfDual) : Integrable (fun y => v.energyDensity y • y) :=
  (integrable_energyDensity_mul_one_add_sq_norm v h).mono' ((contDiff_energyDensity v h).continuous.smul continuous_id).aestronglyMeasurable
    (Eventually.of_forall fun y => by
      have h1 : ‖y‖ ≤ 1 + ‖y‖ ^ 2 := by nlinarith [sq_nonneg (‖y‖ - 1)]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (energyDensity_nonneg v y)]
      exact mul_le_mul_of_nonneg_left h1 (energyDensity_nonneg v y))

theorem integrable_energyDensity_mul_sq_norm (h : v.IsSmoothAntiSelfDual) : Integrable (fun y => v.energyDensity y * ‖y‖ ^ 2) :=
  (integrable_energyDensity_mul_one_add_sq_norm v h).mono' ((contDiff_energyDensity v h).continuous.mul (continuous_norm.pow 2)).aestronglyMeasurable
    (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (energyDensity_nonneg v y) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_left (by linarith) (energyDensity_nonneg v y))

theorem energy_eq_zero_iff (h : v.IsSmoothAntiSelfDual) : v.energy = 0 ↔ ∀ y, fieldStrength Frame.flat v.potential y = 0 := by
  constructor
  · intro hm y
    have h1 : v.energyDensity =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun y => energyDensity_nonneg v y) (integrable_energyDensity v h)).1 hm
    have h2 : v.energyDensity = 0 := (Continuous.ae_eq_iff_eq volume (contDiff_energyDensity v h).continuous continuous_zero).1 h1
    have := sq_norm_fieldStrength_eq_energyDensity v h y
    rw [h2] at this
    simpa using this
  · intro h0
    have : v.energyDensity = fun _ => 0 := funext fun y => by rw [← sq_norm_fieldStrength_eq_energyDensity v h y, h0 y, norm_zero]; ring
    simp [TwoChartConnection.energy, this]

theorem fieldStrength_potentialAtInfinity_eq_zero_of_energy_eq_zero (h : v.IsSmoothAntiSelfDual) (hm : v.energy = 0) (w : RealFourSpace) : fieldStrength Frame.flat v.potentialAtInfinity w = 0 := by
  have hen : ∀ y, v.energyDensity y = 0 := fun y => by
    rw [← sq_norm_fieldStrength_eq_energyDensity v h y, (energy_eq_zero_iff v h).1 hm y, norm_zero]; ring
  have key : Set.EqOn (fieldStrength Frame.flat v.potentialAtInfinity) (fun _ => 0) {0}ᶜ := by
    intro w hw
    have hw' : w ≠ 0 := hw
    have hy := quaternionNegInv_ne_zero hw'
    have e := energyDensity_eq_antiSelfDualEnergyDensity_inversion_div v h (quaternionNegInv w) hy
    rw [hen, ((quaternionNegInv_involutive_norm_contDiffOn).1 w).1] at e
    have h8 : ‖quaternionNegInv w‖ ^ 8 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hy)
    have hz : antiSelfDualEnergyDensity Frame.flat v.potentialAtInfinity w = 0 := by
      rcases div_eq_zero_iff.1 e.symm with h' | h'
      · exact h'
      · exact absurd h' h8
    have := sq_norm_fieldStrength_potentialAtInfinity v h w
    rw [hz] at this
    simpa using this
  exact congrFun (Continuous.ext_on (dense_compl_singleton 0) (contDiff_fieldStrength_flat _ h.contDiff_potentialAtInfinity).continuous
    continuous_const key) w

end EnergyDensity
end MonopoleEquations
