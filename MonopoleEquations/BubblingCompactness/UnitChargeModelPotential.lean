import MonopoleEquations.BubblingCompactness.ModelPotentialFieldStrength
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.ModelPotentialChargeDensity

def radialDensity (r : ℝ) : ℝ := 48 * cutoffDivId (r ^ 2) * (1 - cutoffDivId (r ^ 2) * r ^ 2) * (cutoffDivId (r ^ 2) + r ^ 2 * deriv cutoffDivId (r ^ 2))

theorem flatTopologicalChargeDensity_modelPotential_eq (y : RealFourSpace) : flatTopologicalChargeDensity (.inl 0) modelPotential y = radialDensity ‖y‖ := flatTopologicalChargeDensity_modelPotential_eq_cutoff y

theorem radialDensity_eq_zero_of_le {r : ℝ} (hr : 1 / 2 ≤ r) : radialDensity r = 0 := by
  have h : 1 / 5 ≤ r ^ 2 := by nlinarith
  have h0 : r ^ 2 ≠ 0 := by positivity
  have : cutoffDivId (r ^ 2) * r ^ 2 = 1 := by rw [cutoffDivId_eq_one_div_of_le h]; field_simp
  simp [radialDensity, this]

theorem continuous_radialDensity : Continuous radialDensity := by
  have h1 : Continuous cutoffDivId := contDiff_cutoffDivId.continuous
  have h2 : Continuous (deriv cutoffDivId) := contDiff_cutoffDivId.continuous_deriv (by simp)
  unfold radialDensity; fun_prop

def radialDensityPrimitive (r : ℝ) : ℝ := 12 * (cutoffDivId (r ^ 2) * r ^ 2) ^ 2 - 8 * (cutoffDivId (r ^ 2) * r ^ 2) ^ 3

theorem hasDerivAt_radialDensityPrimitive (r : ℝ) : HasDerivAt radialDensityPrimitive (r ^ 3 * radialDensity r) r := by
  have hp : HasDerivAt (fun t : ℝ => cutoffDivId (t ^ 2)) (deriv cutoffDivId (r ^ 2) * (2 * r)) r := by
    have hq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
    exact ((contDiff_cutoffDivId.differentiable (by simp)) (r ^ 2)).hasDerivAt.comp r hq
  have hu := hp.mul (hasDerivAt_pow 2 r)
  have := ((hu.pow 2).const_mul 12).sub ((hu.pow 3).const_mul 8)
  unfold radialDensityPrimitive
  refine HasDerivAt.congr_deriv this ?_
  simp only [radialDensity, Pi.mul_apply]
  norm_num
  ring

theorem integral_Ioi_pow_three_mul_radialDensity : ∫ r in Ioi (0 : ℝ), r ^ 3 * radialDensity r = 4 := by
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (Ioc_subset_Ioi_self : Ioc (0 : ℝ) 1 ⊆ Ioi 0)]
  · rw [← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hasDerivAt_radialDensityPrimitive r)
        ((by fun_prop : Continuous fun r : ℝ => r ^ 3) |>.mul continuous_radialDensity |>.intervalIntegrable _ _)]
    have h1 : cutoffDivId 1 = 1 := by rw [cutoffDivId_eq_one_div_of_le (by norm_num)]; norm_num
    simp [radialDensityPrimitive, h1]; norm_num
  · intro r hr
    have : 1 < r := by simp at hr; linarith
    simp [radialDensity_eq_zero_of_le (by linarith : (1 : ℝ) / 2 ≤ r)]

theorem measureReal_ball_zero_one : (volume : Measure RealFourSpace).real (ball 0 1) = Real.pi ^ 2 / 2 := by
  rw [measureReal_def, EuclideanSpace.volume_ball]
  simp
  have hg : Real.Gamma (4 / 2 + 1) = 2 := by
    rw [show (4 : ℝ) / 2 + 1 = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; simp [Nat.factorial]
  have hs : √Real.pi ^ 4 = Real.pi ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt Real.pi_pos.le]
  rw [hg, hs, ENNReal.toReal_ofReal (by positivity)]

theorem integral_flatTopologicalChargeDensity_modelPotential : ∫ y, flatTopologicalChargeDensity (.inl 0) modelPotential y = 8 * Real.pi ^ 2 := by
  simp_rw [flatTopologicalChargeDensity_modelPotential_eq]
  rw [integral_fun_norm_addHaar volume radialDensity, measureReal_ball_zero_one]
  simp only [smul_eq_mul, nsmul_eq_mul, finrank_euclideanSpace_fin]
  rw [integral_Ioi_pow_three_mul_radialDensity]; ring

end MonopoleEquations.ModelPotentialChargeDensity

namespace MonopoleEquations
open MonopoleEquations.ModelPotentialChargeDensity

theorem existsUnitChargeModelPotential_holds : ExistsUnitChargeModelPotential :=
  ⟨modelPotential, contDiff_modelPotential, fun y hy i k => modelPotential_apply_of_le_norm y hy i k,
    fun y hy => by rw [flatTopologicalChargeDensity_modelPotential_eq, radialDensity_eq_zero_of_le hy],
    by rw [integral_flatTopologicalChargeDensity_modelPotential]; exact abs_of_pos (by positivity)⟩

instance instFactExistsUnitChargeModelPotential : Fact ExistsUnitChargeModelPotential := ⟨existsUnitChargeModelPotential_holds⟩

end MonopoleEquations
