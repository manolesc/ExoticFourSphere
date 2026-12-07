import MonopoleEquations.RadialAndCylinderGauges.AnnularCutoff
open scoped ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace AnnularCutoffEstimates
open PlanarFieldEquations

lemma smul_innerAnnulusWeight_eq_indicator {N : ℝ} (hN : 0 < N) : (fun y : ℝ => y ^ (Module.finrank ℝ ℂ - 1) • innerAnnulusWeight N y) =
    (Set.Icc (Real.exp (-2 * N)) (Real.exp (-N))).indicator fun y => 1 / N ^ 2 * y⁻¹ := by
  funext y
  rw [Complex.finrank_real_complex]
  by_cases hy : y ∈ Set.Icc (Real.exp (-2 * N)) (Real.exp (-N))
  · have hp : 0 < y := lt_of_lt_of_le (Real.exp_pos _) hy.1
    simp only [innerAnnulusWeight, Set.indicator_of_mem hy, smul_eq_mul]
    field_simp
    norm_num
  · simp only [innerAnnulusWeight, Set.indicator_of_notMem hy, smul_zero]

lemma integrable_indicator_inv_Icc_exp {N : ℝ} (hN : 0 < N) : Integrable
    ((Set.Icc (Real.exp (-2 * N)) (Real.exp (-N))).indicator fun y : ℝ => 1 / N ^ 2 * y⁻¹) := by
  rw [integrable_indicator_iff measurableSet_Icc]
  apply ContinuousOn.integrableOn_Icc
  apply continuousOn_const.mul
  apply continuousOn_inv₀.mono
  intro y hy; exact ne_of_gt (lt_of_lt_of_le (Real.exp_pos _) hy.1)

lemma integrable_innerAnnulusWeight_norm {N : ℝ} (hN : 0 < N) : Integrable (fun z : ℂ => innerAnnulusWeight N ‖z‖) := by
  rw [integrable_fun_norm_addHaar volume, smul_innerAnnulusWeight_eq_indicator hN]
  exact (integrable_indicator_inv_Icc_exp hN).integrableOn

lemma integral_innerAnnulusWeight_norm {N : ℝ} (hN : 0 < N) :
    ∫ z : ℂ, innerAnnulusWeight N ‖z‖ = 2 * volume.real (ball (0 : ℂ) 1) / N := by
  rw [integral_fun_norm_addHaar volume (innerAnnulusWeight N), smul_innerAnnulusWeight_eq_indicator hN, setIntegral_indicator measurableSet_Icc]
  have hs : Set.Ioi (0 : ℝ) ∩ Set.Icc (Real.exp (-2 * N)) (Real.exp (-N)) =
      Set.Icc (Real.exp (-2 * N)) (Real.exp (-N)) :=
    Set.inter_eq_right.2 fun y hy => lt_of_lt_of_le (Real.exp_pos _) hy.1
  have hab : Real.exp (-2 * N) ≤ Real.exp (-N) := Real.exp_le_exp.2 (by linarith)
  rw [hs, integral_const_mul, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    integral_inv_of_pos (Real.exp_pos _) (Real.exp_pos _), ← Real.exp_sub, Real.log_exp,
    Complex.finrank_real_complex]
  simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
  field_simp
  ring

end AnnularCutoffEstimates
end MonopoleEquations
