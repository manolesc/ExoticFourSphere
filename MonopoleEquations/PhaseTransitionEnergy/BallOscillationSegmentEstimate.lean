import MonopoleEquations.PhaseTransitionEnergy.SignReversingLineFamily
open scoped ENNReal Topology
open MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace BallOscillationBound

theorem lintegral_comp_smul_add_le_sixteen_mul (G : RealFourSpace → ℝ≥0∞) (hG : Measurable G) (s : ℝ) (hs : 1 / 2 ≤ s) (w : RealFourSpace) :
    ∫⁻ z, G (s • z + w) ≤ 16 * ∫⁻ z, G z := by
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; norm_num at hs
  have hf : Measurable fun v : RealFourSpace => G (v + w) := hG.comp (measurable_add_const w)
  have h1 : ∫⁻ z, G (s • z + w) = ENNReal.ofReal |(s ^ 4)⁻¹| * ∫⁻ z, G z := by
    rw [← lintegral_add_right_eq_self G w]
    rw [← lintegral_map (f := fun v : RealFourSpace => G (v + w)) hf (measurable_const_smul s),
      Measure.map_addHaar_smul volume hs0, lintegral_smul_measure]
    simp [smul_eq_mul]
  rw [h1]
  gcongr
  have h4 : (1 / 16 : ℝ) ≤ s ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num) hs 4
    norm_num at this ⊢; linarith
  have h5 : (s ^ 4)⁻¹ ≤ 16 := inv_le_of_inv_le₀ (by norm_num) (by norm_num at h4 ⊢; linarith)
  rw [abs_of_pos (by positivity)]
  calc ENNReal.ofReal (s ^ 4)⁻¹ ≤ ENNReal.ofReal 16 := ENNReal.ofReal_le_ofReal h5
    _ = 16 := by simp

theorem enorm_sub_le_mul_lintegral_enorm_fderiv_segment {W' : Set RealFourSpace} {u : RealFourSpace → ℝ} (hW : IsOpen W') (hu : ContDiffOn ℝ 1 u W')
    {K : Set RealFourSpace} (hK : Convex ℝ K) (hKW : K ⊆ W') {y z : RealFourSpace} (hy : y ∈ K) (hz : z ∈ K) :
    ‖u y - u z‖ₑ ≤ ‖z - y‖ₑ * ∫⁻ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ u (y + t • (z - y))‖ₑ := by
  set p : ℝ → RealFourSpace := fun t => y + t • (z - y) with hp
  have hpK : ∀ t ∈ Icc (0 : ℝ) 1, p t ∈ K := fun t ht => hK.add_smul_sub_mem hy hz ht
  have hcont : ContinuousOn (fderiv ℝ u) W' := hu.continuousOn_fderiv_of_isOpen hW le_rfl
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t => u (p t)) (fderiv ℝ u (p t) (z - y)) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hd : DifferentiableAt ℝ u (p t) :=
      (hu.differentiableOn one_ne_zero (p t) (hKW (hpK t ht))).differentiableAt
        (hW.mem_nhds (hKW (hpK t ht)))
    have hpd : HasDerivAt p (z - y) t := by
      exact (((hasDerivAt_id t).smul_const (z - y)).const_add y).congr_deriv (one_smul _ _)
    exact hd.hasFDerivAt.comp_hasDerivAt t hpd
  have hci : ContinuousOn (fun t => fderiv ℝ u (p t) (z - y)) (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    have : ContinuousOn (fun t => fderiv ℝ u (p t)) (Icc (0 : ℝ) 1) :=
      hcont.comp (by fun_prop) (fun t ht => hKW (hpK t ht))
    exact this.clm_apply continuousOn_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hci.intervalIntegrable
  have hp1 : p 1 = z := by simp [hp]
  have hp0 : p 0 = y := by simp [hp]
  rw [hp1, hp0] at hftc
  rw [enorm_sub_rev, ← hftc, intervalIntegral.integral_of_le zero_le_one]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  rw [mul_comm, ← lintegral_mul_const' _ _ enorm_ne_top]
  refine lintegral_mono fun t => ?_
  have := ContinuousLinearMap.le_opNNNorm (fderiv ℝ u (p t)) (z - y)
  simp only [enorm_eq_nnnorm]
  exact_mod_cast this

end BallOscillationBound
end MonopoleEquations
