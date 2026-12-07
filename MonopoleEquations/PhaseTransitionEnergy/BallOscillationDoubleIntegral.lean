import MonopoleEquations.PhaseTransitionEnergy.BallOscillationSegmentEstimate
open scoped ENNReal Topology
open MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace BallOscillationBound

theorem lintegral_lintegral_comp_lineMap_le (G : RealFourSpace → ℝ≥0∞) (hG : Measurable G) (B : Set RealFourSpace) (t : ℝ) :
    ∫⁻ y in B, ∫⁻ z in B, G (y + t • (z - y)) ≤ 16 * (∫⁻ z, G z) * volume B := by
  have hid : ∀ y z : RealFourSpace, y + t • (z - y) = (1 - t) • y + t • z := fun y z => by module
  simp_rw [hid]
  rcases le_total (1 / 2 : ℝ) t with h | h
  · calc ∫⁻ y in B, ∫⁻ z in B, G ((1 - t) • y + t • z)
        ≤ ∫⁻ y in B, 16 * ∫⁻ z, G z := by
          refine lintegral_mono fun y => ?_
          refine (setLIntegral_le_lintegral _ _).trans ?_
          simp_rw [add_comm ((1 - t) • y)]
          exact lintegral_comp_smul_add_le_sixteen_mul G hG t h _
      _ = 16 * (∫⁻ z, G z) * volume B := by rw [setLIntegral_const]
  · rw [lintegral_lintegral_swap]
    · calc ∫⁻ z in B, ∫⁻ y in B, G ((1 - t) • y + t • z)
          ≤ ∫⁻ z in B, 16 * ∫⁻ z, G z := by
            refine lintegral_mono fun z => ?_
            refine (setLIntegral_le_lintegral _ _).trans ?_
            exact lintegral_comp_smul_add_le_sixteen_mul G hG (1 - t) (by linarith) _
        _ = 16 * (∫⁻ z, G z) * volume B := by rw [setLIntegral_const]
    · exact (hG.comp (Continuous.measurable (by fun_prop) :
        Measurable fun p : RealFourSpace × RealFourSpace => (1 - t) • p.1 + t • p.2)).aemeasurable

theorem lintegral_lintegral_enorm_sub_le_mul_lintegral_enorm_fderiv {x : RealFourSpace} {ρ : ℝ} {W' : Set RealFourSpace} {u : RealFourSpace → ℝ} (hW : IsOpen W')
    (hBW : Metric.closedBall x ρ ⊆ W') (hu : ContDiffOn ℝ 1 u W') :
    ∫⁻ y in Metric.closedBall x ρ, ∫⁻ z in Metric.closedBall x ρ, ‖u y - u z‖ₑ ≤
      ENNReal.ofReal (2 * ρ) * (16 * (∫⁻ y in Metric.closedBall x ρ, ‖fderiv ℝ u y‖ₑ) *
        volume (Metric.closedBall x ρ)) := by
  have hBm : MeasurableSet (Metric.closedBall x ρ) := measurableSet_closedBall
  let G : RealFourSpace → ℝ≥0∞ := (Metric.closedBall x ρ).indicator fun w => ‖fderiv ℝ u w‖ₑ
  have hG : Measurable G := (measurable_fderiv ℝ u).enorm.indicator hBm
  have hGint : ∫⁻ z, G z = ∫⁻ y in Metric.closedBall x ρ, ‖fderiv ℝ u y‖ₑ :=
    lintegral_indicator hBm _
  rw [← hGint]
  set B := Metric.closedBall x ρ with hB
  set c := ENNReal.ofReal (2 * ρ) with hc
  have step1 : ∫⁻ y in B, ∫⁻ z in B, ‖u y - u z‖ₑ ≤
      ∫⁻ y in B, ∫⁻ z in B, c * ∫⁻ t in Ioc (0 : ℝ) 1, G (y + t • (z - y)) := by
    refine setLIntegral_mono' hBm fun y hy => setLIntegral_mono' hBm fun z hz => ?_
    refine (enorm_sub_le_mul_lintegral_enorm_fderiv_segment hW hu (convex_closedBall x ρ) hBW hy hz).trans ?_
    gcongr ?_ * ?_
    · rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← dist_eq_norm]
      linarith [dist_triangle z x y, Metric.mem_closedBall.1 hz, Metric.mem_closedBall'.1 hy]
    · refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
      exact (indicator_of_mem ((convex_closedBall x ρ).add_smul_sub_mem hy hz
        (Ioc_subset_Icc_self ht)) (fun w => ‖fderiv ℝ u w‖ₑ)).ge
  have mH : ∀ y : RealFourSpace, Measurable fun p : RealFourSpace × ℝ => G (y + p.2 • (p.1 - y)) := fun y =>
    hG.comp (Continuous.measurable (by fun_prop))
  have mK : Measurable fun q : RealFourSpace × ℝ =>
      ∫⁻ z in B, G (q.1 + q.2 • (z - q.1)) :=
    Measurable.lintegral_prod_right' (f := fun r : (RealFourSpace × ℝ) × RealFourSpace => G (r.1.1 + r.1.2 • (r.2 - r.1.1)))
      (hG.comp (Continuous.measurable (by fun_prop)))
  calc ∫⁻ y in B, ∫⁻ z in B, ‖u y - u z‖ₑ
      ≤ ∫⁻ y in B, ∫⁻ z in B, c * ∫⁻ t in Ioc (0 : ℝ) 1, G (y + t • (z - y)) := step1
    _ = c * ∫⁻ y in B, ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ z in B, G (y + t • (z - y)) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun y => ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lintegral_swap (mH y).aemeasurable]
    _ = c * ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ y in B, ∫⁻ z in B, G (y + t • (z - y)) := by
        rw [lintegral_lintegral_swap mK.aemeasurable]
    _ ≤ c * ∫⁻ t in Ioc (0 : ℝ) 1, 16 * (∫⁻ z, G z) * volume B := by
        gcongr c * ?_
        exact setLIntegral_mono' measurableSet_Ioc fun t _ => lintegral_lintegral_comp_lineMap_le G hG B t
    _ = c * (16 * (∫⁻ z, G z) * volume B) := by
        rw [setLIntegral_const, Real.volume_Ioc]; simp

end BallOscillationBound
end MonopoleEquations
