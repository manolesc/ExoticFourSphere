import MonopoleEquations.NeckMetricEstimates.ToricCoordinatesMeasurePreserving
import MonopoleEquations.NeckMetricEstimates.BallInverseNormLogIntegral
open scoped ENNReal
open MeasureTheory Set
noncomputable section
namespace MonopoleEquations

theorem lIntegralProductFormulas_holds : LIntegralProductFormulas where
  lintegral_complexPair_mul_eq_mul G G' hG hG' := by
    refine (LogCuspIntegral.measurePreserving_realFourSpaceToComplexPair.lintegral_comp (f := fun p : ℂ × ℂ => G p.1 * G' p.2)
      ((hG.comp measurable_fst).mul (hG'.comp measurable_snd))).trans ?_
    rw [Measure.volume_eq_prod, lintegral_prod_mul hG.aemeasurable hG'.aemeasurable]
  lintegral_re_mul_im_eq_mul g h hg hh := by
    refine (Complex.volume_preserving_equiv_real_prod.lintegral_comp
      (f := fun p : ℝ × ℝ => g p.1 * h p.2)
      ((hg.comp measurable_fst).mul (hh.comp measurable_snd))).trans ?_
    rw [Measure.volume_eq_prod, lintegral_prod_mul hg.aemeasurable hh.aemeasurable]
  lintegral_mul_interleaved_coord_pairs G G' hG hG' := by
    refine (LogCuspIntegral.measurePreserving_toricCoords.lintegral_comp
      (f := fun p : (ℝ × ℝ) × (ℝ × ℝ) => G p.1 * G' p.2)
      ((hG.comp measurable_fst).mul (hG'.comp measurable_snd))).trans ?_
    rw [Measure.volume_eq_prod, lintegral_prod_mul hG.aemeasurable hG'.aemeasurable]
  measurePreserving_realFourSpaceToComplexPair := ⟨LogCuspIntegral.measurePreserving_realFourSpaceToComplexPair, LogCuspIntegral.measurePreserving_complexPairToRealFourSpace⟩
  lintegral_Ici_inv_sq := LogCuspIntegral.lintegral_Ici_one_div_sq
  lintegral_Icc_inv := LogCuspIntegral.lintegral_Icc_one_div
  lintegral_ball_cusp_density := LogCuspIntegral.lintegral_ball_one_div_norm_sq_mul_log_sq

instance instFactLIntegralProductFormulas : Fact LIntegralProductFormulas := ⟨lIntegralProductFormulas_holds⟩

end MonopoleEquations
