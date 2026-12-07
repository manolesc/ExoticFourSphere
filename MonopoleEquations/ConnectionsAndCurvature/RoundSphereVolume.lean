import MonopoleEquations.ConnectionsAndCurvature.TopologicalChargeStatements
open scoped ContDiff Topology RealInnerProductSpace Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.RoundSphereVolume

def roundVolumeDensityProfile (r : ℝ) : ℝ := 16 / (1 + r ^ 2) ^ 4

theorem stereographicSphere_volumeDensity_eq_profile (y : RealFourSpace) : Frame.stereographicSphere.volumeDensity y = roundVolumeDensityProfile ‖y‖ := by
  simp only [Frame.volumeDensity, Frame.stereographicSphere, Frame.conformalRescale, Frame.flat, roundVolumeDensityProfile]
  rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul]
  simp
  rw [abs_of_pos (by positivity), div_pow]
  field_simp
  norm_num

def roundVolumeDensityPrimitive (r : ℝ) : ℝ := -(4 / 3) * (3 * ((1 + r ^ 2)⁻¹) ^ 2 - 2 * ((1 + r ^ 2)⁻¹) ^ 3)

theorem hasDerivAt_roundVolumeDensityPrimitive (r : ℝ) : HasDerivAt roundVolumeDensityPrimitive (r ^ 3 * roundVolumeDensityProfile r) r := by
  have hu : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_pow 2 r).const_add 1
  have h0 : (1 + r ^ 2) ≠ 0 := by positivity
  have hi := hu.inv h0
  have := (((hi.pow 2).const_mul 3).sub ((hi.pow 3).const_mul 2)).const_mul (-(4 / 3 : ℝ))
  refine HasDerivAt.congr_deriv this ?_
  simp only [roundVolumeDensityProfile, Pi.inv_apply]
  push_cast
  field_simp
  ring

theorem tendsto_roundVolumeDensityPrimitive_atTop : Tendsto roundVolumeDensityPrimitive atTop (𝓝 0) := by
  have hu : Tendsto (fun r : ℝ => 1 + r ^ 2) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop two_ne_zero)
  have hv : Tendsto (fun r : ℝ => (1 + r ^ 2)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hu
  have := (((hv.pow 2).const_mul 3).sub ((hv.pow 3).const_mul 2)).const_mul (-(4 / 3 : ℝ))
  show Tendsto (fun r => roundVolumeDensityPrimitive r) _ _
  simp only [roundVolumeDensityPrimitive]
  simpa using this

theorem integral_Ioi_pow_three_mul_roundVolumeDensityProfile : ∫ r in Ioi (0 : ℝ), r ^ 3 * roundVolumeDensityProfile r = 4 / 3 := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun r _ => hasDerivAt_roundVolumeDensityPrimitive r) (fun r hr => ?_) tendsto_roundVolumeDensityPrimitive_atTop]
  · simp [roundVolumeDensityPrimitive]; norm_num
  · have : 0 < r := hr
    unfold roundVolumeDensityProfile; positivity

theorem measureReal_ball_zero_one : (volume : Measure RealFourSpace).real (ball 0 1) = Real.pi ^ 2 / 2 := by
  rw [measureReal_def, EuclideanSpace.volume_ball]
  simp
  have hg : Real.Gamma (4 / 2 + 1) = 2 := by
    rw [show (4 : ℝ) / 2 + 1 = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; simp [Nat.factorial]
  have hs : √Real.pi ^ 4 = Real.pi ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt Real.pi_pos.le]
  rw [hg, hs, ENNReal.toReal_ofReal (by positivity)]

theorem integral_stereographicSphere_volumeDensity : ∫ y, Frame.stereographicSphere.volumeDensity y = 8 * Real.pi ^ 2 / 3 := by
  simp_rw [stereographicSphere_volumeDensity_eq_profile]
  rw [integral_fun_norm_addHaar volume roundVolumeDensityProfile, measureReal_ball_zero_one]
  simp only [smul_eq_mul, nsmul_eq_mul, finrank_euclideanSpace_fin]
  rw [integral_Ioi_pow_three_mul_roundVolumeDensityProfile]; ring

end MonopoleEquations.RoundSphereVolume

namespace MonopoleEquations.RoundSphereVolume
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] [BorelSpace X]

theorem measurable_chart_symm (T : InversionChartPair X) (a : Fin 2) : Measurable (T.chart a).symm := by
  have h : ContinuousOn (T.chart a).symm Set.univ := by
    rw [← T.chart_target_eq_univ a]; exact (T.chart a).continuousOn_symm
  exact (continuousOn_univ.mp h).measurable

theorem integrable_stereographicSphere_volumeDensity : Integrable Frame.stereographicSphere.volumeDensity :=
  Integrable.of_integral_ne_zero (by rw [integral_stereographicSphere_volumeDensity]; positivity)

theorem lintegral_ofReal_stereographicSphere_volumeDensity : ∫⁻ y, ENNReal.ofReal (Frame.stereographicSphere.volumeDensity y) = ENNReal.ofReal (8 * Real.pi ^ 2 / 3) := by
  rw [← integral_stereographicSphere_volumeDensity, ofReal_integral_eq_lintegral_ofReal integrable_stereographicSphere_volumeDensity (ae_of_all _ fun y => ?_)]
  show 0 ≤ Frame.stereographicSphere.volumeDensity y
  rw [stereographicSphere_volumeDensity_eq_profile]; unfold roundVolumeDensityProfile; positivity

theorem volume_univ_of_frame_eq_stereographicSphere (T : InversionChartPair X) (G : OrthonormalFrameMetric T.toFiniteAtlas) (he : ∀ a, G.frame a = Frame.stereographicSphere) :
    G.frameVolumeMeasure Set.univ = ENNReal.ofReal (8 * Real.pi ^ 2 / 3) := by
  have he' : ∀ a : Fin 2, G.frame a = Frame.stereographicSphere := he
  have hS0 : (T.chart 0).target ∩ (T.chart 0).symm ⁻¹'
      ((T.chart 0).source \ ⋃ b ∈ Set.Iio (0 : Fin 2), (T.chart b).source) = Set.univ := by
    ext y
    have hy : y ∈ (T.chart 0).target := by rw [T.chart_target_eq_univ 0]; trivial
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_univ, iff_true]
    refine ⟨hy, (T.chart 0).map_target hy, ?_⟩
    simp
  have hS1 : (T.chart 1).target ∩ (T.chart 1).symm ⁻¹'
      ((T.chart 1).source \ ⋃ b ∈ Set.Iio (1 : Fin 2), (T.chart b).source) ⊆ {0} := by
    intro y hy
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_sdiff, Set.mem_iUnion,
      not_exists] at hy
    have h0 : (T.chart 1).symm y ∉ (T.chart 0).source := fun h => hy.2.2 0 (by decide) h
    have := (T.symm_mem_source_iff_ne_zero 1 0 (by decide) y).not.mp h0
    simpa using this
  have hnull := measure_mono_null hS1 (measure_singleton (μ := (volume : Measure RealFourSpace)) 0)
  unfold OrthonormalFrameMetric.frameVolumeMeasure
  show (∑ a : Fin 2, Measure.map (T.chart a).symm ((volume.restrict ((T.chart a).target ∩
    (T.chart a).symm ⁻¹' ((T.chart a).source \ ⋃ b ∈ Set.Iio a, (T.chart b).source))).withDensity
      fun x => ENNReal.ofReal ((G.frame a).volumeDensity x))) Set.univ = _
  rw [Measure.coe_finsetSum, Finset.sum_apply, Fin.sum_univ_two,
    Measure.map_apply (measurable_chart_symm T 0) MeasurableSet.univ,
    Measure.map_apply (measurable_chart_symm T 1) MeasurableSet.univ]
  simp only [Set.preimage_univ]
  rw [withDensity_apply _ MeasurableSet.univ, withDensity_apply _ MeasurableSet.univ]
  simp only [Measure.restrict_univ]
  rw [hS0, Measure.restrict_univ, setLIntegral_measure_zero _ _ hnull, add_zero, he' 0]
  exact lintegral_ofReal_stereographicSphere_volumeDensity

end MonopoleEquations.RoundSphereVolume

namespace MonopoleEquations
open MonopoleEquations.RoundSphereVolume

theorem sphereVolumeEq : SphereVolumeEq := ⟨integral_stereographicSphere_volumeDensity, fun T G he => by
  unfold OrthonormalFrameMetric.integral
  show ∫ _, (1 : ℝ) ∂G.frameVolumeMeasure = _
  rw [integral_const, smul_eq_mul, mul_one, measureReal_def, volume_univ_of_frame_eq_stereographicSphere T G he,
    ENNReal.toReal_ofReal (by positivity)]⟩

instance instFactRoundSphereVolume : Fact SphereVolumeEq := ⟨sphereVolumeEq⟩

end MonopoleEquations
