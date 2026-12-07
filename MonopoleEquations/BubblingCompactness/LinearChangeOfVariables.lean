import MonopoleEquations.BubblingCompactness.RescaledFrameVectors
open scoped ContDiff Topology
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.EllipsoidMeanDerivative

theorem finrank_realFourSpace : Module.finrank ℝ RealFourSpace = 4 := finrank_euclideanSpace_fin

theorem map_continuousLinearEquiv_volume (Tq : RealFourSpace ≃L[ℝ] RealFourSpace) :
    Measure.map (Tq.toHomeomorph.toMeasurableEquiv : RealFourSpace ≃ᵐ RealFourSpace) volume =
      ENNReal.ofReal |(LinearMap.det (Tq : RealFourSpace →ₗ[ℝ] RealFourSpace))⁻¹| • volume := by
  have hdet : LinearMap.det (Tq : RealFourSpace →ₗ[ℝ] RealFourSpace) ≠ 0 :=
    LinearEquiv.isUnit_det' Tq.toLinearEquiv |>.ne_zero
  rw [← Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet]
  rfl

theorem integral_comp_add_smul_linearEquiv (Tq : RealFourSpace ≃L[ℝ] RealFourSpace) (x : RealFourSpace) (t : ℝ) (g : RealFourSpace → ℝ) :
    ∫ z, g (x + t • Tq z) =
      |(t ^ 4)⁻¹| * (|(LinearMap.det (Tq : RealFourSpace →ₗ[ℝ] RealFourSpace))⁻¹| * ∫ y, g y) := by
  have hs := Measure.integral_comp_smul (volume : Measure RealFourSpace) (fun v => g (x + Tq v)) t
  simp only [finrank_realFourSpace, smul_eq_mul] at hs
  rw [show (∫ z, g (x + t • Tq z)) = ∫ z, g (x + Tq (t • z)) by simp [map_smul], hs]
  congr 1
  have h2 := integral_map_equiv (μ := (volume : Measure RealFourSpace))
    (Tq.toHomeomorph.toMeasurableEquiv : RealFourSpace ≃ᵐ RealFourSpace) (fun y => g (x + y))
  have h3 : ∫ v, g (x + Tq v) = ∫ y, g (x + y) ∂(Measure.map
      (Tq.toHomeomorph.toMeasurableEquiv : RealFourSpace ≃ᵐ RealFourSpace) volume) := by rw [h2]; rfl
  rw [h3, map_continuousLinearEquiv_volume, integral_smul_measure, integral_add_left_eq_self, smul_eq_mul,
    ENNReal.toReal_ofReal (abs_nonneg _)]

theorem integrable_comp_add_smul_linearEquiv (Tq : RealFourSpace ≃L[ℝ] RealFourSpace) (x : RealFourSpace) {t : ℝ} (ht : t ≠ 0) {g : RealFourSpace → ℝ}
    (hg : Integrable g) : Integrable (fun z => g (x + t • Tq z)) := by
  have h2 := (integrable_map_equiv (μ := (volume : Measure RealFourSpace))
    (Tq.toHomeomorph.toMeasurableEquiv : RealFourSpace ≃ᵐ RealFourSpace) (fun y => g (x + y))).1
  have h3 : Integrable (fun v => g (x + Tq v)) := by
    refine h2 ?_
    rw [map_continuousLinearEquiv_volume]
    exact (hg.comp_add_left x).smul_measure ENNReal.ofReal_ne_top
  have h := Integrable.comp_smul (μ := (volume : Measure RealFourSpace)) (f := fun v => g (x + Tq v)) h3 ht
  simpa [map_smul] using h

theorem abs_inv_det_le (Tq : RealFourSpace ≃L[ℝ] RealFourSpace) {K : ℝ} (hK : ‖(Tq.symm : RealFourSpace →L[ℝ] RealFourSpace)‖ ≤ K) :
    |(LinearMap.det (Tq : RealFourSpace →ₗ[ℝ] RealFourSpace))⁻¹| ≤ K ^ 4 := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans hK
  have hdinv : (LinearMap.det (Tq : RealFourSpace →ₗ[ℝ] RealFourSpace))⁻¹ = LinearMap.det (Tq.symm : RealFourSpace →ₗ[ℝ] RealFourSpace) := by
    have := LinearMap.det_comp (Tq : RealFourSpace →ₗ[ℝ] RealFourSpace) (Tq.symm : RealFourSpace →ₗ[ℝ] RealFourSpace)
    have hc : (Tq : RealFourSpace →ₗ[ℝ] RealFourSpace).comp (Tq.symm : RealFourSpace →ₗ[ℝ] RealFourSpace) = LinearMap.id := by
      ext v; simp
    rw [hc, LinearMap.det_id] at this
    exact (eq_inv_of_mul_eq_one_right this.symm).symm
  rw [hdinv]
  have himg := Measure.addHaar_image_linearMap (volume : Measure RealFourSpace)
    (Tq.symm : RealFourSpace →ₗ[ℝ] RealFourSpace) (ball 0 1)
  have hsub : (Tq.symm : RealFourSpace →ₗ[ℝ] RealFourSpace) '' ball 0 1 ⊆ closedBall 0 K := by
    rintro _ ⟨v, hv, rfl⟩
    rw [mem_closedBall_zero_iff]
    have hv' : ‖v‖ ≤ 1 := (mem_ball_zero_iff.mp hv).le
    calc ‖(Tq.symm : RealFourSpace →L[ℝ] RealFourSpace) v‖ ≤ ‖(Tq.symm : RealFourSpace →L[ℝ] RealFourSpace)‖ * ‖v‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ K * 1 := mul_le_mul hK hv' (norm_nonneg _) hK0
      _ = K := mul_one K
  have hm := measure_mono (μ := (volume : Measure RealFourSpace)) hsub
  rw [himg, Measure.addHaar_closedBall _ _ hK0, finrank_realFourSpace] at hm
  have hpos : (volume : Measure RealFourSpace) (ball 0 1) ≠ 0 := (measure_ball_pos _ _ one_pos).ne'
  have htop : (volume : Measure RealFourSpace) (ball 0 1) ≠ ⊤ := measure_ball_lt_top.ne
  have := (ENNReal.mul_le_mul_iff_left hpos htop).1 hm
  rwa [ENNReal.ofReal_le_ofReal_iff (by positivity)] at this

end MonopoleEquations.EllipsoidMeanDerivative
