import MonopoleEquations.BubbleTreeModels.RescalingScaleBound
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace EnergyConcentrationRescaling

theorem det_ne_zero_of_isInvertible {L : RealFourSpace →L[ℝ] RealFourSpace} (hL : L.IsInvertible) : L.det ≠ 0 := by
  obtain ⟨Le, rfl⟩ := hL
  exact (LinearEquiv.isUnit_det' Le.toLinearEquiv).ne_zero

theorem integral_comp_continuousLinearEquiv (Le : RealFourSpace ≃L[ℝ] RealFourSpace) (k : RealFourSpace → ℝ) :
    ∫ w, k (Le w) = |(Le : RealFourSpace →L[ℝ] RealFourSpace).det|⁻¹ * ∫ x, k x := by
  have hd : LinearMap.det (Le.toLinearEquiv : RealFourSpace →ₗ[ℝ] RealFourSpace) ≠ 0 :=
    (LinearEquiv.isUnit_det' Le.toLinearEquiv).ne_zero
  have hm := Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := (volume : Measure RealFourSpace)) hd
  have emb : MeasurableEmbedding (Le : RealFourSpace → RealFourSpace) := Le.toHomeomorph.measurableEmbedding
  have e1 : ∫ w, k (Le w) = ∫ x, k x ∂(Measure.map (Le.toLinearEquiv : RealFourSpace →ₗ[ℝ] RealFourSpace) volume) :=
    (emb.integral_map k).symm
  rw [e1, hm, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul, abs_inv]
  rfl

theorem rescaledPairing_eq_integral {L : RealFourSpace →L[ℝ] RealFourSpace} (hL : L.IsInvertible) {μ : ℝ} (hμ : 0 < μ) (y : RealFourSpace) (φ f : RealFourSpace → ℝ) :
    rescaledPairing f L y μ φ = |L.det| * μ ^ 4 * ∫ w, φ w * f (y + μ • L w) := by
  obtain ⟨Le, rfl⟩ := hL
  set g : RealFourSpace → ℝ := fun u => φ (μ⁻¹ • Le.symm (u - y)) * f u with hg
  have h1 : ∀ w, φ w * f (y + μ • (Le : RealFourSpace →L[ℝ] RealFourSpace) w) = (fun v => g (y + μ • v)) (Le w) := by
    intro w
    simp only [hg, add_sub_cancel_left, map_smul, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply, smul_smul, inv_mul_cancel₀ hμ.ne', one_smul]
  simp_rw [h1]
  rw [integral_comp_continuousLinearEquiv Le (fun v => g (y + μ • v)), Measure.integral_comp_smul (volume : Measure RealFourSpace) (fun x => g (y + x)) μ,
    integral_add_left_eq_self, finrank_euclideanSpace_fin, smul_eq_mul]
  have hd := det_ne_zero_of_isInvertible (L := (Le : RealFourSpace →L[ℝ] RealFourSpace)) ⟨Le, rfl⟩
  have hμ4 : |(μ ^ 4)⁻¹| = (μ ^ 4)⁻¹ := abs_of_pos (by positivity)
  rw [hμ4]
  unfold rescaledPairing
  rw [ContinuousLinearMap.inverse_equiv]
  have hk : |(Le : RealFourSpace →L[ℝ] RealFourSpace).det| * μ ^ 4 * (|(Le : RealFourSpace →L[ℝ] RealFourSpace).det|⁻¹ * ((μ ^ 4)⁻¹ * ∫ x, g x)) = ∫ x, g x := by
    field_simp
  rw [hk]
  rfl

theorem rescaledPairing_bumpMul_le_three_mul_integral {f E : RealFourSpace → ℝ} {L : RealFourSpace →L[ℝ] RealFourSpace} (hL : L.IsInvertible) {μ : ℝ} (hμ : 0 < μ) (y : RealFourSpace)
    {h : RealFourSpace → ℝ} (hh0 : ∀ w, 0 ≤ h w) (hf0 : 0 ≤ f)
    (hbd : ∀ w, ‖w‖ ≤ 2 → f (y + μ • L w) * |L.det| ≤ 3 * E (y + μ • L w))
    (hI : Integrable fun w => bumpMul h w * (μ ^ 4 * E (y + μ • L w))) :
    rescaledPairing f L y μ (bumpMul h) ≤ 3 * ∫ w, bumpMul h w * (μ ^ 4 * E (y + μ • L w)) := by
  rw [rescaledPairing_eq_integral hL hμ, ← integral_const_mul, ← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun w => ?_) (hI.const_mul 3)
    (Eventually.of_forall fun w => ?_)
  · simp only [Pi.zero_apply]
    exact mul_nonneg (by positivity) (mul_nonneg (bumpMul_nonneg hh0 w) (hf0 _))
  · by_cases hb : bumpMul h w = 0
    · simp [hb]
    · have hw := norm_le_two_of_bumpMul_ne_zero hb
      have h3 := hbd w hw
      have hb0 := bumpMul_nonneg hh0 w
      have hμ4 : 0 ≤ μ ^ 4 := by positivity
      calc |L.det| * μ ^ 4 * (bumpMul h w * f (y + μ • L w))
          = bumpMul h w * μ ^ 4 * (f (y + μ • L w) * |L.det|) := by ring
        _ ≤ bumpMul h w * μ ^ 4 * (3 * E (y + μ • L w)) :=
            mul_le_mul_of_nonneg_left h3 (mul_nonneg hb0 hμ4)
        _ = 3 * (bumpMul h w * (μ ^ 4 * E (y + μ • L w))) := by ring

theorem eventually_massWeightedVariance_lt {ι : Type} {l : Filter ι} (f E : ι → RealFourSpace → ℝ) (L : ι → RealFourSpace →L[ℝ] RealFourSpace) (y : ι → RealFourSpace)
    (μ : ι → ℝ) (c : ℝ) (w₀ : RealFourSpace)
    (hgood : ∀ᶠ n in l, Integrable (f n) ∧ 0 ≤ f n ∧ (L n).IsInvertible ∧ 0 < μ n ∧
      (∀ w, ‖w‖ ≤ 2 → f n (y n + μ n • L n w) * |(L n).det| ≤ 3 * E n (y n + μ n • L n w)) ∧
      ∀ h : RealFourSpace → ℝ, Continuous h → Integrable fun w => bumpMul h w * (μ n ^ 4 * E n (y n + μ n • L n w)))
    (hlim : ∀ φ : RealFourSpace → ℝ, Continuous φ → HasCompactSupport φ →
      Tendsto (fun n => ∫ w, φ w * (μ n ^ 4 * E n (y n + μ n • L n w))) l (𝓝 (c * φ w₀)))
    {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n in l, massWeightedVariance (f n) (L n) (y n) (μ n) < δ := by
  have t1 := hlim _ (continuous_bumpMul (h := fun _ => (1 : ℝ)) continuous_const) (hasCompactSupport_bumpMul _)
  have t2 := hlim _ (continuous_bumpMul (h := fun w => ‖w - w₀‖ ^ 2) (by fun_prop)) (hasCompactSupport_bumpMul _)
  have t := (t1.mul t2).const_mul 9
  have h0 : 9 * ((c * bumpMul (fun _ => (1 : ℝ)) w₀) * (c * bumpMul (fun w => ‖w - w₀‖ ^ 2) w₀)) = 0 := by
    simp [bumpMul]
  rw [h0] at t
  filter_upwards [hgood, t (Iio_mem_nhds hδ)] with n hg ht
  obtain ⟨hfi, hf0, hL, hμ, hbd, hI⟩ := hg
  simp only [mem_preimage, mem_Iio] at ht
  have S := massWeightedVariance_le hfi (L n) (y n) (μ n) w₀
  have a1 := rescaledPairing_bumpMul_le_three_mul_integral hL hμ (y n) (h := fun _ => 1) (fun _ => zero_le_one) hf0 hbd (hI _ continuous_const)
  have a2 := rescaledPairing_bumpMul_le_three_mul_integral hL hμ (y n) (h := fun w => ‖w - w₀‖ ^ 2) (fun _ => sq_nonneg _) hf0 hbd
    (hI _ (by fun_prop))
  have b1 := rescaledPairing_bumpMul_nonneg hf0 (L n) (y n) (μ n) (h := fun _ => 1) (fun _ => zero_le_one)
  have b2 := rescaledPairing_bumpMul_nonneg hf0 (L n) (y n) (μ n) (h := fun w => ‖w - w₀‖ ^ 2) (fun _ => sq_nonneg _)
  calc massWeightedVariance (f n) (L n) (y n) (μ n) ≤ _ := S
    _ ≤ _ := mul_le_mul a1 a2 b2 (by linarith)
    _ < δ := by linarith

theorem exists_uniform_bounds_of_continuousAt_isInvertible {D : ℝ × RealFourSpace → RealFourSpace →L[ℝ] RealFourSpace} {p₀ : ℝ × RealFourSpace} (hD : ContinuousAt D p₀)
    (hinv : (D p₀).IsInvertible) :
    ∃ ε > 0, ∃ κ > 0, ∀ p, dist p p₀ < ε → |(D p₀).det| / 2 ≤ |(D p).det| ∧
      |(D p).det| ≤ 3 * |(D p₀).det| / 2 ∧ ‖D p‖ ≤ ‖D p₀‖ + 1 ∧ ∀ v, κ * ‖v‖ ≤ ‖D p v‖ := by
  have hd : 0 < |(D p₀).det| := abs_pos.2 (det_ne_zero_of_isInvertible hinv)
  obtain ⟨Le, hLe⟩ := hinv
  set c₀ := (‖(Le.symm : RealFourSpace →L[ℝ] RealFourSpace)‖ + 1)⁻¹ with hc₀
  have hc₀p : 0 < c₀ := by positivity
  have hdet : ContinuousAt (fun p => (D p).det) p₀ :=
    ContinuousLinearMap.continuous_det.continuousAt.comp hD
  obtain ⟨ε1, hε1, h1⟩ := Metric.continuousAt_iff.1 hdet _ (half_pos hd)
  obtain ⟨ε2, hε2, h2⟩ := Metric.continuousAt_iff.1 hD _ (lt_min one_pos (half_pos hc₀p))
  refine ⟨min ε1 ε2, lt_min hε1 hε2, c₀ / 2, half_pos hc₀p, fun p hp => ?_⟩
  have q1 := h1 (lt_of_lt_of_le hp (min_le_left _ _))
  have q2 := h2 (lt_of_lt_of_le hp (min_le_right _ _))
  rw [Real.dist_eq] at q1
  rw [dist_eq_norm] at q2
  have q2a : ‖D p - D p₀‖ < 1 := lt_of_lt_of_le q2 (min_le_left _ _)
  have q2b : ‖D p - D p₀‖ < c₀ / 2 := lt_of_lt_of_le q2 (min_le_right _ _)
  refine ⟨?_, ?_, ?_, fun v => ?_⟩
  · have := abs_sub_abs_le_abs_sub (D p₀).det (D p).det
    rw [abs_sub_comm] at this; linarith
  · have := abs_sub_abs_le_abs_sub (D p).det (D p₀).det
    linarith
  · have := norm_le_norm_add_norm_sub' (D p) (D p₀)
    linarith
  · have l0 : c₀ * ‖v‖ ≤ ‖D p₀ v‖ := by
      have e1 : ‖v‖ ≤ ‖(Le.symm : RealFourSpace →L[ℝ] RealFourSpace)‖ * ‖D p₀ v‖ := by
        have : v = (Le.symm : RealFourSpace →L[ℝ] RealFourSpace) (D p₀ v) := by rw [← hLe]; simp
        calc ‖v‖ = ‖(Le.symm : RealFourSpace →L[ℝ] RealFourSpace) (D p₀ v)‖ := by rw [← this]
          _ ≤ _ := ContinuousLinearMap.le_opNorm _ _
      rw [hc₀, inv_mul_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg (D p₀ v)]
    have l1 : ‖(D p - D p₀) v‖ ≤ c₀ / 2 * ‖v‖ :=
      ((D p - D p₀).le_opNorm v).trans (mul_le_mul_of_nonneg_right q2b.le (norm_nonneg v))
    have l2 : ‖D p₀ v‖ ≤ ‖D p v‖ + ‖(D p - D p₀) v‖ := by
      have : D p₀ v = D p v - (D p - D p₀) v := by simp
      rw [this]; exact norm_sub_le _ _
    linarith

end EnergyConcentrationRescaling
end MonopoleEquations
