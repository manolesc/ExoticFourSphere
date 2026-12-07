import MonopoleEquations.WeightedAnalysis.InnerCutoffIntegralBound
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
open WeightedPuncturedPlane
namespace PuncturedPlaneCutoffEstimates

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

def farIntegrand (k : ℂ → W) (z : ℂ) : ℝ := ‖fderiv ℝ k z 1 - (Real.tanh z.re / 2) • k z‖ ^ 2 +
  ‖fderiv ℝ k z Complex.I - (Real.tanh z.im / 2) • k z‖ ^ 2

theorem measurableSet_outsideUnitDisk : MeasurableSet outsideUnitDisk := measurableSet_lt measurable_const measurable_norm

theorem norm_apply_sub_smul_sq_le (L : ℂ →L[ℝ] W) {v : ℂ} (hv : ‖v‖ = 1) (b : W) {T : ℝ} (hT : T ^ 2 ≤ 1) :
    ‖L v - (T / 2) • b‖ ^ 2 ≤ 2 * ‖L‖ ^ 2 + ‖b‖ ^ 2 := by
  have e1 := norm_add_sq_le (L v) (-((T / 2) • b))
  rw [← sub_eq_add_neg, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at e1
  have e2 : ‖L v‖ ≤ ‖L‖ := by simpa [hv] using L.le_opNorm v
  have e3 : ‖L v‖ ^ 2 ≤ ‖L‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) e2 2
  nlinarith [sq_nonneg ‖b‖, mul_le_mul_of_nonneg_right hT (sq_nonneg ‖b‖)]

theorem norm_sq_div_four_le (a b : W) (T : ℝ) (hT : T ^ 2 ≤ 1) :
    ‖b‖ ^ 2 / 4 ≤ ‖a - (T / 2) • b‖ ^ 2 + ((1 - T ^ 2) * ‖b‖ ^ 2 + T * (2 * ⟪b, a⟫)) / 2 := by
  rw [norm_sub_sq_real, norm_smul, inner_smul_right, real_inner_comm, Real.norm_eq_abs, mul_pow, sq_abs]
  nlinarith [sq_nonneg ‖a‖, mul_le_mul_of_nonneg_right hT (sq_nonneg ‖b‖)]

theorem fderiv_mul_apply {c d : ℂ → ℝ} {z : ℂ} (hc : DifferentiableAt ℝ c z) (hd : DifferentiableAt ℝ d z)
    (v : ℂ) : fderiv ℝ (fun w => c w * d w) z v = c z * fderiv ℝ d z v + d z * fderiv ℝ c z v := by
  rw [show (fun w => c w * d w) = c * d from rfl, (hc.hasFDerivAt.mul hd.hasFDerivAt).fderiv]
  simp

theorem differentiableAt_of_isScaledDerivBounded {φ : ℂ → ℝ} (h : IsScaledDerivBounded 0 φ) {z : ℂ} (hz : z ∈ originComplement) : DifferentiableAt ℝ φ z :=
  (h.contDiffOn.contDiffAt (isOpen_puncturedPlane.mem_nhds hz)).differentiableAt (by simp)

theorem isRapidlyDecaying_lengthScale_mul_mul [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] {φ h : ℂ → ℝ} (hφ : IsScaledDerivBounded 0 φ) (hh : IsRapidlyDecaying h)
    (hs : ∀ z, ‖z‖ ≤ 1 → h z = 0) : IsRapidlyDecaying fun z => lengthScale z * (φ z * h z) := by
  obtain ⟨-, -, h3, -⟩ := (Fact.out : ScaleFunctionsProperties)
  obtain ⟨-, -, hq, -⟩ := (Fact.out : ScaledDerivBoundedCalculus) ℝ ℝ ℝ
  intro p
  refine hq p _ _ (isRapidlyDecaying_mul hφ hh p) fun z _ => ?_
  by_cases hz : ‖z‖ ≤ 1
  · simp [hs z hz]
  · rw [((h3 z).2.2.2.2.2.2 (not_le.mp hz).le).1, one_mul]

theorem integral_norm_sq_div_two_le_integral_farIntegrand [Fact ScaleFunctionsProperties] [Fact WeightClassProperties] [Fact ScaledDerivBoundedCalculus] [Fact IntegralDerivVanishes] {k : ℂ → W} (hk : IsRapidlyDecaying k)
    (hs : ∀ z, ‖z‖ ≤ 1 → k z = 0) :
    Integrable (fun z => ‖k z‖ ^ 2) ∧ Integrable (farIntegrand k) ∧ (∫ z, ‖k z‖ ^ 2) / 2 ≤ ∫ z, farIntegrand k z := by
  obtain ⟨-, -, -, -, -, -, -, -, -, htr, hti, -⟩ := (Fact.out : WeightClassProperties)
  have hJ := integrable_weightedJetDensity hk
  have hsm := (hk 0).contDiffOn
  have hkc : ContinuousOn k originComplement := hsm.continuousOn
  have hDc : ContinuousOn (fderiv ℝ k) originComplement := hsm.continuousOn_fderiv_of_isOpen isOpen_puncturedPlane (by simp)
  have hh := isRapidlyDecaying_norm_sq hk
  have hhs : ∀ z, ‖z‖ ≤ 1 → ‖k z‖ ^ 2 = 0 := fun z hz => by simp [hs z hz]
  have i1 : Integrable (fun z => ‖k z‖ ^ 2) := by
    refine hJ.mono' (aestronglyMeasurable_of_continuousOn_puncturedPlane (hkc.norm.pow 2)) ?_
    filter_upwards [ae_mem_puncturedPlane] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact norm_sq_le_weightedJetDensity k z
  have i2 : Integrable (farIntegrand k) := by
    refine (hJ.const_mul 6).mono' (aestronglyMeasurable_of_continuousOn_puncturedPlane
      ((((hDc.clm_apply continuousOn_const).sub ((htr.contDiffOn.continuousOn.div_const 2).smul hkc)).norm.pow 2).add
       (((hDc.clm_apply continuousOn_const).sub ((hti.contDiffOn.continuousOn.div_const 2).smul hkc)).norm.pow 2))) ?_
    filter_upwards [ae_mem_puncturedPlane] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (by unfold farIntegrand; positivity)]
    have e1 := norm_apply_sub_smul_sq_le (fderiv ℝ k z) (v := 1) (by simp) (k z) (tanh_sq_le_one z.re)
    have e2 := norm_apply_sub_smul_sq_le (fderiv ℝ k z) (v := Complex.I) (by simp) (k z) (tanh_sq_le_one z.im)
    have e3 := norm_fderiv_sq_le_weightedJetDensity k z
    have e4 := norm_sq_le_weightedJetDensity k z
    unfold farIntegrand; nlinarith
  have d1 := (Fact.out : IntegralDerivVanishes).1 _ 1 (isRapidlyDecaying_lengthScale_mul_mul htr hh hhs)
  have d2 := (Fact.out : IntegralDerivVanishes).1 _ Complex.I (isRapidlyDecaying_lengthScale_mul_mul hti hh hhs)
  refine ⟨i1, i2, ?_⟩
  have pI : ∀ z ∈ originComplement, ‖k z‖ ^ 2 / 2 ≤ farIntegrand k z +
      (fderiv ℝ (fun w => Real.tanh w.re * ‖k w‖ ^ 2) z 1 / 2 +
        fderiv ℝ (fun w => Real.tanh w.im * ‖k w‖ ^ 2) z Complex.I / 2) := by
    intro z hz
    have hkd := differentiableAt_of_isRapidlyDecaying hk hz
    have hhd : DifferentiableAt ℝ (fun w => ‖k w‖ ^ 2) z := (hkd.norm_sq (𝕜 := ℝ))
    rw [fderiv_mul_apply (differentiableAt_of_isScaledDerivBounded htr hz) hhd, fderiv_mul_apply (differentiableAt_of_isScaledDerivBounded hti hz) hhd, fderiv_norm_sq_comp_apply hkd,
      fderiv_norm_sq_comp_apply hkd, fderiv_tanh_re_apply_one, fderiv_tanh_im_apply_I]
    have a1 := norm_sq_div_four_le (fderiv ℝ k z 1) (k z) _ (tanh_sq_le_one z.re)
    have a2 := norm_sq_div_four_le (fderiv ℝ k z Complex.I) (k z) _ (tanh_sq_le_one z.im)
    unfold farIntegrand
    nlinarith
  calc (∫ z, ‖k z‖ ^ 2) / 2 = ∫ z, ‖k z‖ ^ 2 / 2 := (integral_div _ _).symm
    _ ≤ ∫ z, (farIntegrand k z + (fderiv ℝ (fun w => Real.tanh w.re * ‖k w‖ ^ 2) z 1 / 2 +
        fderiv ℝ (fun w => Real.tanh w.im * ‖k w‖ ^ 2) z Complex.I / 2)) :=
        integral_mono_ae (i1.div_const _) (i2.add ((d1.1.div_const _).add (d2.1.div_const _)))
          (by filter_upwards [ae_mem_puncturedPlane] with z hz; exact pI z hz)
    _ = _ := by
      have hi : Integrable (fun z => fderiv ℝ (fun w => Real.tanh w.re * ‖k w‖ ^ 2) z 1 / 2 +
          fderiv ℝ (fun w => Real.tanh w.im * ‖k w‖ ^ 2) z Complex.I / 2) :=
        (d1.1.div_const 2).add (d2.1.div_const 2)
      rw [integral_add i2 hi,
        integral_add (d1.1.div_const _) (d2.1.div_const _), integral_div, integral_div, d1.2, d2.2]
      ring

end PuncturedPlaneCutoffEstimates
end MonopoleEquations
