import MonopoleEquations.RadialAndCylinderGauges.SliceIntegralBounds
open scoped RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace DbarL2Estimates
open PlanarFieldEquations

lemma integral_mul_sq_le_integral_sq_mul_integral_sq (u w : ℂ → ℝ) (hu : Continuous u) (hw : Continuous w) (cu : HasCompactSupport u)
    (cw : HasCompactSupport w) (hu0 : ∀ z, 0 ≤ u z) (hw0 : ∀ z, 0 ≤ w z) :
    (∫ z, u z * w z) ^ 2 ≤ (∫ z, u z ^ 2) * ∫ z, w z ^ 2 := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume) Real.HolderConjugate.two_two
    (Eventually.of_forall hu0) (Eventually.of_forall hw0) (hu.memLp_of_hasCompactSupport cu)
    (hw.memLp_of_hasCompactSupport cw)
  simp_rw [Real.rpow_two] at h
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h
  have h0 : 0 ≤ ∫ z, u z * w z := integral_nonneg fun z => mul_nonneg (hu0 z) (hw0 z)
  calc _ ≤ (√(∫ z, u z ^ 2) * √(∫ z, w z ^ 2)) ^ 2 := pow_le_pow_left₀ h0 h 2
    _ = _ := by
      rw [mul_pow, Real.sq_sqrt (integral_nonneg fun z => sq_nonneg _),
        Real.sq_sqrt (integral_nonneg fun z => sq_nonneg _)]

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma fderiv_norm_sq_apply_eq_inner (f : ℂ → E) (hf : ContDiff ℝ 1 f) (z v : ℂ) :
    |fderiv ℝ (fun x => ‖f x‖ ^ 2) z v| ≤ 2 * (‖f z‖ * ‖fderiv ℝ f z v‖) := by
  rw [(((hf.differentiable one_ne_zero) z).hasFDerivAt.norm_sq).fderiv]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, nsmul_eq_mul,
    Nat.cast_ofNat, innerSL_apply_apply]
  rw [abs_mul, abs_two]
  exact mul_le_mul_of_nonneg_left (by simpa using abs_real_inner_le_norm (f z) (fderiv ℝ f z v))
    zero_le_two

theorem integral_norm_pow_four_le (f : ℂ → E) (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    ∫ z, ‖f z‖ ^ 4 ≤ 4 * (∫ z, ‖f z‖ ^ 2) * ∫ z, (‖derivAlongReal f z‖ ^ 2 + ‖derivAlongImag f z‖ ^ 2) := by
  set F : ℂ → ℝ := fun x => ‖f x‖ ^ 2 with hFd
  have hF : ContDiff ℝ 1 F := hf.norm_sq ℝ
  have cF : HasCompactSupport F := HasCompactSupport.intro hc.isCompact fun z hz => by
    simp [F, apply_eq_zero_of_not_mem_tsupport hz]
  have dF' : Differentiable ℝ F := hF.differentiable one_ne_zero
  have cd : ∀ v, Continuous fun z => fderiv ℝ F z v := fun v =>
    (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have sd : ∀ v, HasCompactSupport fun z => fderiv ℝ F z v := fun v => cF.fderiv_apply (𝕜 := ℝ) v
  have sda : ∀ v, HasCompactSupport fun z => |fderiv ℝ F z v| := fun v =>
    HasCompactSupport.intro cF.isCompact fun z hz => by simp [fderiv_eq_zero_of_not_mem_tsupport hz]
  have ida : ∀ v, Integrable fun z => |fderiv ℝ F z v| := fun v =>
    (cd v).abs.integrable_of_hasCompactSupport (sda v)
  have hmp := Complex.volume_preserving_equiv_real_prod.symm
  have hme := Complex.measurableEquivRealProd.symm.measurableEmbedding
  have ia : ∀ v, Integrable fun p => |fderiv ℝ F (Complex.measurableEquivRealProd.symm p) v| :=
    fun v => (hmp.integrable_comp_emb hme).2 (ida v)
  have iF2 : Integrable fun z => F z ^ 2 :=
    (hF.continuous.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hc.isCompact fun z hz => by simp [F, apply_eq_zero_of_not_mem_tsupport hz])
  have iG2 : Integrable fun p => F (Complex.measurableEquivRealProd.symm p) ^ 2 :=
    (hmp.integrable_comp_emb hme).2 iF2
  have pcT : ∀ h : ℝ, Continuous fun s : ℝ => (⟨s, h⟩ : ℂ) := fun h =>
    continuous_iff_continuousAt.2 fun s => (hasDerivAt_mk_left h s).continuousAt
  have pcH : ∀ t : ℝ, Continuous fun s : ℝ => (⟨t, s⟩ : ℂ) := fun t =>
    continuous_iff_continuousAt.2 fun s => (hasDerivAt_mk_right t s).continuousAt
  have key := integral_sq_le_mul_integral_of_le_slice_integrals (fun p => F (Complex.measurableEquivRealProd.symm p))
    (fun p => |fderiv ℝ F (Complex.measurableEquivRealProd.symm p) 1|)
    (fun p => |fderiv ℝ F (Complex.measurableEquivRealProd.symm p) Complex.I|)
    (fun p => sq_nonneg _) (ia 1) (ia Complex.I) iG2
    (fun t h => le_integral_abs_deriv_of_hasCompactSupport (fun s => F ⟨s, h⟩) (fun s => fderiv ℝ F ⟨s, h⟩ 1)
      (fun s => (dF' _).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_mk_left h s))
      (hasCompactSupport_comp_of_abs_le_norm F cF _ fun s => by simpa using Complex.abs_re_le_norm (⟨s, h⟩ : ℂ))
      (((cd 1).comp (pcT h)).integrable_of_hasCompactSupport
        (hasCompactSupport_comp_of_abs_le_norm _ (sd 1) _ fun s => by simpa using Complex.abs_re_le_norm (⟨s, h⟩ : ℂ))) t)
    (fun t h => le_integral_abs_deriv_of_hasCompactSupport (fun s => F ⟨t, s⟩) (fun s => fderiv ℝ F ⟨t, s⟩ Complex.I)
      (fun s => (dF' _).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_mk_right t s))
      (hasCompactSupport_comp_of_abs_le_norm F cF _ fun s => by simpa using Complex.abs_im_le_norm (⟨t, s⟩ : ℂ))
      (((cd Complex.I).comp (pcH t)).integrable_of_hasCompactSupport
        (hasCompactSupport_comp_of_abs_le_norm _ (sd Complex.I) _ fun s => by simpa using Complex.abs_im_le_norm (⟨t, s⟩ : ℂ))) h)
  rw [hmp.integral_comp' (fun z => F z ^ 2),
    hmp.integral_comp' (fun z => |fderiv ℝ F z 1|),
    hmp.integral_comp' (fun z => |fderiv ℝ F z Complex.I|)] at key
  have e4 : ∫ z, ‖f z‖ ^ 4 = ∫ z, F z ^ 2 := by
    congr 1; funext z; simp only [F]; ring
  have cfn : Continuous fun z => ‖f z‖ := hf.continuous.norm
  have sfn : HasCompactSupport fun z => ‖f z‖ :=
    HasCompactSupport.intro hc.isCompact fun z hz => by simp [apply_eq_zero_of_not_mem_tsupport hz]
  have cdf : ∀ v, Continuous fun z => ‖fderiv ℝ f z v‖ := fun v =>
    ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).norm
  have sdf : ∀ v, HasCompactSupport fun z => ‖fderiv ℝ f z v‖ := fun v =>
    HasCompactSupport.intro hc.isCompact fun z hz => by simp [fderiv_eq_zero_of_not_mem_tsupport hz]
  have iI : ∀ v, Integrable fun z => ‖f z‖ * ‖fderiv ℝ f z v‖ := fun v =>
    (cfn.mul (cdf v)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hc.isCompact fun z hz => by simp [apply_eq_zero_of_not_mem_tsupport hz])
  have bA : ∀ v, ∫ z, |fderiv ℝ F z v| ≤ 2 * ∫ z, ‖f z‖ * ‖fderiv ℝ f z v‖ := fun v => by
    rw [← integral_const_mul]
    exact integral_mono (ida v) ((iI v).const_mul 2) (fun z => fderiv_norm_sq_apply_eq_inner f hf z v)
  have cI : ∀ v, (∫ z, ‖f z‖ * ‖fderiv ℝ f z v‖) ^ 2 ≤
      (∫ z, ‖f z‖ ^ 2) * ∫ z, ‖fderiv ℝ f z v‖ ^ 2 :=
    fun v => integral_mul_sq_le_integral_sq_mul_integral_sq _ _ cfn (cdf v) sfn (sdf v) (fun z => norm_nonneg _) (fun z => norm_nonneg _)
  have iQ : ∀ v, Integrable fun z => ‖fderiv ℝ f z v‖ ^ 2 := fun v =>
    ((cdf v).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hc.isCompact fun z hz => by simp [fderiv_eq_zero_of_not_mem_tsupport hz])
  simp only [derivAlongReal, derivAlongImag]
  rw [integral_add (iQ 1) (iQ Complex.I), e4]
  have hP : 0 ≤ ∫ z, ‖f z‖ ^ 2 := integral_nonneg fun z => sq_nonneg _
  have hQ : ∀ v, 0 ≤ ∫ z, ‖fderiv ℝ f z v‖ ^ 2 := fun v => integral_nonneg fun z => sq_nonneg _
  have hI : ∀ v, 0 ≤ ∫ z, ‖f z‖ * ‖fderiv ℝ f z v‖ := fun v =>
    integral_nonneg fun z => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hA : ∀ v, 0 ≤ ∫ z, |fderiv ℝ F z v| := fun v => integral_nonneg fun z => abs_nonneg _
  set P := ∫ z, ‖f z‖ ^ 2
  set Q1 := ∫ z, ‖fderiv ℝ f z 1‖ ^ 2
  set Q2 := ∫ z, ‖fderiv ℝ f z Complex.I‖ ^ 2
  set I1 := ∫ z, ‖f z‖ * ‖fderiv ℝ f z 1‖
  set I2 := ∫ z, ‖f z‖ * ‖fderiv ℝ f z Complex.I‖
  have hAB : (∫ z, |fderiv ℝ F z 1|) * (∫ z, |fderiv ℝ F z Complex.I|) ≤ 4 * (I1 * I2) := by
    have := mul_le_mul (bA 1) (bA Complex.I) (hA _) (by linarith [hI 1])
    linarith
  have hsq : (I1 * I2) ^ 2 ≤ (P * (Q1 + Q2)) ^ 2 := by
    have h1 : (I1 * I2) ^ 2 ≤ (P * Q1) * (P * Q2) := by
      rw [mul_pow]; exact mul_le_mul (cI 1) (cI Complex.I) (sq_nonneg _) (mul_nonneg hP (hQ 1))
    have h2 := mul_nonneg (sq_nonneg P)
      (by nlinarith [hQ 1, hQ Complex.I, mul_nonneg (hQ 1) (hQ Complex.I)] :
        0 ≤ Q1 ^ 2 + Q1 * Q2 + Q2 ^ 2)
    nlinarith [h1, h2]
  have hII : I1 * I2 ≤ P * (Q1 + Q2) :=
    (pow_le_pow_iff_left₀ (mul_nonneg (hI 1) (hI Complex.I))
      (mul_nonneg hP (add_nonneg (hQ 1) (hQ Complex.I))) two_ne_zero).1 hsq
  nlinarith [key, hAB, hII]

end
end DbarL2Estimates
end MonopoleEquations
