import MonopoleEquations.WeightedAnalysis.CompactSupportDivergenceIntegral
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
open WeightedPuncturedPlane
namespace PuncturedPlaneDivergence

theorem fderiv_mul_apply_inv (g : ℂ → ℝ) (L : ℂ →L[ℝ] ℝ) {z : ℂ} (hz : z ≠ 0) (hg : DifferentiableAt ℝ g z) (v : ℂ) :
    fderiv ℝ (fun w => g w * L (w⁻¹)) z v = g z * L (v * -(z ^ 2)⁻¹) + L z⁻¹ * fderiv ℝ g z v := by
  have hi : HasFDerivAt (fun w : ℂ => w⁻¹)
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (-(z ^ 2)⁻¹)).restrictScalars ℝ) z :=
    (hasDerivAt_inv hz).hasFDerivAt.restrictScalars ℝ
  have hr : HasFDerivAt (fun w : ℂ => L (w⁻¹))
      (L.comp ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (-(z ^ 2)⁻¹)).restrictScalars ℝ)) z :=
    L.hasFDerivAt.comp z hi
  have hp : HasFDerivAt (fun w => g w * L (w⁻¹))
      (g z • L.comp ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (-(z ^ 2)⁻¹)).restrictScalars ℝ)
        + L z⁻¹ • fderiv ℝ g z) z := hg.hasFDerivAt.mul hr
  rw [hp.fderiv]
  simp

theorem fderiv_apply_eq_re_add_im (g : ℂ → ℝ) (z u : ℂ) :
    fderiv ℝ g z u = u.re * fderiv ℝ g z 1 + u.im * fderiv ℝ g z Complex.I := by
  have hu : u = u.re • (1 : ℂ) + u.im • Complex.I := by apply Complex.ext <;> simp
  conv_lhs => rw [hu]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

theorem fderiv_mul_re_inv_sub_fderiv_mul_im_inv (g : ℂ → ℝ) {z : ℂ} (hz : z ≠ 0) (hg : DifferentiableAt ℝ g z) :
    fderiv ℝ (fun w => g w * Complex.reCLM (w⁻¹)) z 1 - fderiv ℝ (fun w => g w * Complex.imCLM (w⁻¹)) z Complex.I
      = fderiv ℝ g z z / ‖z‖ ^ 2 := by
  rw [fderiv_mul_apply_inv g _ hz hg, fderiv_mul_apply_inv g _ hz hg, fderiv_apply_eq_re_add_im g z z]
  have hn : (‖z‖ ^ 2) ≠ 0 := by positivity
  generalize (z ^ 2)⁻¹ = w
  simp only [Complex.reCLM_apply, Complex.imCLM_apply, one_mul, Complex.neg_re, Complex.mul_im, Complex.neg_im,
    Complex.I_re, Complex.I_im, Complex.inv_re, Complex.inv_im, Complex.normSq_eq_norm_sq]
  field_simp
  ring

theorem fderiv_mul_im_inv_add_fderiv_mul_re_inv (g : ℂ → ℝ) {z : ℂ} (hz : z ≠ 0) (hg : DifferentiableAt ℝ g z) :
    fderiv ℝ (fun w => g w * Complex.imCLM (w⁻¹)) z 1 + fderiv ℝ (fun w => g w * Complex.reCLM (w⁻¹)) z Complex.I
      = fderiv ℝ g z (Complex.I * z) / ‖z‖ ^ 2 := by
  rw [fderiv_mul_apply_inv g _ hz hg, fderiv_mul_apply_inv g _ hz hg, fderiv_apply_eq_re_add_im g z (Complex.I * z)]
  have hn : (‖z‖ ^ 2) ≠ 0 := by positivity
  generalize (z ^ 2)⁻¹ = w
  simp only [Complex.reCLM_apply, Complex.imCLM_apply, one_mul, Complex.neg_re, Complex.mul_im, Complex.neg_im,
    Complex.mul_re, Complex.I_re, Complex.I_im, Complex.inv_re, Complex.inv_im, Complex.normSq_eq_norm_sq]
  field_simp
  ring

theorem isRapidlyDecaying_lengthScale_mul_re_im_inv [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] (g : ℂ → ℝ) (hg : IsRapidlyDecaying g)
    (h0 : ∀ z, 1 / 2 ≤ ‖z‖ → g z = 0) :
    IsRapidlyDecaying (fun z => lengthScale z * (g z * Complex.reCLM (z⁻¹))) ∧
      IsRapidlyDecaying (fun z => lengthScale z * (g z * Complex.imCLM (z⁻¹))) := by
  obtain ⟨-, -, -, hgeo4, -, -, -, -, -, -, -, -, hre, him⟩ := (Fact.out : ScaleFunctionsProperties)
  obtain ⟨-, -, hEq, -, -, hBil, -⟩ := (Fact.out : ScaledDerivBoundedCalculus) ℝ ℝ ℝ
  have key : ∀ z ∈ originComplement, lengthScale z * (g z * Complex.reCLM (z⁻¹)) = g z * (z.re / ‖z‖) ∧
      lengthScale z * (g z * Complex.imCLM (z⁻¹)) = -(g z * (z.im / ‖z‖)) := by
    intro z hz
    have hz0 : z ≠ 0 := hz
    have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
    simp only [Complex.reCLM_apply, Complex.imCLM_apply, Complex.inv_re, Complex.inv_im,
      Complex.normSq_eq_norm_sq]
    rcases le_or_gt ‖z‖ (1 / 2) with h | h
    · rw [((hgeo4 z hz).2.2 h).1]
      constructor <;> field_simp
    · rw [h0 z h.le]; simp
  constructor
  · intro p
    have := hBil (ContinuousLinearMap.mul ℝ ℝ) p 0 g _ (hg p) hre
    rw [add_zero] at this
    exact hEq p _ _ this fun z hz => by simpa using ((key z hz).1).symm
  · intro p
    have := hBil (-ContinuousLinearMap.mul ℝ ℝ) p 0 g _ (hg p) him
    rw [add_zero] at this
    exact hEq p _ _ this fun z hz => by simpa using ((key z hz).2).symm

end PuncturedPlaneDivergence
open PuncturedPlaneDivergence

theorem integralDerivVanishes [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] [Fact WeightClassProperties] [Fact ScaledDerivBoundedCalculus] [Fact CutoffProperties] :
    IntegralDerivVanishes := by
  refine ⟨fun g v hG => integrable_and_integral_fderiv_apply_eq_zero g v hG, fun g hg h0 => ?_⟩
  have hsm : ContDiffOn ℝ ∞ g originComplement := (hg 0).contDiffOn
  obtain ⟨r1, r2⟩ := isRapidlyDecaying_lengthScale_mul_re_im_inv g hg h0
  have a1 := fun v => integrable_and_integral_fderiv_apply_eq_zero (fun w => g w * Complex.reCLM (w⁻¹)) v r1
  have a2 := fun v => integrable_and_integral_fderiv_apply_eq_zero (fun w => g w * Complex.imCLM (w⁻¹)) v r2
  constructor
  · have e : (fun z => fderiv ℝ g z z / ‖z‖ ^ 2) =ᵐ[volume] fun z =>
        fderiv ℝ (fun w => g w * Complex.reCLM (w⁻¹)) z 1 -
          fderiv ℝ (fun w => g w * Complex.imCLM (w⁻¹)) z Complex.I := by
      filter_upwards [ae_mem_puncturedPlane] with z hz
      exact (fderiv_mul_re_inv_sub_fderiv_mul_im_inv g hz (differentiableAt_of_contDiffOn_puncturedPlane hsm hz)).symm
    rw [integral_congr_ae e, integral_sub (a1 1).1 (a2 Complex.I).1, (a1 1).2, (a2 Complex.I).2, sub_zero]
  · have e : (fun z => fderiv ℝ g z (Complex.I * z) / ‖z‖ ^ 2) =ᵐ[volume] fun z =>
        fderiv ℝ (fun w => g w * Complex.imCLM (w⁻¹)) z 1 +
          fderiv ℝ (fun w => g w * Complex.reCLM (w⁻¹)) z Complex.I := by
      filter_upwards [ae_mem_puncturedPlane] with z hz
      exact (fderiv_mul_im_inv_add_fderiv_mul_re_inv g hz (differentiableAt_of_contDiffOn_puncturedPlane hsm hz)).symm
    rw [integral_congr_ae e, integral_add (a2 1).1 (a1 Complex.I).1, (a2 1).2, (a1 Complex.I).2, add_zero]

instance instFactDivergenceVanishing
    [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] [Fact WeightClassProperties] [Fact ScaledDerivBoundedCalculus] [Fact CutoffProperties] : Fact IntegralDerivVanishes :=
  ⟨integralDerivVanishes⟩

end MonopoleEquations
