import MonopoleEquations.RadialAndCylinderGauges.WeightedDbarBumpCutoff
open scoped RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace WeightedDbarEstimate
open PlanarFieldEquations

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem norm_sq_sub_eq_norm_sq_add_sub_inner {J : E →L[ℝ] E} (hJ : IsOrthogonalComplexStructure J) (A B x : E) (p q k : ℝ) :
    ‖(A - J B) - k • (p • x - q • J x)‖ ^ 2 = ‖(A + J B) + k • (p • x + q • J x)‖ ^ 2 +
      (‖A - J B‖ ^ 2 - ‖A + J B‖ ^ 2) - 4 * k * (p * ⟪A, x⟫ + q * ⟪B, x⟫) := by
  have h1 : ‖k • (p • x - q • J x)‖ ^ 2 = ‖k • (p • x + q • J x)‖ ^ 2 := by
    rw [norm_smul, norm_smul, mul_pow, mul_pow, norm_sub_sq_real, norm_add_sq_real]
    simp [real_inner_smul_left, real_inner_smul_right, inner_self_apply_eq_zero_of_isOrthogonalComplexStructure hJ]
  have h2 : ⟪A - J B, k • (p • x - q • J x)⟫ + ⟪A + J B, k • (p • x + q • J x)⟫ =
      2 * k * (p * ⟪A, x⟫ + q * ⟪B, x⟫) := by
    simp only [inner_add_left, inner_sub_left, inner_add_right, inner_sub_right,
      real_inner_smul_right, inner_apply_apply_of_isOrthogonalComplexStructure hJ]
    ring
  rw [norm_sub_sq_real, norm_add_sq_real (A + J B)]
  linarith

theorem fderiv_mul_norm_sq_apply {v : ℂ → E} {F : ℂ → ℝ} {z : ℂ} (hF : DifferentiableAt ℝ F z)
    (hv : DifferentiableAt ℝ v z) (w : ℂ) :
    fderiv ℝ (fun y => F y * ‖v y‖ ^ 2) z w =
      fderiv ℝ F z w * ‖v z‖ ^ 2 + F z * (2 * ⟪v z, fderiv ℝ v z w⟫) := by
  have h : HasFDerivAt (fun y => F y * ‖v y‖ ^ 2) _ z := hF.hasFDerivAt.mul (hv.hasFDerivAt.norm_sq)
  rw [h.fderiv]
  simp; ring

theorem continuous_fderiv_apply_of_contDiff {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {F : ℂ → A}
    (hF : ContDiff ℝ ∞ F) (w : ℂ) : Continuous fun z => fderiv ℝ F z w :=
  (hF.continuous_fderiv (by simp)).clm_apply continuous_const

theorem contDiff_fderiv_apply_of_contDiff {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {F : ℂ → A}
    (hF : ContDiff ℝ ∞ F) (w : ℂ) : ContDiff ℝ ∞ fun z => fderiv ℝ F z w :=
  (hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
end

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem integral_sumSecondDerivs_mul_exp_sq_le_integral_dbar (hL2 : DbarIntegralIdentities) {J : E →L[ℝ] E} (hJ : IsOrthogonalComplexStructure J) (φ : ℂ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (k : ℝ) (u : ℂ → E) (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    ∫ z, 2 * k * ((derivAlongReal (derivAlongReal φ) z + derivAlongImag (derivAlongImag φ) z) * (Real.exp (k * φ z) ^ 2 * ‖u z‖ ^ 2)) ≤
      ∫ z, Real.exp (k * φ z) ^ 2 * ‖dbar J u z‖ ^ 2 := by
  obtain ⟨e, he_def⟩ : ∃ e : ℂ → ℝ, e = fun z => Real.exp (k * φ z) := ⟨_, rfl⟩
  have hez : ∀ z, Real.exp (k * φ z) = e z := fun z => by rw [he_def]
  simp only [hez]
  have he : ContDiff ℝ ∞ e := by rw [he_def]; exact Real.contDiff_exp.comp (contDiff_const.mul hφ)
  obtain ⟨v, hv_def⟩ : ∃ v : ℂ → E, v = fun z => e z • u z := ⟨_, rfl⟩
  have hvz : ∀ z, v z = e z • u z := fun z => by rw [hv_def]
  have hv : ContDiff ℝ ∞ v := by rw [hv_def]; exact he.smul hu
  have hvc : HasCompactSupport v := by rw [hv_def]; exact hc.smul_left
  have hd1 : ∀ z, DifferentiableAt ℝ φ z := fun z => (hφ.differentiable (by simp)) z
  have hde : ∀ z w, fderiv ℝ e z w = e z * (k * fderiv ℝ φ z w) := by
    intro z w
    have h := ((hd1 z).hasFDerivAt.const_mul k).exp
    rw [he_def, h.fderiv]; simp
  have hdu : ∀ z, DifferentiableAt ℝ u z := fun z => (hu.differentiable (by simp)) z
  have hdv : ∀ z w, fderiv ℝ v z w = e z • fderiv ℝ u z w + (e z * (k * fderiv ℝ φ z w)) • u z := by
    intro z w
    rw [hv_def, fderiv_smul_apply ((he.differentiable (by simp)) z) (hdu z), hde]
  have hrel : ∀ z, e z • dbar J u z = dbar J v z - k • (derivAlongReal φ z • v z - derivAlongImag φ z • J (v z)) := by
    intro z
    simp only [dbar, derivAlongReal, derivAlongImag]
    rw [hdv, hdv, hvz]
    simp only [map_add, map_smul, smul_sub, smul_smul]
    module
  have hv2 : ContDiff ℝ 2 v := hv.of_le (WithTop.coe_le_coe.2 le_top)
  have cdt : ContDiff ℝ ∞ (derivAlongReal φ) := contDiff_fderiv_apply_of_contDiff hφ 1
  have cdh : ContDiff ℝ ∞ (derivAlongImag φ) := contDiff_fderiv_apply_of_contDiff hφ Complex.I
  obtain ⟨X, hX_def⟩ : ∃ X : ℂ → ℝ, X = fun z => derivAlongReal φ z * ‖v z‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨Y, hY_def⟩ : ∃ Y : ℂ → ℝ, Y = fun z => derivAlongImag φ z * ‖v z‖ ^ 2 := ⟨_, rfl⟩
  have hXi : ContDiff ℝ ∞ X := by rw [hX_def]; exact cdt.mul (ContDiff.norm_sq ℝ hv)
  have hYi : ContDiff ℝ ∞ Y := by rw [hY_def]; exact cdh.mul (ContDiff.norm_sq ℝ hv)
  have hX : ContDiff ℝ 1 X := hXi.of_le (by simp)
  have hY : ContDiff ℝ 1 Y := hYi.of_le (by simp)
  have cX : HasCompactSupport X := HasCompactSupport.intro hvc.isCompact fun z hz => by
    simp [hX_def, eq_zero_of_not_mem_tsupport hz]
  have cY : HasCompactSupport Y := HasCompactSupport.intro hvc.isCompact fun z hz => by
    simp [hY_def, eq_zero_of_not_mem_tsupport hz]
  have hdvz : ∀ z, DifferentiableAt ℝ v z := fun z => (hv.differentiable (by simp)) z
  have dtX : ∀ z, derivAlongReal X z = derivAlongReal (derivAlongReal φ) z * ‖v z‖ ^ 2 + derivAlongReal φ z * (2 * ⟪v z, derivAlongReal v z⟫) := fun z => by
    rw [hX_def]; exact fderiv_mul_norm_sq_apply ((cdt.differentiable (by simp)) z) (hdvz z) 1
  have dhY : ∀ z, derivAlongImag Y z = derivAlongImag (derivAlongImag φ) z * ‖v z‖ ^ 2 + derivAlongImag φ z * (2 * ⟪v z, derivAlongImag v z⟫) := fun z => by
    rw [hY_def]; exact fderiv_mul_norm_sq_apply ((cdh.differentiable (by simp)) z) (hdvz z) Complex.I
  have hpt : ∀ z, e z ^ 2 * ‖dbar J u z‖ ^ 2 - 2 * k * ((derivAlongReal (derivAlongReal φ) z + derivAlongImag (derivAlongImag φ) z) * (e z ^ 2 * ‖u z‖ ^ 2)) =
      ‖dbar (-J) v z + k • (derivAlongReal φ z • v z + derivAlongImag φ z • J (v z))‖ ^ 2 +
        (‖dbar J v z‖ ^ 2 - ‖dbar (-J) v z‖ ^ 2) - 2 * k * (derivAlongReal X z + derivAlongImag Y z) := by
    intro z
    have h1 : e z ^ 2 * ‖dbar J u z‖ ^ 2 = ‖e z • dbar J u z‖ ^ 2 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have h2 : ‖v z‖ ^ 2 = e z ^ 2 * ‖u z‖ ^ 2 := by
      rw [hvz, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have h3 : dbar (-J) v z = derivAlongReal v z + J (derivAlongImag v z) := by simp [dbar]
    have h4 : dbar J v z = derivAlongReal v z - J (derivAlongImag v z) := rfl
    have hA := norm_sq_sub_eq_norm_sq_add_sub_inner hJ (derivAlongReal v z) (derivAlongImag v z) (v z) (derivAlongReal φ z) (derivAlongImag φ z) k
    rw [h1, hrel, h4, h3, hA, dtX z, dhY z, h2, real_inner_comm (derivAlongReal v z), real_inner_comm (derivAlongImag v z)]
    ring
  have ctu := continuous_fderiv_apply_of_contDiff hu 1
  have chu := continuous_fderiv_apply_of_contDiff hu Complex.I
  have ctv := continuous_fderiv_apply_of_contDiff hv 1
  have chv := continuous_fderiv_apply_of_contDiff hv Complex.I
  have cL : Continuous (fun z => ‖dbar J u z‖ ^ 2) := (ctu.sub (J.continuous.comp chu)).norm.pow 2
  have cDv : Continuous (fun z => ‖dbar J v z‖ ^ 2) := (ctv.sub (J.continuous.comp chv)).norm.pow 2
  have cD'v : Continuous (fun z => ‖dbar (-J) v z‖ ^ 2) := (ctv.sub ((-J).continuous.comp chv)).norm.pow 2
  have cLap : Continuous (fun z => derivAlongReal (derivAlongReal φ) z + derivAlongImag (derivAlongImag φ) z) :=
    (continuous_fderiv_apply_of_contDiff cdt 1).add (continuous_fderiv_apply_of_contDiff cdh Complex.I)
  have iL : Integrable (fun z => e z ^ 2 * ‖dbar J u z‖ ^ 2) :=
    integrable_of_eq_zero_of_not_mem_tsupport hc ((he.continuous.pow 2).mul cL) fun z hz => by simp [dbar, derivAlongReal, derivAlongImag, fderiv_eq_zero_of_not_mem_tsupport hz]
  have iR : Integrable (fun z => 2 * k * ((derivAlongReal (derivAlongReal φ) z + derivAlongImag (derivAlongImag φ) z) * (e z ^ 2 * ‖u z‖ ^ 2))) :=
    integrable_of_eq_zero_of_not_mem_tsupport hc (continuous_const.mul (cLap.mul ((he.continuous.pow 2).mul (hu.continuous.norm.pow 2))))
      fun z hz => by simp [eq_zero_of_not_mem_tsupport hz]
  have iT : Integrable (fun z => ‖dbar (-J) v z + k • (derivAlongReal φ z • v z + derivAlongImag φ z • J (v z))‖ ^ 2) :=
    integrable_of_eq_zero_of_not_mem_tsupport hvc (((ctv.sub ((-J).continuous.comp chv)).add (continuous_const.smul
      ((cdt.continuous.smul hv.continuous).add (cdh.continuous.smul (J.continuous.comp hv.continuous))))).norm.pow 2)
      fun z hz => by simp [dbar, derivAlongReal, derivAlongImag, fderiv_eq_zero_of_not_mem_tsupport hz, eq_zero_of_not_mem_tsupport hz]
  have iDv : Integrable (fun z => ‖dbar J v z‖ ^ 2) :=
    integrable_of_eq_zero_of_not_mem_tsupport hvc cDv fun z hz => by simp [dbar, derivAlongReal, derivAlongImag, fderiv_eq_zero_of_not_mem_tsupport hz]
  have iD'v : Integrable (fun z => ‖dbar (-J) v z‖ ^ 2) :=
    integrable_of_eq_zero_of_not_mem_tsupport hvc cD'v fun z hz => by simp [dbar, derivAlongReal, derivAlongImag, fderiv_eq_zero_of_not_mem_tsupport hz]
  have iXY : Integrable (fun z => derivAlongReal X z + derivAlongImag Y z) :=
    integrable_of_eq_zero_of_not_mem_tsupport hvc ((continuous_fderiv_apply_of_contDiff hXi 1).add (continuous_fderiv_apply_of_contDiff hYi Complex.I)) fun z hz => by
      rw [dtX, dhY]; simp [eq_zero_of_not_mem_tsupport hz]
  have hp2 : ∫ z, ‖dbar J v z‖ ^ 2 = ∫ z, ‖dbar (-J) v z‖ ^ 2 :=
    (hL2.2.1 E J hJ v hv2 hvc).symm.trans (hL2.2.1 E (-J) (isOrthogonalComplexStructure_neg hJ) v hv2 hvc)
  have hp1 : ∫ z, (derivAlongReal X z + derivAlongImag Y z) = 0 := hL2.1 X Y hX hY cX cY
  have hT : 0 ≤ ∫ z, ‖dbar (-J) v z + k • (derivAlongReal φ z • v z + derivAlongImag φ z • J (v z))‖ ^ 2 :=
    integral_nonneg fun z => by positivity
  have hsum : ∫ z, (e z ^ 2 * ‖dbar J u z‖ ^ 2 -
      2 * k * ((derivAlongReal (derivAlongReal φ) z + derivAlongImag (derivAlongImag φ) z) * (e z ^ 2 * ‖u z‖ ^ 2))) =
      (∫ z, ‖dbar (-J) v z + k • (derivAlongReal φ z • v z + derivAlongImag φ z • J (v z))‖ ^ 2) +
        ((∫ z, ‖dbar J v z‖ ^ 2) - (∫ z, ‖dbar (-J) v z‖ ^ 2)) - 2 * k * (∫ z, (derivAlongReal X z + derivAlongImag Y z)) := by
    simp only [hpt]
    rw [integral_sub ?_ ?_, integral_add ?_ ?_, integral_sub ?_ ?_, integral_const_mul]
    all_goals first | exact iT | exact iDv | exact iD'v | exact iDv.sub iD'v |
      exact iT.add (iDv.sub iD'v) | exact iXY.const_mul (2 * k)
  rw [integral_sub iL iR, hp2, hp1] at hsum
  linarith
end
end WeightedDbarEstimate
end MonopoleEquations
