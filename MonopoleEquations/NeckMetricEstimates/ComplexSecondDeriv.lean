import MonopoleEquations.NeckMetricEstimates.RealFormSmoothnessAndDerivative
open scoped RealInnerProductSpace ContDiff Topology ComplexConjugate
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace HolomorphicMapRealForm
open ComplexStructureNormalizer

theorem complexSecondDeriv_eq_zero_of_inner {u : RealFourSpace → ℝ} {x : RealFourSpace} (h : ∀ v w, ⟪complexSecondDeriv u x v, w⟫ = 0) : complexSecondDeriv u x = 0 := by
  ext1 v
  have := h v (complexSecondDeriv u x v)
  rw [real_inner_self_eq_norm_sq] at this
  simpa using this

variable [Fact ComplexSecondDerivCalculus]

theorem complexSecondDeriv_const (c : ℝ) (x : RealFourSpace) : complexSecondDeriv (fun _ => c) x = 0 := by
  have := (Fact.out : ComplexSecondDerivCalculus).complexSecondDeriv_const_add_linear c 0 x; simpa using this

theorem complexSecondDeriv_clm (L : RealFourSpace →L[ℝ] ℝ) (x : RealFourSpace) : complexSecondDeriv (fun y => L y) x = 0 := by
  have := (Fact.out : ComplexSecondDerivCalculus).complexSecondDeriv_const_add_linear 0 L x; simpa using this

theorem complexSecondDeriv_clm_comp_realMap {Φ : ℂ × ℂ → ℂ × ℂ} {x : RealFourSpace} (hΦ : AnalyticAt ℂ Φ (realFourSpaceToComplexPair x)) (L : RealFourSpace →L[ℝ] ℝ) :
    complexSecondDeriv (fun y => L (realMapOfComplexPairMap Φ y)) x = 0 := by
  have hm := realMapOfComplexPairMap_spec_of_analyticAt hΦ
  apply complexSecondDeriv_eq_zero_of_inner; intro v w
  have := (Fact.out : ComplexSecondDerivCalculus).inner_complexSecondDeriv_comp_of_normalizes (u := fun y => L y) (φ := realMapOfComplexPairMap Φ) hm.1
    (Filter.Eventually.of_forall fun y => L.contDiff.contDiffAt) (hm.2.1.mono fun y hy => Or.inl hy) v w
  rw [show (fun y => L (realMapOfComplexPairMap Φ y)) = (fun y => L y) ∘ realMapOfComplexPairMap Φ from rfl, this, complexSecondDeriv_clm]
  simp

theorem complexSecondDeriv_re_of_analyticAt {h : ℂ × ℂ → ℂ} {x : RealFourSpace} (hh : AnalyticAt ℂ h (realFourSpaceToComplexPair x)) :
    complexSecondDeriv (fun y => (h (realFourSpaceToComplexPair y)).re) x = 0 := by
  have := complexSecondDeriv_clm_comp_realMap (Φ := fun z => (h z, 0)) (hh.prod analyticAt_const) (EuclideanSpace.proj 0)
  convert this using 2
  funext y; simp [realMapOfComplexPairMap, complexPairToRealFourSpace]

theorem complexSecondDeriv_im_of_analyticAt {h : ℂ × ℂ → ℂ} {x : RealFourSpace} (hh : AnalyticAt ℂ h (realFourSpaceToComplexPair x)) :
    complexSecondDeriv (fun y => (h (realFourSpaceToComplexPair y)).im) x = 0 := by
  have := complexSecondDeriv_clm_comp_realMap (Φ := fun z => (h z, 0)) (hh.prod analyticAt_const) (EuclideanSpace.proj 1)
  convert this using 2
  funext y; simp [realMapOfComplexPairMap, complexPairToRealFourSpace]

theorem isSmoothNear_scalarAnalytic_comp_toComplexPair {h : ℂ × ℂ → ℂ} {x : RealFourSpace} (hh : AnalyticAt ℂ h (realFourSpaceToComplexPair x)) :
    IsSmoothNear (fun y => h (realFourSpaceToComplexPair y)) x := isSmoothNear_analytic_comp_toComplexPair hh

theorem isSmoothNear_re_comp {h : ℂ × ℂ → ℂ} {x : RealFourSpace} (hh : AnalyticAt ℂ h (realFourSpaceToComplexPair x)) :
    IsSmoothNear (fun y => (h (realFourSpaceToComplexPair y)).re) x := isSmoothNear_clm_comp Complex.reCLM (isSmoothNear_scalarAnalytic_comp_toComplexPair hh)

theorem isSmoothNear_im_comp {h : ℂ × ℂ → ℂ} {x : RealFourSpace} (hh : AnalyticAt ℂ h (realFourSpaceToComplexPair x)) :
    IsSmoothNear (fun y => (h (realFourSpaceToComplexPair y)).im) x := isSmoothNear_clm_comp Complex.imCLM (isSmoothNear_scalarAnalytic_comp_toComplexPair hh)

theorem hasFDerivAt_comp_realFourSpaceToComplexPair {h : ℂ × ℂ → ℂ} {y : RealFourSpace} (hd : DifferentiableAt ℂ h (realFourSpaceToComplexPair y)) :
    HasFDerivAt (fun y => h (realFourSpaceToComplexPair y))
      (((fderiv ℂ h (realFourSpaceToComplexPair y)).restrictScalars ℝ).comp (complexPairCLE.symm : RealFourSpace →L[ℝ] (ℂ × ℂ))) y :=
  (hd.hasFDerivAt.restrictScalars ℝ).comp y (complexPairCLE.symm : RealFourSpace →L[ℝ] (ℂ × ℂ)).hasFDerivAt

theorem fderiv_re_comp {h : ℂ × ℂ → ℂ} {x : RealFourSpace} (hh : AnalyticAt ℂ h (realFourSpaceToComplexPair x)) (w : RealFourSpace) :
    fderiv ℝ (fun y => (h (realFourSpaceToComplexPair y)).re) x w = (fderiv ℂ h (realFourSpaceToComplexPair x) (realFourSpaceToComplexPair w)).re := by
  have H : HasFDerivAt (fun y => (h (realFourSpaceToComplexPair y)).re) (Complex.reCLM.comp
      (((fderiv ℂ h (realFourSpaceToComplexPair x)).restrictScalars ℝ).comp (complexPairCLE.symm : RealFourSpace →L[ℝ] (ℂ × ℂ)))) x :=
    Complex.reCLM.hasFDerivAt.comp x (hasFDerivAt_comp_realFourSpaceToComplexPair hh.differentiableAt)
  rw [H.fderiv]; rfl

theorem fderiv_im_comp {h : ℂ × ℂ → ℂ} {x : RealFourSpace} (hh : AnalyticAt ℂ h (realFourSpaceToComplexPair x)) (w : RealFourSpace) :
    fderiv ℝ (fun y => (h (realFourSpaceToComplexPair y)).im) x w = (fderiv ℂ h (realFourSpaceToComplexPair x) (realFourSpaceToComplexPair w)).im := by
  have H : HasFDerivAt (fun y => (h (realFourSpaceToComplexPair y)).im) (Complex.imCLM.comp
      (((fderiv ℂ h (realFourSpaceToComplexPair x)).restrictScalars ℝ).comp (complexPairCLE.symm : RealFourSpace →L[ℝ] (ℂ × ℂ)))) x :=
    Complex.imCLM.hasFDerivAt.comp x (hasFDerivAt_comp_realFourSpaceToComplexPair hh.differentiableAt)
  rw [H.fderiv]; rfl

theorem inner_complexSecondDeriv_norm_sq {h : ℂ × ℂ → ℂ} {x : RealFourSpace} (hh : AnalyticAt ℂ h (realFourSpaceToComplexPair x)) (v : RealFourSpace) :
    ⟪complexSecondDeriv (fun y => ‖h (realFourSpaceToComplexPair y)‖ ^ 2) x v, v⟫ = 2 * ‖fderiv ℂ h (realFourSpaceToComplexPair x) (realFourSpaceToComplexPair v)‖ ^ 2 := by
  have LA : ComplexSecondDerivCalculus := Fact.out
  have hR := isSmoothNear_re_comp hh
  have hI := isSmoothNear_im_comp hh
  have e : (fun y => ‖h (realFourSpaceToComplexPair y)‖ ^ 2) = fun y => (fun y => (h (realFourSpaceToComplexPair y)).re * (h (realFourSpaceToComplexPair y)).re) y +
      (fun y => (h (realFourSpaceToComplexPair y)).im * (h (realFourSpaceToComplexPair y)).im) y := by
    funext y; rw [Complex.sq_norm, Complex.normSq_apply]
  rw [e, (LA.complexSecondDeriv_add_sub (isSmoothNear_mul hR hR) (isSmoothNear_mul hI hI)).1, LA.complexSecondDeriv_mul hR hR, LA.complexSecondDeriv_mul hI hI, complexSecondDeriv_re_of_analyticAt hh, complexSecondDeriv_im_of_analyticAt hh]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_zero, zero_add, inner_add_left, real_inner_smul_left, LA.inner_complexSymmProduct_apply,
    fderiv_re_comp hh, fderiv_im_comp hh, realFourSpaceToComplexPair_complexStructure, map_smul, smul_eq_mul, Complex.I_mul_re, Complex.I_mul_im]
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

theorem isSmoothNear_and_complexSecondDeriv_log_norm {h : ℂ × ℂ → ℂ} {x : RealFourSpace} (hh : AnalyticAt ℂ h (realFourSpaceToComplexPair x)) (h0 : h (realFourSpaceToComplexPair x) ≠ 0) :
    IsSmoothNear (fun y => Real.log ‖h (realFourSpaceToComplexPair y)‖) x ∧ complexSecondDeriv (fun y => Real.log ‖h (realFourSpaceToComplexPair y)‖) x = 0 := by
  have LA : ComplexSecondDerivCalculus := Fact.out
  set c := h (realFourSpaceToComplexPair x)
  have hg : AnalyticAt ℂ (fun z => Complex.log (h z / c)) (realFourSpaceToComplexPair x) :=
    (hh.div analyticAt_const h0).clog (by simp [c, h0])
  have hne : ∀ᶠ y in 𝓝 x, h (realFourSpaceToComplexPair y) ≠ 0 :=
    (ContinuousAt.comp (x := x) hh.continuousAt complexPairCLE.symm.continuous.continuousAt).eventually_ne h0
  have heq : (fun y => Real.log ‖h (realFourSpaceToComplexPair y)‖) =ᶠ[𝓝 x]
      fun y => (fun y => (Complex.log (h (realFourSpaceToComplexPair y) / c)).re) y + (fun _ => Real.log ‖c‖) y := by
    filter_upwards [hne] with y hy
    simp only [Complex.log_re, norm_div]
    rw [Real.log_div (norm_ne_zero_iff.2 hy) (norm_ne_zero_iff.2 h0)]; ring
  have hRe : IsSmoothNear (fun y => (Complex.log (h (realFourSpaceToComplexPair y) / c)).re) x := isSmoothNear_re_comp hg
  refine ⟨isSmoothNear_of_eventuallyEq heq (isSmoothNear_add hRe (isSmoothNear_const _ x)), ?_⟩
  rw [(LA.complexSecondDeriv_congr_eventuallyEq heq).eq_of_nhds, (LA.complexSecondDeriv_add_sub hRe (isSmoothNear_const _ x)).1, complexSecondDeriv_re_of_analyticAt hg, complexSecondDeriv_const]; simp

theorem complexSecondDeriv_spec_of_analyticAt {h : ℂ × ℂ → ℂ} {x : RealFourSpace} (hh : AnalyticAt ℂ h (realFourSpaceToComplexPair x)) :
    IsSmoothNear (h ∘ realFourSpaceToComplexPair) x ∧ complexSecondDeriv (fun y => (h (realFourSpaceToComplexPair y)).re) x = 0 ∧ complexSecondDeriv (fun y => (h (realFourSpaceToComplexPair y)).im) x = 0 ∧
    (h (realFourSpaceToComplexPair x) ≠ 0 → IsSmoothNear (fun y => Real.log ‖h (realFourSpaceToComplexPair y)‖) x ∧ complexSecondDeriv (fun y => Real.log ‖h (realFourSpaceToComplexPair y)‖) x = 0) ∧
    ∀ v, ⟪complexSecondDeriv (fun y => ‖h (realFourSpaceToComplexPair y)‖ ^ 2) x v, v⟫ = 2 * ‖fderiv ℂ h (realFourSpaceToComplexPair x) (realFourSpaceToComplexPair v)‖ ^ 2 :=
  ⟨isSmoothNear_scalarAnalytic_comp_toComplexPair hh, complexSecondDeriv_re_of_analyticAt hh, complexSecondDeriv_im_of_analyticAt hh, isSmoothNear_and_complexSecondDeriv_log_norm hh, inner_complexSecondDeriv_norm_sq hh⟩

end HolomorphicMapRealForm
end MonopoleEquations
