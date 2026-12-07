import MonopoleEquations.ControlledCharts.TubeAndCornerChartProperties
import FourManifoldQuotient.EtaleQuotientGluing.LocalDiffeomorphCriterion
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.ComplexPairDerivativeDeterminant
open MonopoleEquations.BubbleGluing

section
variable [Fact OrthogonalComplexStructureFacts]

def complexPairEquivRealFourSpace : (ℂ × ℂ) ≃L[ℝ] RealFourSpace := (Fact.out : OrthogonalComplexStructureFacts).exists_continuousLinearEquiv_complexPair.choose
theorem coe_complexPairEquivRealFourSpace : (complexPairEquivRealFourSpace : ℂ × ℂ → RealFourSpace) = complexPairToRealFourSpace := (Fact.out : OrthogonalComplexStructureFacts).exists_continuousLinearEquiv_complexPair.choose_spec.1
theorem coe_complexPairEquivRealFourSpace_symm : (complexPairEquivRealFourSpace.symm : RealFourSpace → ℂ × ℂ) = realFourSpaceToComplexPair := (Fact.out : OrthogonalComplexStructureFacts).exists_continuousLinearEquiv_complexPair.choose_spec.2
theorem complexPairEquivRealFourSpace_apply (z : ℂ × ℂ) : complexPairEquivRealFourSpace z = complexPairToRealFourSpace z := congrFun coe_complexPairEquivRealFourSpace z
theorem complexPairEquivRealFourSpace_symm_apply (v : RealFourSpace) : complexPairEquivRealFourSpace.symm v = realFourSpaceToComplexPair v := congrFun coe_complexPairEquivRealFourSpace_symm v
theorem realFourSpaceToComplexPair_complexPairToRealFourSpace (z : ℂ × ℂ) : realFourSpaceToComplexPair (complexPairToRealFourSpace z) = z := by
  rw [← complexPairEquivRealFourSpace_apply, ← complexPairEquivRealFourSpace_symm_apply, ContinuousLinearEquiv.symm_apply_apply]
theorem complexPairToRealFourSpace_realFourSpaceToComplexPair (v : RealFourSpace) : complexPairToRealFourSpace (realFourSpaceToComplexPair v) = v := by
  rw [← complexPairEquivRealFourSpace_apply, ← complexPairEquivRealFourSpace_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
theorem continuous_complexPairToRealFourSpace : Continuous complexPairToRealFourSpace := by rw [← coe_complexPairEquivRealFourSpace]; exact complexPairEquivRealFourSpace.continuous
theorem continuous_realFourSpaceToComplexPair : Continuous realFourSpaceToComplexPair := by rw [← coe_complexPairEquivRealFourSpace_symm]; exact complexPairEquivRealFourSpace.symm.continuous

theorem realMapOfComplexPairMap_eq (Φ : ComplexTwoSpace → ComplexTwoSpace) : realMapOfComplexPairMap Φ = complexPairEquivRealFourSpace ∘ Φ ∘ complexPairEquivRealFourSpace.symm := by
  rw [coe_complexPairEquivRealFourSpace, coe_complexPairEquivRealFourSpace_symm]; rfl

theorem fderiv_realMapOfComplexPairMap (Φ : ComplexTwoSpace → ComplexTwoSpace) (x : RealFourSpace) : fderiv ℝ (realMapOfComplexPairMap Φ) x =
    (complexPairEquivRealFourSpace : ComplexTwoSpace →L[ℝ] RealFourSpace) ∘L fderiv ℝ Φ (realFourSpaceToComplexPair x) ∘L (complexPairEquivRealFourSpace.symm : RealFourSpace →L[ℝ] ComplexTwoSpace) := by
  rw [realMapOfComplexPairMap_eq, complexPairEquivRealFourSpace.comp_fderiv, complexPairEquivRealFourSpace.symm.comp_right_fderiv, complexPairEquivRealFourSpace_symm_apply]

theorem det_fderiv_realMapOfComplexPairMap (Φ : ComplexTwoSpace → ComplexTwoSpace) (x : RealFourSpace) :
    (fderiv ℝ (realMapOfComplexPairMap Φ) x).det = (fderiv ℝ Φ (realFourSpaceToComplexPair x)).det := by
  rw [fderiv_realMapOfComplexPairMap]
  exact LinearMap.det_conj (fderiv ℝ Φ (realFourSpaceToComplexPair x) : ComplexTwoSpace →ₗ[ℝ] ComplexTwoSpace) complexPairEquivRealFourSpace.toLinearEquiv

theorem logAbsDetFDeriv_eq_log_abs_det_fderiv (Φ : ComplexTwoSpace → ComplexTwoSpace) (z : ComplexTwoSpace) : logAbsDetFDeriv Φ z = Real.log |(fderiv ℝ (realMapOfComplexPairMap Φ) (complexPairToRealFourSpace z)).det| := by
  rw [det_fderiv_realMapOfComplexPairMap, realFourSpaceToComplexPair_complexPairToRealFourSpace]; rfl

theorem eventually_comp_realFourSpaceToComplexPair {P : ComplexTwoSpace → Prop} {p : ComplexTwoSpace} (h : ∀ᶠ z in 𝓝 p, P z) : ∀ᶠ y in 𝓝 (complexPairToRealFourSpace p), P (realFourSpaceToComplexPair y) := by
  have := continuous_realFourSpaceToComplexPair.tendsto (complexPairToRealFourSpace p); rw [realFourSpaceToComplexPair_complexPairToRealFourSpace] at this; exact this.eventually h

theorem eventually_comp_complexPairToRealFourSpace {P : RealFourSpace → Prop} {y : RealFourSpace} (h : ∀ᶠ x in 𝓝 y, P x) : ∀ᶠ z in 𝓝 (realFourSpaceToComplexPair y), P (complexPairToRealFourSpace z) := by
  have := continuous_complexPairToRealFourSpace.tendsto (realFourSpaceToComplexPair y); rw [complexPairToRealFourSpace_realFourSpaceToComplexPair] at this; exact this.eventually h

theorem contDiffAt_comp_realFourSpaceToComplexPair {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : ComplexTwoSpace → F} {y : RealFourSpace}
    (h : ContDiffAt ℝ ∞ g (realFourSpaceToComplexPair y)) : ContDiffAt ℝ ∞ (g ∘ realFourSpaceToComplexPair) y := by
  rw [← coe_complexPairEquivRealFourSpace_symm]; rw [← complexPairEquivRealFourSpace_symm_apply] at h; exact h.comp y complexPairEquivRealFourSpace.symm.contDiff.contDiffAt

theorem contDiffAt_comp_complexPairToRealFourSpace {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : RealFourSpace → F} {z : ComplexTwoSpace}
    (h : ContDiffAt ℝ ∞ g (complexPairToRealFourSpace z)) : ContDiffAt ℝ ∞ (g ∘ complexPairToRealFourSpace) z := by
  rw [← coe_complexPairEquivRealFourSpace]; rw [← complexPairEquivRealFourSpace_apply] at h; exact h.comp z complexPairEquivRealFourSpace.contDiff.contDiffAt

theorem isSmoothNear_comp_realFourSpaceToComplexPair {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : ComplexTwoSpace → F} {y : RealFourSpace}
    (h : IsSmoothNear g (realFourSpaceToComplexPair y)) : IsSmoothNear (g ∘ realFourSpaceToComplexPair) y := by
  have h' := eventually_comp_realFourSpaceToComplexPair (P := fun w => ContDiffAt ℝ ∞ g w) h; rw [complexPairToRealFourSpace_realFourSpaceToComplexPair] at h'
  filter_upwards [h'] with x hx; exact contDiffAt_comp_realFourSpaceToComplexPair hx

theorem isSmoothNear_comp_complexPairToRealFourSpace {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : RealFourSpace → F} {z : ComplexTwoSpace}
    (h : IsSmoothNear g (complexPairToRealFourSpace z)) : IsSmoothNear (g ∘ complexPairToRealFourSpace) z := by
  have h' := eventually_comp_complexPairToRealFourSpace (P := fun w => ContDiffAt ℝ ∞ g w) h; rw [realFourSpaceToComplexPair_complexPairToRealFourSpace] at h'
  filter_upwards [h'] with x hx; exact contDiffAt_comp_complexPairToRealFourSpace hx

theorem contDiffAt_realMapOfComplexPairMap {Φ : ComplexTwoSpace → ComplexTwoSpace} {y : RealFourSpace} (h : ContDiffAt ℝ ∞ Φ (realFourSpaceToComplexPair y)) :
    ContDiffAt ℝ ∞ (realMapOfComplexPairMap Φ) y := by
  have h1 : ContDiffAt ℝ ∞ (Φ ∘ realFourSpaceToComplexPair) y := contDiffAt_comp_realFourSpaceToComplexPair h
  have h2 : ContDiffAt ℝ ∞ complexPairToRealFourSpace ((Φ ∘ realFourSpaceToComplexPair) y) := by rw [← coe_complexPairEquivRealFourSpace]; exact complexPairEquivRealFourSpace.contDiff.contDiffAt
  exact h2.comp y h1

end

theorem isSmoothNear_comp {A B D : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
    [NormedSpace ℝ B] [NormedAddCommGroup D] [NormedSpace ℝ D] {f : A → B} {g : B → D} {x : A}
    (hf : IsSmoothNear f x) (hg : IsSmoothNear g (f x)) : IsSmoothNear (g ∘ f) x := by
  have hc : ContinuousAt f x := hf.self_of_nhds.continuousAt
  have h2 := hf.eventually_nhds
  filter_upwards [h2, hc.tendsto.eventually hg] with y hy hgy
  exact hgy.comp y hy.self_of_nhds

theorem isSmoothNear_congr_of_eventuallyEq {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
    [NormedSpace ℝ B] {f g : A → B} {x : A} (h : f =ᶠ[𝓝 x] g) (hg : IsSmoothNear g x) : IsSmoothNear f x := by
  filter_upwards [h.eventually_nhds, hg] with y hy hgy
  exact hgy.congr_of_eventuallyEq hy

theorem det_ne_zero_of_isInvertible {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A : E →L[ℝ] E} (h : A.IsInvertible) : A.det ≠ 0 := by
  obtain ⟨M, rfl⟩ := h
  exact (LinearEquiv.isUnit_det' M.toLinearEquiv).ne_zero

theorem isInvertible_of_det_ne_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A : E →L[ℝ] E} (h : A.det ≠ 0) : A.IsInvertible :=
  ⟨A.toContinuousLinearEquivOfDetNeZero h, A.coe_toContinuousLinearEquivOfDetNeZero h⟩

theorem det_comp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (A B : E →L[ℝ] E) : (A ∘L B).det = A.det * B.det := by
  simp only [ContinuousLinearMap.det]; exact LinearMap.det_comp _ _

theorem contDiff_det : ContDiff ℝ ∞ (fun A : RealFourSpace →L[ℝ] RealFourSpace => A.det) := by
  have e : ∀ A : RealFourSpace →L[ℝ] RealFourSpace, A.det = ∑ σ : Equiv.Perm (Fin 4),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, A (EuclideanSpace.single i 1) (σ i) := by
    intro A
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis,
      Matrix.det_apply]
    simp [LinearMap.toMatrix_apply, Units.smul_def, zsmul_eq_mul]
  simp_rw [e]
  refine ContDiff.sum fun σ _ => contDiff_const.mul ?_
  refine contDiff_prod fun i _ => ?_
  have : ContDiff ℝ ∞ (fun A : RealFourSpace →L[ℝ] RealFourSpace => A (EuclideanSpace.single i 1)) :=
    contDiff_id.clm_apply contDiff_const
  exact (contDiff_piLp 2).1 this (σ i)

theorem eventually_isSmoothLocalDiffeomorphAt {f : ComplexTwoSpace → ComplexTwoSpace} {p : ComplexTwoSpace} (h : IsSmoothLocalDiffeomorphAt f p) : ∀ᶠ y in 𝓝 p, IsSmoothLocalDiffeomorphAt f y := by
  obtain ⟨Φ, hp, heq⟩ := h
  filter_upwards [Φ.open_source.mem_nhds hp] with y hy
  exact ⟨Φ, hy, heq⟩

theorem contDiffAt_of_isSmoothLocalDiffeomorphAt {f : ComplexTwoSpace → ComplexTwoSpace} {p : ComplexTwoSpace} (h : IsSmoothLocalDiffeomorphAt f p) : ContDiffAt ℝ ∞ f p :=
  contMDiffAt_iff_contDiffAt.mp h.contMDiffAt

theorem isInvertible_fderiv_of_isSmoothLocalDiffeomorphAt {f : ComplexTwoSpace → ComplexTwoSpace} {p : ComplexTwoSpace} (h : IsSmoothLocalDiffeomorphAt f p) : (fderiv ℝ f p).IsInvertible := by
  have hf : IsLocalDiffeomorphAt modelComplexTwoSpace modelComplexTwoSpace ∞ f p := h
  let M : ComplexTwoSpace ≃L[ℝ] ComplexTwoSpace := hf.mfderivToContinuousLinearEquiv (by simp)
  refine ⟨M, ?_⟩
  have : (M : ComplexTwoSpace →L[ℝ] ComplexTwoSpace) = mfderiv modelComplexTwoSpace modelComplexTwoSpace f p := rfl
  rw [this, mfderiv_eq_fderiv]

theorem isSmoothLocalDiffeomorphAt_of_det_ne_zero {f : ComplexTwoSpace → ComplexTwoSpace} {p : ComplexTwoSpace} (h : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ f y) (hd : (fderiv ℝ f p).det ≠ 0) :
    IsSmoothLocalDiffeomorphAt f p := by
  refine localDiffeomorphCriteria_holds.1 ComplexTwoSpace ComplexTwoSpace f p h ?_
  obtain ⟨M, hM⟩ := isInvertible_of_det_ne_zero hd
  rw [← hM]; exact M.bijective

end MonopoleEquations.ComplexPairDerivativeDeterminant

namespace MonopoleEquations.ComplexPairDerivativeDeterminant
open MonopoleEquations.BubbleGluing
section
variable [Fact OrthogonalComplexStructureFacts]

theorem isSmoothNear_and_isInvertible_of_isSmoothLocalDiffeomorphAt {Φ : ComplexTwoSpace → ComplexTwoSpace} {p : ComplexTwoSpace} (h : IsSmoothLocalDiffeomorphAt Φ p) : IsSmoothNear (logAbsDetFDeriv Φ) p ∧ IsSmoothNear (realMapOfComplexPairMap Φ) (complexPairToRealFourSpace p) ∧
    (fderiv ℝ (realMapOfComplexPairMap Φ) (complexPairToRealFourSpace p)).IsInvertible := by
  have hev := eventually_isSmoothLocalDiffeomorphAt h
  have hR : IsSmoothNear (realMapOfComplexPairMap Φ) (complexPairToRealFourSpace p) := by
    filter_upwards [eventually_comp_realFourSpaceToComplexPair hev] with y hy using contDiffAt_realMapOfComplexPairMap (contDiffAt_of_isSmoothLocalDiffeomorphAt hy)
  have hD : ∀ᶠ y in 𝓝 (complexPairToRealFourSpace p), (fderiv ℝ (realMapOfComplexPairMap Φ) y).det ≠ 0 := by
    filter_upwards [eventually_comp_realFourSpaceToComplexPair hev] with y hy
    rw [det_fderiv_realMapOfComplexPairMap]; exact det_ne_zero_of_isInvertible (isInvertible_fderiv_of_isSmoothLocalDiffeomorphAt hy)
  refine ⟨?_, hR, ?_⟩
  · have hg : IsSmoothNear (fun x => Real.log |(fderiv ℝ (realMapOfComplexPairMap Φ) x).det|) (complexPairToRealFourSpace p) := by
      filter_upwards [hR.eventually_nhds, hD] with y hy hdy
      simp_rw [Real.log_abs]
      have h1 : ContDiffAt ℝ ∞ (fderiv ℝ (realMapOfComplexPairMap Φ)) y :=
        hy.self_of_nhds.fderiv_right (m := ∞) (by simp)
      exact (Real.contDiffAt_log.2 hdy).comp y (contDiff_det.contDiffAt.comp y h1)
    have e : logAbsDetFDeriv Φ = (fun x => Real.log |(fderiv ℝ (realMapOfComplexPairMap Φ) x).det|) ∘ complexPairToRealFourSpace :=
      funext fun z => logAbsDetFDeriv_eq_log_abs_det_fderiv Φ z
    rw [e]; exact isSmoothNear_comp_complexPairToRealFourSpace hg
  · exact isInvertible_of_det_ne_zero (by rw [det_fderiv_realMapOfComplexPairMap, realFourSpaceToComplexPair_complexPairToRealFourSpace]; exact det_ne_zero_of_isInvertible (isInvertible_fderiv_of_isSmoothLocalDiffeomorphAt h))

end

theorem logAbsDetFDeriv_comp {Φ Ψ : ComplexTwoSpace → ComplexTwoSpace} {p : ComplexTwoSpace} (hΨ : IsSmoothLocalDiffeomorphAt Ψ p) (hΦ : IsSmoothLocalDiffeomorphAt Φ (Ψ p)) :
    logAbsDetFDeriv (Φ ∘ Ψ) p = logAbsDetFDeriv Φ (Ψ p) + logAbsDetFDeriv Ψ p := by
  have dΨ := (contDiffAt_of_isSmoothLocalDiffeomorphAt hΨ).differentiableAt (by simp)
  have dΦ := (contDiffAt_of_isSmoothLocalDiffeomorphAt hΦ).differentiableAt (by simp)
  unfold logAbsDetFDeriv
  rw [fderiv_comp p dΦ dΨ, det_comp, abs_mul,
    Real.log_mul (abs_ne_zero.2 (det_ne_zero_of_isInvertible (isInvertible_fderiv_of_isSmoothLocalDiffeomorphAt hΦ))) (abs_ne_zero.2 (det_ne_zero_of_isInvertible (isInvertible_fderiv_of_isSmoothLocalDiffeomorphAt hΨ)))]

theorem logAbsDetFDeriv_comp_and_pullbackPotential_comp {Φ Ψ : ComplexTwoSpace → ComplexTwoSpace} {p : ComplexTwoSpace} (hΨ : IsSmoothLocalDiffeomorphAt Ψ p) (hΦ : IsSmoothLocalDiffeomorphAt Φ (Ψ p)) :
    logAbsDetFDeriv (Φ ∘ Ψ) p = logAbsDetFDeriv Φ (Ψ p) + logAbsDetFDeriv Ψ p ∧ ∀ u, volumeFormPullback u (Φ ∘ Ψ) p = volumeFormPullback (volumeFormPullback u Φ) Ψ p := by
  refine ⟨logAbsDetFDeriv_comp hΨ hΦ, fun u => ?_⟩
  simp only [volumeFormPullback, Function.comp_apply, logAbsDetFDeriv_comp hΨ hΦ]; ring

end MonopoleEquations.ComplexPairDerivativeDeterminant
