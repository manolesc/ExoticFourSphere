import MonopoleEquations.NeckMetricEstimates.CoframeComplexSecondDerivSymmetry
open scoped RealInnerProductSpace ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace CoframeComplexSecondDeriv
open ContinuousLinearMap

theorem complexSecondDeriv_comp_pair {f1 f2 : RealFourSpace → ℝ} {P : ℝ × ℝ → ℝ} {p : RealFourSpace} (h1 : IsSmoothNear f1 p) (h2 : IsSmoothNear f2 p)
    (hP : IsSmoothNear P (f1 p, f2 p)) :
    complexSecondDeriv (fun y => P (f1 y, f2 y)) p =
      fderiv ℝ P (f1 p, f2 p) (1, 0) • complexSecondDeriv f1 p + fderiv ℝ P (f1 p, f2 p) (0, 1) • complexSecondDeriv f2 p +
      fderiv ℝ (fderiv ℝ P) (f1 p, f2 p) (1, 0) (1, 0) • complexSymmProduct (fderiv ℝ f1 p) (fderiv ℝ f1 p) +
      (2 * fderiv ℝ (fderiv ℝ P) (f1 p, f2 p) (1, 0) (0, 1)) • complexSymmProduct (fderiv ℝ f1 p) (fderiv ℝ f2 p) +
      fderiv ℝ (fderiv ℝ P) (f1 p, f2 p) (0, 1) (0, 1) • complexSymmProduct (fderiv ℝ f2 p) (fderiv ℝ f2 p) := by
  apply SecondDerivComplexStructure.clm_ext_of_forall_inner_eq
  intro v w
  rw [complexSecondDerivCalculus_holds.inner_complexSecondDeriv_eq (isSmoothNear_comp_pair h1 h2 hP), fderiv_fderiv_comp_pair_apply h1 h2 hP, fderiv_fderiv_comp_pair_apply h1 h2 hP]
  simp only [add_apply, smul_apply, inner_add_left, real_inner_smul_left, complexSecondDerivCalculus_holds.inner_complexSecondDeriv_eq h1,
    complexSecondDerivCalculus_holds.inner_complexSecondDeriv_eq h2, complexSecondDerivCalculus_holds.inner_complexSymmProduct_apply]
  rw [apply_prod_eq_smul_add_smul (fderiv ℝ (fderiv ℝ P) (f1 p, f2 p)) (fderiv ℝ f1 p v),
    apply_prod_eq_smul_add_smul (fderiv ℝ (fderiv ℝ P) (f1 p, f2 p)) (fderiv ℝ f1 p (complexStructure v))]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [SecondDerivComplexStructure.fderiv_fderiv_apply_comm (SecondDerivComplexStructure.contDiffAt_of_isSmoothNear hP) (0, 1) (1, 0)]
  ring

theorem coframeComplexSecondDeriv_comp_pair {θ : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)} {Φ : RealFourSpace → RealFourSpace} {x : RealFourSpace} {a b : RealFourSpace → ℝ} {P : ℝ × ℝ → ℝ}
    (h : IsCoordinatePrimitive θ Φ x) (ha : IsSmoothNear a x) (hb : IsSmoothNear b x) (hP : IsSmoothNear P (a x, b x)) :
    coframeComplexSecondDeriv θ (fun y => P (a y, b y)) x =
      fderiv ℝ P (a x, b x) (1, 0) • coframeComplexSecondDeriv θ a x + fderiv ℝ P (a x, b x) (0, 1) • coframeComplexSecondDeriv θ b x +
      fderiv ℝ (fderiv ℝ P) (a x, b x) (1, 0) (1, 0) • complexSymmProduct (coframeDeriv θ a x) (coframeDeriv θ a x) +
      (2 * fderiv ℝ (fderiv ℝ P) (a x, b x) (1, 0) (0, 1)) • complexSymmProduct (coframeDeriv θ a x) (coframeDeriv θ b x) +
      fderiv ℝ (fderiv ℝ P) (a x, b x) (0, 1) (0, 1) • complexSymmProduct (coframeDeriv θ b x) (coframeDeriv θ b x) := by
  obtain ⟨ua, h1, h2, h3, h4⟩ := exists_coframeComplexSecondDeriv_eq_complexSecondDeriv h ha
  obtain ⟨ub, h1', h2', h3', h4'⟩ := exists_coframeComplexSecondDeriv_eq_complexSecondDeriv h hb
  have hax : a x = ua (Φ x) := h2.self_of_nhds
  have hbx : b x = ub (Φ x) := h2'.self_of_nhds
  rw [hax, hbx] at hP ⊢
  have hs : IsSmoothNear (fun z => P (ua z, ub z)) (Φ x) := isSmoothNear_comp_pair h1 h1' hP
  have he : (fun y => P (a y, b y)) =ᶠ[𝓝 x] (fun z => P (ua z, ub z)) ∘ Φ := by
    filter_upwards [h2, h2'] with y p q
    simp only [Function.comp_apply] at p q ⊢
    rw [p, q]
  rw [((eventually_coframeComplexSecondDeriv_eq_and_isCoordinatePrimitive h hs he).1.self_of_nhds).1, h3, h4, h3', h4', complexSecondDeriv_comp_pair h1 h1' hP]

theorem det_adjoint (A : RealFourSpace →L[ℝ] RealFourSpace) : (ContinuousLinearMap.adjoint A).det = A.det := by
  let v := EuclideanSpace.basisFun (Fin 4) ℝ
  show LinearMap.det (ContinuousLinearMap.adjoint A).toLinearMap = LinearMap.det A.toLinearMap
  rw [← ContinuousLinearMap.adjoint_toLinearMap, ← LinearMap.det_toMatrix v.toBasis,
    ← LinearMap.det_toMatrix v.toBasis, LinearMap.toMatrix_adjoint v v, Matrix.det_conjTranspose]
  simp

theorem det_comp (A B : RealFourSpace →L[ℝ] RealFourSpace) : (A ∘L B).det = A.det * B.det := by
  exact LinearMap.det_comp (A : RealFourSpace →ₗ[ℝ] RealFourSpace) (B : RealFourSpace →ₗ[ℝ] RealFourSpace)

theorem coframeComplexSecondDeriv_transform_of_normalizesComplexStructure {θ : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)} {Φ : RealFourSpace → RealFourSpace} {θ' : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)} {Φ' : RealFourSpace → RealFourSpace}
    {u u' r : RealFourSpace → ℝ} {φ T : RealFourSpace → RealFourSpace} {x : RealFourSpace} (h : IsCoordinatePrimitive θ Φ x) (h' : IsCoordinatePrimitive θ' Φ' (φ x)) (hφ : IsSmoothNear φ x)
    (hu' : IsSmoothNear u' (φ x)) (hT : IsSmoothNear T (Φ x)) (hN : ∀ᶠ y in 𝓝 (Φ x), NormalizesComplexStructure (fderiv ℝ T y))
    (hTi : (fderiv ℝ T (Φ x)).IsInvertible) (hcomm : ∀ᶠ y in 𝓝 x, Φ' (φ y) = T (Φ y))
    (hr : IsSmoothNear r (Φ x)) (hr0 : complexSecondDeriv r (Φ x) = 0) (hu : ∀ᶠ y in 𝓝 x, u y = u' (φ y) + r (Φ y)) :
    θ' (φ x) ∘L fderiv ℝ φ x = fderiv ℝ T (Φ x) ∘L θ x ∧ 0 < (fderiv ℝ T (Φ x)).det ∧
    (∀ v w, ⟪coframeComplexSecondDeriv θ' u' (φ x) (fderiv ℝ T (Φ x) v), fderiv ℝ T (Φ x) w⟫ = ⟪coframeComplexSecondDeriv θ u x v, w⟫) ∧
    (coframeComplexSecondDeriv θ u x).det = (coframeComplexSecondDeriv θ' u' (φ x)).det * (fderiv ℝ T (Φ x)).det ^ 2 := by
  obtain ⟨ut', h1, h2, h3, -⟩ := exists_coframeComplexSecondDeriv_eq_complexSecondDeriv h' hu'
  have hd1 : θ' (φ x) ∘L fderiv ℝ φ x = fderiv ℝ T (Φ x) ∘L θ x := by
    have e1 : θ' (φ x) = fderiv ℝ Φ' (φ x) := h'.2.1.self_of_nhds
    have e2 : θ x = fderiv ℝ Φ x := h.2.1.self_of_nhds
    have hc : (Φ' ∘ φ) =ᶠ[𝓝 x] (T ∘ Φ) := hcomm
    have := hc.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp x (SecondDerivComplexStructure.differentiableAt (SecondDerivComplexStructure.contDiffAt_of_isSmoothNear h'.1)) (SecondDerivComplexStructure.differentiableAt (SecondDerivComplexStructure.contDiffAt_of_isSmoothNear hφ)),
      fderiv_comp x (SecondDerivComplexStructure.differentiableAt (SecondDerivComplexStructure.contDiffAt_of_isSmoothNear hT)) (SecondDerivComplexStructure.differentiableAt (SecondDerivComplexStructure.contDiffAt_of_isSmoothNear h.1))] at this
    rw [e1, e2]; exact this
  have hdet : 0 < (fderiv ℝ T (Φ x)).det := orthogonalComplexStructureFacts_holds.det_pos_of_normalizesComplexStructure hTi hN.self_of_nhds
  have hTx : T (Φ x) = Φ' (φ x) := (hcomm.self_of_nhds).symm
  have hsT : IsSmoothNear ut' (T (Φ x)) := hTx ▸ h1
  have hcomp : IsSmoothNear (ut' ∘ T) (Φ x) := isSmoothNear_comp hsT hT
  have hs : IsSmoothNear (fun z => (ut' ∘ T) z + r z) (Φ x) := SecondDerivComplexStructure.isSmoothNear_add hcomp hr
  have he : u =ᶠ[𝓝 x] (fun z => (ut' ∘ T) z + r z) ∘ Φ := by
    have hφc : ContinuousAt φ x := (SecondDerivComplexStructure.contDiffAt_of_isSmoothNear hφ).continuousAt
    filter_upwards [hu, hcomm, hφc.tendsto.eventually h2] with y a b c
    simp only [Function.comp_apply] at c ⊢
    rw [a, c, b]
  have hL : coframeComplexSecondDeriv θ u x = complexSecondDeriv (ut' ∘ T) (Φ x) := by
    rw [((eventually_coframeComplexSecondDeriv_eq_and_isCoordinatePrimitive h hs he).1.self_of_nhds).1, (complexSecondDerivCalculus_holds.complexSecondDeriv_add_sub hcomp hr).1, hr0, add_zero]
  have hinner : ∀ v w, ⟪coframeComplexSecondDeriv θ' u' (φ x) (fderiv ℝ T (Φ x) v), fderiv ℝ T (Φ x) w⟫ =
      ⟪coframeComplexSecondDeriv θ u x v, w⟫ := by
    intro v w; rw [hL, complexSecondDerivCalculus_holds.inner_complexSecondDeriv_comp_of_normalizes hT hsT hN v w, h3, hTx]
  refine ⟨hd1, hdet, hinner, ?_⟩
  have e : coframeComplexSecondDeriv θ u x = ContinuousLinearMap.adjoint (fderiv ℝ T (Φ x)) ∘L
      (coframeComplexSecondDeriv θ' u' (φ x) ∘L fderiv ℝ T (Φ x)) := by
    apply SecondDerivComplexStructure.clm_ext_of_forall_inner_eq; intro v w
    rw [← hinner, comp_apply, ContinuousLinearMap.adjoint_inner_left, comp_apply]
  rw [e, det_comp, det_comp, det_adjoint]; ring

end CoframeComplexSecondDeriv
end MonopoleEquations
