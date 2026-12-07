import MonopoleEquations.NeckMetricEstimates.ComplexSecondDerivBasic
open scoped RealInnerProductSpace ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace SecondDerivComplexStructure
variable [Fact OrthogonalComplexStructureFacts]

theorem inner_complexSymmProduct_eq_div_four (α β : RealFourSpace →L[ℝ] ℝ) (v w : RealFourSpace) : ⟪complexSymmProduct α β v, w⟫ =
    (α v * β w + β v * α w + α (complexStructureCLM v) * β (complexStructureCLM w) + β (complexStructureCLM v) * α (complexStructureCLM w)) / 4 := by
  simp only [complexSymmProduct, ContinuousLinearMap.coe_smul', ContinuousLinearMap.coe_sub',
    ContinuousLinearMap.coe_add', Pi.smul_apply, Pi.sub_apply, Pi.add_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, real_inner_smul_left,
    inner_add_left, inner_sub_left, inner_complexStructureCLM_left, InnerProductSpace.toDual_symm_apply]
  ring

theorem abs_inner_complexSymmProduct_le (α β : RealFourSpace →L[ℝ] ℝ) (v w : RealFourSpace) :
    |⟪complexSymmProduct α β v, w⟫| ≤ ‖α‖ * ‖β‖ * ‖v‖ * ‖w‖ := by
  have t : ∀ (f g : RealFourSpace →L[ℝ] ℝ) (a b : RealFourSpace), ‖a‖ = ‖v‖ → ‖b‖ = ‖w‖ →
      |f a * g b| ≤ ‖f‖ * ‖v‖ * (‖g‖ * ‖w‖) := by
    intro f g a b ha hb
    rw [abs_mul, ← ha, ← hb]
    have h1 := f.le_opNorm a
    have h2 := g.le_opNorm b
    rw [Real.norm_eq_abs] at h1 h2
    exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
  rw [inner_complexSymmProduct_eq_div_four, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), div_le_iff₀ (by norm_num)]
  have h1 := t α β v w rfl rfl
  have h2 := t β α v w rfl rfl
  have h3 := t α β (complexStructureCLM v) (complexStructureCLM w) (norm_complexStructureCLM v) (norm_complexStructureCLM w)
  have h4 := t β α (complexStructureCLM v) (complexStructureCLM w) (norm_complexStructureCLM v) (norm_complexStructureCLM w)
  have e1 := abs_add_le (α v * β w + β v * α w + α (complexStructureCLM v) * β (complexStructureCLM w)) (β (complexStructureCLM v) * α (complexStructureCLM w))
  have e2 := abs_add_le (α v * β w + β v * α w) (α (complexStructureCLM v) * β (complexStructureCLM w))
  have e3 := abs_add_le (α v * β w) (β v * α w)
  nlinarith

theorem clm_ext_of_forall_inner_eq {T T' : RealFourSpace →L[ℝ] RealFourSpace} (h : ∀ v w, ⟪T v, w⟫ = ⟪T' v, w⟫) : T = T' :=
  ContinuousLinearMap.ext fun v => ext_inner_right ℝ fun w => h v w

theorem complexSymmProduct_add_left (α α' β : RealFourSpace →L[ℝ] ℝ) : complexSymmProduct (α + α') β = complexSymmProduct α β + complexSymmProduct α' β :=
  clm_ext_of_forall_inner_eq fun v w => by
    simp only [ContinuousLinearMap.add_apply, inner_add_left, inner_complexSymmProduct_eq_div_four]; ring
theorem complexSymmProduct_smul_left (c : ℝ) (α β : RealFourSpace →L[ℝ] ℝ) : complexSymmProduct (c • α) β = c • complexSymmProduct α β :=
  clm_ext_of_forall_inner_eq fun v w => by
    simp only [ContinuousLinearMap.smul_apply, real_inner_smul_left, inner_complexSymmProduct_eq_div_four, smul_eq_mul]; ring
theorem complexSymmProduct_add_right (α β β' : RealFourSpace →L[ℝ] ℝ) : complexSymmProduct α (β + β') = complexSymmProduct α β + complexSymmProduct α β' :=
  clm_ext_of_forall_inner_eq fun v w => by
    simp only [ContinuousLinearMap.add_apply, inner_add_left, inner_complexSymmProduct_eq_div_four]; ring
theorem complexSymmProduct_smul_right (c : ℝ) (α β : RealFourSpace →L[ℝ] ℝ) : complexSymmProduct α (c • β) = c • complexSymmProduct α β :=
  clm_ext_of_forall_inner_eq fun v w => by
    simp only [ContinuousLinearMap.smul_apply, real_inner_smul_left, inner_complexSymmProduct_eq_div_four, smul_eq_mul]; ring

section
variable {u u' : RealFourSpace → ℝ} {x : RealFourSpace}
omit [Fact OrthogonalComplexStructureFacts]
theorem isSmoothNear_add (hu : IsSmoothNear u x) (hu' : IsSmoothNear u' x) : IsSmoothNear (fun y => u y + u' y) x :=
  (hu.and hu').mono fun _ h => h.1.add h.2
theorem isSmoothNear_sub (hu : IsSmoothNear u x) (hu' : IsSmoothNear u' x) : IsSmoothNear (fun y => u y - u' y) x :=
  (hu.and hu').mono fun _ h => h.1.sub h.2
theorem isSmoothNear_mul (hu : IsSmoothNear u x) (hu' : IsSmoothNear u' x) : IsSmoothNear (fun y => u y * u' y) x :=
  (hu.and hu').mono fun _ h => h.1.mul h.2

theorem fderiv_fderiv_add (hu : IsSmoothNear u x) (hu' : IsSmoothNear u' x) : fderiv ℝ (fderiv ℝ fun y => u y + u' y) x =
    fderiv ℝ (fderiv ℝ u) x + fderiv ℝ (fderiv ℝ u') x := by
  have e : fderiv ℝ (fun y => u y + u' y) =ᶠ[𝓝 x] fun y => fderiv ℝ u y + fderiv ℝ u' y := by
    filter_upwards [hu, hu'] with y hy hy'
    exact fderiv_fun_add (differentiableAt hy) (differentiableAt hy')
  rw [e.fderiv_eq]
  exact fderiv_fun_add (differentiableAt_fderiv (contDiffAt_of_isSmoothNear hu)) (differentiableAt_fderiv (contDiffAt_of_isSmoothNear hu'))

theorem fderiv_fderiv_sub (hu : IsSmoothNear u x) (hu' : IsSmoothNear u' x) : fderiv ℝ (fderiv ℝ fun y => u y - u' y) x =
    fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u') x := by
  have e : fderiv ℝ (fun y => u y - u' y) =ᶠ[𝓝 x] fun y => fderiv ℝ u y - fderiv ℝ u' y := by
    filter_upwards [hu, hu'] with y hy hy'
    exact fderiv_fun_sub (differentiableAt hy) (differentiableAt hy')
  rw [e.fderiv_eq]
  exact fderiv_fun_sub (differentiableAt_fderiv (contDiffAt_of_isSmoothNear hu)) (differentiableAt_fderiv (contDiffAt_of_isSmoothNear hu'))

theorem fderiv_fderiv_const_mul (c : ℝ) (hu : IsSmoothNear u x) : fderiv ℝ (fderiv ℝ fun y => c * u y) x =
    c • fderiv ℝ (fderiv ℝ u) x := by
  have e : fderiv ℝ (fun y => c * u y) =ᶠ[𝓝 x] fun y => c • fderiv ℝ u y := by
    filter_upwards [hu] with y hy
    exact fderiv_const_mul (differentiableAt hy) c
  rw [e.fderiv_eq]
  exact fderiv_const_smul (differentiableAt_fderiv (contDiffAt_of_isSmoothNear hu)) c

theorem fderiv_fderiv_mul_apply (hu : IsSmoothNear u x) (hu' : IsSmoothNear u' x) (v w : RealFourSpace) :
    fderiv ℝ (fderiv ℝ fun y => u y * u' y) x v w = u x * fderiv ℝ (fderiv ℝ u') x v w +
      u' x * fderiv ℝ (fderiv ℝ u) x v w + fderiv ℝ u x v * fderiv ℝ u' x w +
      fderiv ℝ u' x v * fderiv ℝ u x w := by
  have e : fderiv ℝ (fun y => u y * u' y) =ᶠ[𝓝 x] fun y => u y • fderiv ℝ u' y + u' y • fderiv ℝ u y := by
    filter_upwards [hu, hu'] with y hy hy'
    exact fderiv_fun_mul (differentiableAt hy) (differentiableAt hy')
  have h : HasFDerivAt (fun y => u y • fderiv ℝ u' y + u' y • fderiv ℝ u y) _ x :=
    ((differentiableAt (contDiffAt_of_isSmoothNear hu)).hasFDerivAt.smul (hasFDerivAt_fderiv (contDiffAt_of_isSmoothNear hu'))).add
    ((differentiableAt (contDiffAt_of_isSmoothNear hu')).hasFDerivAt.smul (hasFDerivAt_fderiv (contDiffAt_of_isSmoothNear hu)))
  rw [e.fderiv_eq, h.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

theorem fderiv_fderiv_comp_apply {χ : ℝ → ℝ} (hu : IsSmoothNear u x) (hχ : IsSmoothNear χ (u x)) (v w : RealFourSpace) :
    fderiv ℝ (fderiv ℝ (χ ∘ u)) x v w = deriv χ (u x) * fderiv ℝ (fderiv ℝ u) x v w +
      deriv (deriv χ) (u x) * (fderiv ℝ u x v * fderiv ℝ u x w) := by
  have e : fderiv ℝ (χ ∘ u) =ᶠ[𝓝 x] fun y => deriv χ (u y) • fderiv ℝ u y := by
    filter_upwards [hu, (contDiffAt_of_isSmoothNear hu).continuousAt.eventually hχ] with y hy hχy
    exact ((differentiableAt hχy).hasDerivAt.comp_hasFDerivAt y (differentiableAt hy).hasFDerivAt).fderiv
  have hdd : DifferentiableAt ℝ (deriv χ) (u x) := by
    have : deriv χ = fun t => fderiv ℝ χ t 1 := rfl
    rw [this]
    exact (differentiableAt_fderiv (contDiffAt_of_isSmoothNear hχ)).clm_apply (differentiableAt_const 1)
  have h1 : HasFDerivAt (fun y => deriv χ (u y)) (deriv (deriv χ) (u x) • fderiv ℝ u x) x :=
    hdd.hasDerivAt.comp_hasFDerivAt x (differentiableAt (contDiffAt_of_isSmoothNear hu)).hasFDerivAt
  have h : HasFDerivAt (fun y => deriv χ (u y) • fderiv ℝ u y) _ x := h1.smul (hasFDerivAt_fderiv (contDiffAt_of_isSmoothNear hu))
  rw [e.fderiv_eq, h.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring
end
end SecondDerivComplexStructure

namespace ComplexSecondDeriv
open SecondDerivComplexStructure
variable [Fact OrthogonalComplexStructureFacts]

theorem inner_complexSymmProduct_apply (α β : RealFourSpace →L[ℝ] ℝ) (v w : RealFourSpace) : ⟪complexSymmProduct α β v, w⟫ =
    (α v * β w + β v * α w + α (complexStructure v) * β (complexStructure w) + β (complexStructure v) * α (complexStructure w)) / 4 := inner_complexSymmProduct_eq_div_four α β v w

theorem norm_complexSymmProduct_le (α β : RealFourSpace →L[ℝ] ℝ) : ‖complexSymmProduct α β‖ ≤ ‖α‖ * ‖β‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  exact norm_le_of_forall_abs_inner_le (by positivity) fun w => abs_inner_complexSymmProduct_le α β v w

theorem exists_continuousBilinear_eq_complexSymmProduct : ∃ L : (RealFourSpace →L[ℝ] ℝ) →L[ℝ] (RealFourSpace →L[ℝ] ℝ) →L[ℝ] (RealFourSpace →L[ℝ] RealFourSpace), ∀ α β, L α β = complexSymmProduct α β :=
  ⟨LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : ((RealFourSpace →L[ℝ] ℝ) →ₗ[ℝ] (RealFourSpace →L[ℝ] RealFourSpace)) ≃ₗ[ℝ] _).toLinearMap ∘ₗ
      LinearMap.mk₂ ℝ complexSymmProduct complexSymmProduct_add_left complexSymmProduct_smul_left complexSymmProduct_add_right complexSymmProduct_smul_right), fun _ _ => rfl⟩

omit [Fact OrthogonalComplexStructureFacts] in
theorem const_add_clm_eq_zero (c : ℝ) (L : RealFourSpace →L[ℝ] ℝ) (x : RealFourSpace) : complexSecondDeriv (fun y => c + L y) x = 0 := by
  have h1 : fderiv ℝ (fun y => c + L y) = fun _ => L := by
    funext y; rw [fderiv_const_add]; exact L.fderiv
  rw [complexSecondDeriv_eq]; simp [h1]

omit [Fact OrthogonalComplexStructureFacts] in
theorem add_and_sub {u u' : RealFourSpace → ℝ} {x : RealFourSpace} (hu : IsSmoothNear u x) (hu' : IsSmoothNear u' x) :
    complexSecondDeriv (fun y => u y + u' y) x = complexSecondDeriv u x + complexSecondDeriv u' x ∧ complexSecondDeriv (fun y => u y - u' y) x = complexSecondDeriv u x - complexSecondDeriv u' x := by
  simp only [complexSecondDeriv_eq]
  rw [fderiv_fderiv_add hu hu', fderiv_fderiv_sub hu hu', map_add, map_sub]
  exact ⟨rfl, rfl⟩

omit [Fact OrthogonalComplexStructureFacts] in
theorem const_mul {u : RealFourSpace → ℝ} {x : RealFourSpace} (c : ℝ) (hu : IsSmoothNear u x) : complexSecondDeriv (fun y => c * u y) x = c • complexSecondDeriv u x := by
  simp only [complexSecondDeriv_eq]
  rw [fderiv_fderiv_const_mul c hu, map_smul]

theorem mul {u u' : RealFourSpace → ℝ} {x : RealFourSpace} (hu : IsSmoothNear u x) (hu' : IsSmoothNear u' x) : complexSecondDeriv (fun y => u y * u' y) x =
    u x • complexSecondDeriv u' x + u' x • complexSecondDeriv u x + (2 : ℝ) • complexSymmProduct (fderiv ℝ u x) (fderiv ℝ u' x) :=
  clm_ext_of_forall_inner_eq fun v w => by
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, inner_add_left,
      real_inner_smul_left, inner_complexSecondDeriv, inner_complexSymmProduct_eq_div_four, fderiv_fderiv_mul_apply hu hu']
    ring

theorem comp {u : RealFourSpace → ℝ} {x : RealFourSpace} {χ : ℝ → ℝ} (hu : IsSmoothNear u x) (hχ : IsSmoothNear χ (u x)) : complexSecondDeriv (χ ∘ u) x =
    deriv χ (u x) • complexSecondDeriv u x + deriv (deriv χ) (u x) • complexSymmProduct (fderiv ℝ u x) (fderiv ℝ u x) :=
  clm_ext_of_forall_inner_eq fun v w => by
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, inner_add_left,
      real_inner_smul_left, inner_complexSecondDeriv, inner_complexSymmProduct_eq_div_four, fderiv_fderiv_comp_apply hu hχ]
    ring

end ComplexSecondDeriv
end MonopoleEquations
