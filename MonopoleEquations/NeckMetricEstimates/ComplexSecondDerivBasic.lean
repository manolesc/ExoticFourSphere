import MonopoleEquations.NeckMetricEstimates.ComplexSecondDerivative
open scoped RealInnerProductSpace ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace SecondDerivComplexStructure

theorem complexStructure_eq_complexStructureCLM (v : RealFourSpace) : complexStructure v = complexStructureCLM v := rfl

section
variable [Fact OrthogonalComplexStructureFacts]
theorem complexStructureCLM_complexStructureCLM_apply (v : RealFourSpace) : complexStructureCLM (complexStructureCLM v) = -v := (Fact.out : OrthogonalComplexStructureFacts).complexStructure_complexStructure v
theorem norm_complexStructureCLM (v : RealFourSpace) : ‖complexStructureCLM v‖ = ‖v‖ := (Fact.out : OrthogonalComplexStructureFacts).norm_complexStructure v
theorem inner_complexStructureCLM_complexStructureCLM (a b : RealFourSpace) : ⟪complexStructureCLM a, complexStructureCLM b⟫ = ⟪a, b⟫ := by
  have h := norm_add_sq_real (complexStructureCLM a) (complexStructureCLM b)
  rw [← map_add, norm_complexStructureCLM, norm_complexStructureCLM, norm_complexStructureCLM, norm_add_sq_real] at h
  linarith
theorem inner_complexStructureCLM_left (a b : RealFourSpace) : ⟪complexStructureCLM a, b⟫ = -⟪a, complexStructureCLM b⟫ := by
  have := inner_complexStructureCLM_complexStructureCLM (complexStructureCLM a) b
  rw [complexStructureCLM_complexStructureCLM_apply, inner_neg_left] at this
  linarith
end

theorem natCast_le_infty (n : ℕ) : (n : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top

theorem infty_add_one_le : (∞ : WithTop ℕ∞) + 1 ≤ ∞ := by exact le_of_eq (by rfl)

def dualEquiv : (RealFourSpace →L[ℝ] ℝ) ≃L[ℝ] RealFourSpace :=
  LinearEquiv.toContinuousLinearEquiv
  { toFun := fun f => (InnerProductSpace.toDual ℝ RealFourSpace).symm f
    invFun := fun v => InnerProductSpace.toDual ℝ RealFourSpace v
    map_add' := fun f g => by simp
    map_smul' := fun c f => by simp
    left_inv := fun f => by simp
    right_inv := fun v => by simp }

theorem inner_dualEquiv (f : RealFourSpace →L[ℝ] ℝ) (w : RealFourSpace) : ⟪dualEquiv f, w⟫ = f w :=
  InnerProductSpace.toDual_symm_apply

theorem gradient_eq_dualEquiv_comp (u : RealFourSpace → ℝ) : gradient u = dualEquiv ∘ fderiv ℝ u := rfl

theorem fderiv_gradient_eq_comp (u : RealFourSpace → ℝ) (x : RealFourSpace) :
    fderiv ℝ (gradient u) x = (dualEquiv : (RealFourSpace →L[ℝ] ℝ) →L[ℝ] RealFourSpace).comp (fderiv ℝ (fderiv ℝ u) x) := by
  rw [gradient_eq_dualEquiv_comp, ContinuousLinearEquiv.comp_fderiv]

def complexLinearPartLinearMap : (RealFourSpace →L[ℝ] RealFourSpace →L[ℝ] ℝ) →ₗ[ℝ] (RealFourSpace →L[ℝ] RealFourSpace) where
  toFun B := (1 / 2 : ℝ) • ((dualEquiv : (RealFourSpace →L[ℝ] ℝ) →L[ℝ] RealFourSpace).comp B -
    complexStructureCLM.comp (((dualEquiv : (RealFourSpace →L[ℝ] ℝ) →L[ℝ] RealFourSpace).comp B).comp complexStructureCLM))
  map_add' B B' := by
    simp only [ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp, ← smul_add]
    congr 1; abel
  map_smul' c B := by
    simp only [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, RingHom.id_apply,
      smul_comm c, ← smul_sub]

def complexLinearPartCLM : (RealFourSpace →L[ℝ] RealFourSpace →L[ℝ] ℝ) →L[ℝ] (RealFourSpace →L[ℝ] RealFourSpace) := LinearMap.toContinuousLinearMap complexLinearPartLinearMap

theorem complexLinearPartCLM_apply (B : RealFourSpace →L[ℝ] RealFourSpace →L[ℝ] ℝ) : complexLinearPartCLM B = (1 / 2 : ℝ) •
    ((dualEquiv : (RealFourSpace →L[ℝ] ℝ) →L[ℝ] RealFourSpace).comp B -
      complexStructureCLM.comp (((dualEquiv : (RealFourSpace →L[ℝ] ℝ) →L[ℝ] RealFourSpace).comp B).comp complexStructureCLM)) := rfl

theorem complexSecondDeriv_eq (u : RealFourSpace → ℝ) : complexSecondDeriv u = fun y => complexLinearPartCLM (fderiv ℝ (fderiv ℝ u) y) := by
  funext y; rw [complexLinearPartCLM_apply, complexSecondDeriv, fderiv_gradient_eq_comp]

theorem inner_complexLinearPartCLM [Fact OrthogonalComplexStructureFacts] (B : RealFourSpace →L[ℝ] RealFourSpace →L[ℝ] ℝ) (v w : RealFourSpace) :
    ⟪complexLinearPartCLM B v, w⟫ = (B v w + B (complexStructureCLM v) (complexStructureCLM w)) / 2 := by
  rw [complexLinearPartCLM_apply]
  simp only [ContinuousLinearMap.coe_smul', ContinuousLinearMap.coe_sub', Pi.smul_apply, Pi.sub_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, real_inner_smul_left,
    inner_sub_left, inner_dualEquiv, inner_complexStructureCLM_left]
  ring

theorem inner_complexSecondDeriv [Fact OrthogonalComplexStructureFacts] (u : RealFourSpace → ℝ) (x v w : RealFourSpace) : ⟪complexSecondDeriv u x v, w⟫ =
    (fderiv ℝ (fderiv ℝ u) x v w + fderiv ℝ (fderiv ℝ u) x (complexStructureCLM v) (complexStructureCLM w)) / 2 := by
  rw [complexSecondDeriv_eq]; exact inner_complexLinearPartCLM _ v w

end SecondDerivComplexStructure

namespace SecondDerivComplexStructure
section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem contDiffAt_of_isSmoothNear {f : E → F} {x : E} (h : IsSmoothNear f x) : ContDiffAt ℝ ∞ f x := h.self_of_nhds
theorem contDiffAt_fderiv {f : E → F} {x : E} (h : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (fderiv ℝ f) x :=
  h.fderiv_right infty_add_one_le
theorem differentiableAt {f : E → F} {x : E} (h : ContDiffAt ℝ ∞ f x) : DifferentiableAt ℝ f x :=
  h.differentiableAt (by simp)
theorem differentiableAt_fderiv {f : E → F} {x : E} (h : ContDiffAt ℝ ∞ f x) : DifferentiableAt ℝ (fderiv ℝ f) x :=
  differentiableAt (contDiffAt_fderiv h)
theorem hasFDerivAt_fderiv {f : E → F} {x : E} (h : ContDiffAt ℝ ∞ f x) :
    HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x := (differentiableAt_fderiv h).hasFDerivAt
theorem fderiv_fderiv_apply_comm {f : E → F} {x : E} (h : ContDiffAt ℝ ∞ f x) (v w : E) :
    fderiv ℝ (fderiv ℝ f) x v w = fderiv ℝ (fderiv ℝ f) x w v :=
  ContDiffAt.isSymmSndFDerivAt (n := ((2 : ℕ) : WithTop ℕ∞)) (h.of_le (natCast_le_infty 2)) (by simp) v w

theorem contDiffOn_fderiv_family {u : ℝ → RealFourSpace → F} {U : Set RealFourSpace} (hU : IsOpen U)
    (hu : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => u z.1 z.2) (univ ×ˢ U)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => fderiv ℝ (u z.1) z.2) (univ ×ˢ U) := by
  intro z hz
  have ho : IsOpen (univ ×ˢ U : Set (ℝ × RealFourSpace)) := isOpen_univ.prod hU
  apply ContDiffAt.contDiffWithinAt
  rcases z with ⟨s, y⟩
  have h1 : ContDiffAt ℝ ∞ (fun z : ℝ × RealFourSpace => u z.1 z.2) (s, y) := hu.contDiffAt (ho.mem_nhds hz)
  have h2 : ContDiffAt ℝ ∞ (Function.uncurry fun (z : ℝ × RealFourSpace) (y : RealFourSpace) => u z.1 y) ((s, y), y) := by
    have : (Function.uncurry fun (z : ℝ × RealFourSpace) (y : RealFourSpace) => u z.1 y) =
        (fun z : ℝ × RealFourSpace => u z.1 z.2) ∘ (fun p : (ℝ × RealFourSpace) × RealFourSpace => (p.1.1, p.2)) := rfl
    rw [this]
    exact ContDiffAt.comp ((s, y), y) h1 (by fun_prop)
  exact h2.fderiv (g := Prod.snd) contDiffAt_snd infty_add_one_le
end

section
variable [Fact OrthogonalComplexStructureFacts]

theorem complexLinearPartCLM_apply_complexStructureCLM (B : RealFourSpace →L[ℝ] RealFourSpace →L[ℝ] ℝ) (v : RealFourSpace) : complexLinearPartCLM B (complexStructureCLM v) = complexStructureCLM (complexLinearPartCLM B v) := by
  apply ext_inner_right ℝ; intro w
  rw [inner_complexLinearPartCLM, inner_complexStructureCLM_left, inner_complexLinearPartCLM, complexStructureCLM_complexStructureCLM_apply, complexStructureCLM_complexStructureCLM_apply]
  simp only [map_neg, ContinuousLinearMap.neg_apply]
  ring

theorem inner_complexLinearPartCLM_comm (B : RealFourSpace →L[ℝ] RealFourSpace →L[ℝ] ℝ) (hB : ∀ v w, B v w = B w v) (v w : RealFourSpace) :
    ⟪complexLinearPartCLM B v, w⟫ = ⟪v, complexLinearPartCLM B w⟫ := by
  rw [real_inner_comm (complexLinearPartCLM B w) v, inner_complexLinearPartCLM, inner_complexLinearPartCLM, hB v w, hB (complexStructureCLM v)]

theorem norm_le_of_forall_abs_inner_le {m : RealFourSpace} {c : ℝ} (hc : 0 ≤ c) (h : ∀ w, |⟪m, w⟫| ≤ c * ‖w‖) : ‖m‖ ≤ c := by
  have h1 := h m
  rw [real_inner_self_eq_norm_mul_norm, abs_of_nonneg (by positivity)] at h1
  rcases (norm_nonneg m).eq_or_lt with h0 | h0
  · rw [← h0]; exact hc
  · exact le_of_mul_le_mul_right h1 h0

theorem abs_inner_complexSecondDeriv_le (u : RealFourSpace → ℝ) (x v w : RealFourSpace) :
    |⟪complexSecondDeriv u x v, w⟫| ≤ ‖iteratedFDeriv ℝ 2 u x‖ * ‖v‖ * ‖w‖ := by
  have key : ∀ a b : RealFourSpace, |fderiv ℝ (fderiv ℝ u) x a b| ≤ ‖iteratedFDeriv ℝ 2 u x‖ * ‖a‖ * ‖b‖ := by
    intro a b
    have h := (iteratedFDeriv ℝ 2 u x).le_opNorm ![a, b]
    rw [iteratedFDeriv_two_apply, Fin.prod_univ_two] at h
    simpa [Real.norm_eq_abs, mul_assoc] using h
  rw [inner_complexSecondDeriv, abs_div, abs_two]
  have h1 := key v w
  have h2 := key (complexStructureCLM v) (complexStructureCLM w)
  rw [norm_complexStructureCLM, norm_complexStructureCLM] at h2
  have := abs_add_le (fderiv ℝ (fderiv ℝ u) x v w) (fderiv ℝ (fderiv ℝ u) x (complexStructureCLM v) (complexStructureCLM w))
  rw [div_le_iff₀ (by norm_num)]
  linarith
end
end SecondDerivComplexStructure

namespace ComplexSecondDeriv
open SecondDerivComplexStructure
variable [Fact OrthogonalComplexStructureFacts]

theorem inner_apply_eq_fderiv_fderiv {u : RealFourSpace → ℝ} {x : RealFourSpace} (_ : IsSmoothNear u x) (v w : RealFourSpace) : ⟪complexSecondDeriv u x v, w⟫ =
    (fderiv ℝ (fderiv ℝ u) x v w + fderiv ℝ (fderiv ℝ u) x (complexStructure v) (complexStructure w)) / 2 := inner_complexSecondDeriv u x v w

theorem inner_symm_and_map_complexStructure {u : RealFourSpace → ℝ} {x : RealFourSpace} (h : IsSmoothNear u x) :
    (∀ v w, ⟪complexSecondDeriv u x v, w⟫ = ⟪v, complexSecondDeriv u x w⟫) ∧ ∀ v, complexSecondDeriv u x (complexStructure v) = complexStructure (complexSecondDeriv u x v) := by
  rw [complexSecondDeriv_eq]
  exact ⟨inner_complexLinearPartCLM_comm _ (fderiv_fderiv_apply_comm (contDiffAt_of_isSmoothNear h)), fun v => complexLinearPartCLM_apply_complexStructureCLM _ v⟩

theorem isSmoothNear {u : RealFourSpace → ℝ} {x : RealFourSpace} (h : IsSmoothNear u x) : IsSmoothNear (complexSecondDeriv u) x := by
  rw [complexSecondDeriv_eq]
  exact h.mono fun y hy => complexLinearPartCLM.contDiff.contDiffAt.comp y (contDiffAt_fderiv (contDiffAt_fderiv hy))

theorem contDiffOn_family {u : ℝ → RealFourSpace → ℝ} {U : Set RealFourSpace} (hU : IsOpen U)
    (hu : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => u z.1 z.2) (univ ×ˢ U)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => complexSecondDeriv (u z.1) z.2) (univ ×ˢ U) := by
  simp only [complexSecondDeriv_eq]
  exact complexLinearPartCLM.contDiff.comp_contDiffOn (contDiffOn_fderiv_family (u := fun (s : ℝ) (y : RealFourSpace) => (fderiv ℝ (u s) y : RealFourSpace →L[ℝ] ℝ)) hU (contDiffOn_fderiv_family hU hu))

theorem eventuallyEq_of_eventuallyEq {u u' : RealFourSpace → ℝ} {x : RealFourSpace} (h : u =ᶠ[𝓝 x] u') : complexSecondDeriv u =ᶠ[𝓝 x] complexSecondDeriv u' := by
  rw [complexSecondDeriv_eq, complexSecondDeriv_eq]
  filter_upwards [(h.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ)] with y hy
  simp only [hy]

theorem norm_le_norm_iteratedFDeriv {u : RealFourSpace → ℝ} {x : RealFourSpace} (_ : IsSmoothNear u x) : ‖complexSecondDeriv u x‖ ≤ ‖iteratedFDeriv ℝ 2 u x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  exact norm_le_of_forall_abs_inner_le (by positivity) fun w => abs_inner_complexSecondDeriv_le u x v w

end ComplexSecondDeriv
end MonopoleEquations
