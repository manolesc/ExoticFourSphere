import MonopoleEquations.ThickenedFiniteIndexSystems.StabilizedFieldEquationSmoothness
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace StabilizedGaugeSystem
open ContinuousLinearMap ParametrizedGaugeSystem EquivariantKernelBundle

theorem prodRepresentation_apply {A B G : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
    [NormedSpace ℝ B] [Group G] (a : G →* (A ≃L[ℝ] A)) (b : G →* (B ≃L[ℝ] B)) (g : G) :
    prodRepresentation a b g = (a g).prodCongr (b g) := rfl

theorem surjective_fderiv_of_locally_equivariant {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : E → F) (z c : E) (L : E ≃L[ℝ] E) (A : F ≃L[ℝ] F)
    (hfc : DifferentiableAt ℝ f c) (hfz : DifferentiableAt ℝ f z)
    (heq : ∀ᶠ z' in 𝓝 z, f (c + L (z' - z)) = A (f z'))
    (hs : Function.Surjective (fderiv ℝ f z)) : Function.Surjective (fderiv ℝ f c) := by
  have h1 : HasFDerivAt (fun z' => c + L (z' - z)) (L : E →L[ℝ] E) z := by
    have h := (((L : E →L[ℝ] E).hasFDerivAt (x := z)).sub_const (L z)).const_add c
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z' => ?_)
    simp [map_sub]
  have hc' : HasFDerivAt f (fderiv ℝ f c) (c + L (z - z)) := by
    simpa using hfc.hasFDerivAt
  have h2 : HasFDerivAt (fun z' => f (c + L (z' - z))) (fderiv ℝ f c ∘L (L : E →L[ℝ] E)) z :=
    hc'.comp z h1
  have h3 : HasFDerivAt (fun z' => A (f z')) ((A : F →L[ℝ] F) ∘L fderiv ℝ f z) z :=
    (A : F →L[ℝ] F).hasFDerivAt.comp z hfz.hasFDerivAt
  have heq' : fderiv ℝ f c ∘L (L : E →L[ℝ] E) = (A : F →L[ℝ] F) ∘L fderiv ℝ f z :=
    h2.unique (h3.congr_of_eventuallyEq heq)
  intro y
  obtain ⟨u, hu⟩ := hs (A.symm y)
  refine ⟨L u, ?_⟩
  have := congrArg (fun M : E →L[ℝ] F => M u) heq'
  simp only [comp_apply, ContinuousLinearEquiv.coe_coe] at this
  rw [this, hu]; simp

variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]
  {𝒢 : ParametrizedGaugeSystem X Y L L' G} {Λ H : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] {Θ : EquivariantKernelBundle X Y G Λ H} {r : ℕ}

theorem fieldEquation_action_eq (hG : 𝒢.IsAdmissible) (hΘ : Θ.IsSmoothEquivariantSurjectiveFiniteKernel 𝒢 r) {t : ℝ} {z : X × Λ} (h : (t, z.1) ∈ Θ.domain) (g : G) :
    Θ.fieldEquation 𝒢 t ((Θ.toGaugeSystem 𝒢).action t g z) = (Θ.toGaugeSystem 𝒢).equationAction g (Θ.fieldEquation 𝒢 t z) := by
  obtain ⟨x, ξ⟩ := z
  simp only [EquivariantKernelBundle.toGaugeSystem, EquivariantKernelBundle.fieldEquation, prodRepresentation_apply, ContinuousLinearEquiv.prodCongr_apply, Prod.mk.injEq]
  refine ⟨?_, hΘ.kernelOperator_equivariant t x g ξ h⟩
  rw [hG.equation_act t x g (hΘ.domain_subset h), hΘ.perturbation_equivariant t x g ξ h, map_sub]

theorem action_mem_toGaugeSystem_domain (hG : 𝒢.IsAdmissible) (hΘ : Θ.IsSmoothEquivariantSurjectiveFiniteKernel 𝒢 r) (t : ℝ) (z : X × Λ) (g : G)
    (h : (t, z) ∈ (Θ.toGaugeSystem 𝒢).domain) : (t, (Θ.toGaugeSystem 𝒢).action t g z) ∈ (Θ.toGaugeSystem 𝒢).domain := by
  obtain ⟨hO, hip, hs⟩ := h
  have hO2 : (t, 𝒢.action t g z.1) ∈ Θ.domain := hΘ.action_mem_domain t z.1 g hO
  refine ⟨hO2, ?_, ?_⟩
  · show Θ.innerProduct t (Θ.extensionAction g z.2) (Θ.extensionAction g z.2) < Θ.radius ^ 2
    rw [hΘ.innerProduct_map_action]; exact hip
  · show Function.Surjective (fderiv ℝ (Θ.fieldEquation 𝒢 t) ((Θ.toGaugeSystem 𝒢).action t g z))
    have hsl : IsOpen {z' : X × Λ | (t, z'.1) ∈ Θ.domain} := hΘ.isOpen_domain.preimage (by fun_prop)
    refine surjective_fderiv_of_locally_equivariant (Θ.fieldEquation 𝒢 t) z ((Θ.toGaugeSystem 𝒢).action t g z) ((Θ.toGaugeSystem 𝒢).configurationAction g) ((Θ.toGaugeSystem 𝒢).equationAction g)
      (hasFDerivAt_fieldEquation hG hΘ hO2 _).differentiableAt (hasFDerivAt_fieldEquation hG hΘ hO _).differentiableAt ?_ hs
    filter_upwards [hsl.mem_nhds hO] with z' hz'
    rw [← fieldEquation_action_eq hG hΘ hz' g]
    congr 1
    obtain ⟨x, ξ⟩ := z
    obtain ⟨x', ξ'⟩ := z'
    simp only [EquivariantKernelBundle.toGaugeSystem, prodRepresentation_apply, ContinuousLinearEquiv.prodCongr_apply, Prod.mk_sub_mk,
      Prod.mk_add_mk, Prod.mk.injEq, map_sub]
    refine ⟨?_, by abel⟩
    rw [← map_sub, ← hG.act_sub_act t g x' x]; abel

end StabilizedGaugeSystem
end MonopoleEquations
