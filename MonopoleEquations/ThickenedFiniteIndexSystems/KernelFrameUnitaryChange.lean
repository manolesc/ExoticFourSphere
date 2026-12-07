import MonopoleEquations.ThickenedFiniteIndexSystems.KernelFrameCoordinates
open scoped Topology ContDiff RealInnerProductSpace
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace OrthonormalKernelFrame
open ParametrizedGaugeSystem EquivariantKernelBundle

variable {X Y L L' G Λ H : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup L'] [NormedSpace ℝ L']
  [Group G] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup H]
  [NormedSpace ℝ H] (Θ : EquivariantKernelBundle X Y G Λ H)

theorem isOrthonormalKernelFrame_extensionAction_comp (𝒢 : ParametrizedGaugeSystem X Y L L' G) {r : ℕ} (hΘ : Θ.IsSmoothEquivariantSurjectiveFiniteKernel 𝒢 r) {t : ℝ} {x : X}
    {φ : RealCoordinateSpace r →L[ℝ] Λ} (hx : (t, x) ∈ Θ.domain) (h : Θ.IsOrthonormalKernelFrame t x φ) (g : G) :
    Θ.IsOrthonormalKernelFrame t (𝒢.action t g x) ((Θ.extensionAction g : Λ →L[ℝ] Λ) ∘L φ) ∧
      Θ.frameCoordinates t ((Θ.extensionAction g : Λ →L[ℝ] Λ) ∘L φ) ∘L (Θ.extensionAction g : Λ →L[ℝ] Λ) = Θ.frameCoordinates t φ := by
  refine ⟨⟨?_, fun a b => by simp [hΘ.innerProduct_map_action, h.2]⟩, ?_⟩
  · ext ξ
    simp only [LinearMap.mem_range, LinearMap.mem_ker, ContinuousLinearMap.coe_comp,
      Function.comp_apply]
    constructor
    · rintro ⟨v, rfl⟩
      erw [hΘ.kernelOperator_equivariant t x g _ hx, kernelOperator_apply_frame_eq_zero Θ h, map_zero]
    · intro hξ
      have h1 : Θ.kernelOperator t x ((Θ.extensionAction g).symm ξ) = 0 := by
        have := hΘ.kernelOperator_equivariant t x g ((Θ.extensionAction g).symm ξ) hx
        rw [ContinuousLinearEquiv.apply_symm_apply] at this
        erw [hξ] at this
        exact (Θ.targetAction g).injective (by rw [← this, map_zero])
      obtain ⟨v, hv⟩ := exists_frame_apply_eq_of_mem_kernel Θ h h1
      exact ⟨v, by simp [hv]⟩
  · ext1 ξ
    refine ext_inner_left ℝ fun w => ?_
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, inner_frameCoordinates]
    exact hΘ.innerProduct_map_action t g _ _

theorem isOrthonormalKernelFrame_comp_unitary {r : ℕ} {t : ℝ} {x : X} {φ : RealCoordinateSpace r →L[ℝ] Λ} (h : Θ.IsOrthonormalKernelFrame t x φ)
    (k : StandardInnerSpaceEnd r) (hk : k ∈ unitary (StandardInnerSpaceEnd r)) :
    Θ.IsOrthonormalKernelFrame t x (φ ∘L k) ∧ Θ.frameCoordinates t (φ ∘L k) = star k ∘L Θ.frameCoordinates t φ := by
  have hks : Function.Surjective k := fun v =>
    ⟨star k v, by simpa using congrArg (fun m : StandardInnerSpaceEnd r => m v) (Unitary.mul_star_self_of_mem hk)⟩
  refine ⟨⟨?_, fun a b => ?_⟩, ?_⟩
  · rw [← h.1]
    ext ξ
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_comp, Function.comp_apply]
    constructor
    · rintro ⟨v, rfl⟩; exact ⟨k v, rfl⟩
    · rintro ⟨v, rfl⟩; obtain ⟨w, rfl⟩ := hks v; exact ⟨w, rfl⟩
  · simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, h.2]
    exact ContinuousLinearMap.inner_map_map_of_mem_unitary hk a b
  · ext1 ξ
    refine ext_inner_left ℝ fun w => ?_
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, inner_frameCoordinates,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

theorem frameCoordinates_comp_mem_unitary {r : ℕ} {t : ℝ} {x : X} {φ φ' : RealCoordinateSpace r →L[ℝ] Λ} (h : Θ.IsOrthonormalKernelFrame t x φ)
    (h' : Θ.IsOrthonormalKernelFrame t x φ') :
    Θ.frameCoordinates t φ ∘L φ' ∈ unitary (StandardInnerSpaceEnd r) ∧ φ' = φ ∘L (Θ.frameCoordinates t φ ∘L φ') := by
  set U : StandardInnerSpaceEnd r := Θ.frameCoordinates t φ ∘L φ'
  have hU : ∀ a, φ (U a) = φ' a := fun a => (frame_frameCoordinates_and_norm_sq Θ h (kernelOperator_apply_frame_eq_zero Θ h' a)).1
  have hi : ∀ a b, ⟪U a, U b⟫ = ⟪a, b⟫ := fun a b => by rw [← h.2, hU, hU, h'.2]
  have h1 : star U * U = 1 := by
    ext1 a
    refine ext_inner_right ℝ fun b => ?_
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.adjoint_inner_left, hi]
    rfl
  have h2 : U * star U = 1 := by
    have hl : (star U : StandardInnerSpace r →ₗ[ℝ] StandardInnerSpace r) * (U : StandardInnerSpace r →ₗ[ℝ] StandardInnerSpace r) = 1 := by
      ext1 a; exact congrArg (fun m : StandardInnerSpaceEnd r => m a) h1
    have hr := mul_eq_one_comm.mp hl
    ext1 a; exact congrArg (fun m : StandardInnerSpace r →ₗ[ℝ] StandardInnerSpace r => m a) hr
  refine ⟨⟨h1, h2⟩, ?_⟩
  ext1 a; exact (hU a).symm

theorem contDiff_frameCoordinates {r : ℕ} (hip : ContDiff ℝ ∞ Θ.innerProduct) :
    ContDiff ℝ ∞ fun p : ℝ × (RealCoordinateSpace r →L[ℝ] Λ) => Θ.frameCoordinates p.1 p.2 := by
  unfold EquivariantKernelBundle.frameCoordinates
  refine ContDiff.sum fun a _ => ?_
  have h1 : ContDiff ℝ ∞ fun p : ℝ × (RealCoordinateSpace r →L[ℝ] Λ) =>
      Θ.innerProduct p.1 (p.2 (EuclideanSpace.single a (1 : ℝ))) :=
    (hip.comp contDiff_fst).clm_apply (contDiff_snd.clm_apply contDiff_const)
  exact ((ContinuousLinearMap.smulRightL ℝ Λ (RealCoordinateSpace r)).contDiff.comp h1).clm_apply contDiff_const

theorem isOrthonormalKernelFrame_of_orthonormal {r : ℕ} {t : ℝ} {x : X} {φ : RealCoordinateSpace r →L[ℝ] Λ}
    (hfin : FiniteDimensional ℝ (Θ.kernelOperator t x).ker) (hr : Module.finrank ℝ (Θ.kernelOperator t x).ker = r)
    (hmem : ∀ v, Θ.kernelOperator t x (φ v) = 0) (hon : ∀ a b, Θ.innerProduct t (φ a) (φ b) = ⟪a, b⟫) :
    Θ.IsOrthonormalKernelFrame t x φ := by
  refine ⟨?_, hon⟩
  have hinj : Function.Injective φ := by
    intro a b hab
    have := hon (a - b) (a - b)
    rw [map_sub, hab, sub_self, map_zero, real_inner_self_eq_norm_sq] at this
    have h2 : ‖a - b‖ = 0 := by nlinarith [norm_nonneg (a - b)]
    exact sub_eq_zero.mp (norm_eq_zero.mp h2)
  have hle : LinearMap.range (φ : RealCoordinateSpace r →ₗ[ℝ] Λ) ≤ LinearMap.ker (Θ.kernelOperator t x : Λ →ₗ[ℝ] H) := by
    rintro _ ⟨v, rfl⟩; exact hmem v
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  rw [LinearMap.finrank_range_of_inj hinj, hr]
  simp

end OrthonormalKernelFrame
end MonopoleEquations
