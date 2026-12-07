import MonopoleEquations.NeckSplicingLimits.StabilizedOperator
open scoped RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace StabilizedOperatorSplitting
open InnerProductScale

variable {Sp Sneg : Type} [AddCommGroup Sp] [Module ℝ Sp] [AddCommGroup Sneg] [Module ℝ Sneg]

theorem exists_finiteDimensional_ker_and_eq_add_range (σ : InnerProductScale Sp) (σ' : InnerProductScale Sneg) (Dp : Sp →ₗ[ℝ] Sneg) (Dm : Sneg →ₗ[ℝ] Sp)
    (adj : ∀ u v, σ'.innerForm 0 (Dp u) v = σ.innerForm 0 u (Dm v))
    (cp : IsCompl (LinearMap.range Dp) (LinearMap.ker Dm))
    (cm : IsCompl (LinearMap.range Dm) (LinearMap.ker Dp))
    [FiniteDimensional ℝ (LinearMap.ker Dm)] {N : ℕ} (w₁ w₂ : Fin N → Sp) :
    (∃ F : Submodule ℝ (Sneg × StandardInnerSpace N × StandardInnerSpace N), FiniteDimensional ℝ F ∧ ∀ y, stabilizedAdjointOperator Dm w₁ w₂ y = 0 → y ∈ F) ∧
    ∀ x, ∃ u y, stabilizedAdjointOperator Dm w₁ w₂ y = 0 ∧ x = stabilizedOperator σ Dp w₁ w₂ u + y := by
  let e := productLevelEquiv σ' N
  let R : Submodule ℝ ((productScale σ' N).Level 0) := LinearMap.range (e.toLinearMap ∘ₗ stabilizedOperator σ Dp w₁ w₂)
  choose a1 k1 hk1 hv1 using fun i => exists_eq_add_of_isCompl_range cm (w₁ i)
  choose a2 k2 hk2 hv2 using fun i => exists_eq_add_of_isCompl_range cm (w₂ i)
  let g : Fin N ⊕ Fin N ⊕ Fin N ⊕ Fin N → (productScale σ' N).Level 0 := fun j => e (match j with
    | .inl i => (a1 i, 0, 0)
    | .inr (.inl i) => (a2 i, 0, 0)
    | .inr (.inr (.inl i)) => (0, EuclideanSpace.single i 1, 0)
    | .inr (.inr (.inr i)) => (0, 0, EuclideanSpace.single i 1))
  let F : Submodule ℝ ((productScale σ' N).Level 0) :=
    (LinearMap.ker Dm).map (e.toLinearMap ∘ₗ LinearMap.inl ℝ Sneg (StandardInnerSpace N × StandardInnerSpace N)) ⊔ Submodule.span ℝ (Set.range g)
  have hFd : FiniteDimensional ℝ F := by
    have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range g)) :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_range g)
    infer_instance
  have hFR : Fᗮ ≤ R := by
    intro x hx
    rw [Submodule.mem_orthogonal] at hx
    set y := e.symm x with hyx
    have hxy : x = e y := by simp [y]
    have hgen : ∀ j, ⟪g j, e y⟫ = 0 := fun j =>
      hx _ (Submodule.mem_sup_right (Submodule.subset_span ⟨j, rfl⟩))
    have hker : ∀ k, Dm k = 0 → σ'.innerForm 0 k y.1 = 0 := by
      intro k hk
      have := hx (e (k, 0, 0)) (Submodule.mem_sup_left ⟨k, hk, rfl⟩)
      rw [hxy, inner_productLevelEquiv] at this
      simpa using this
    have hg1 : ∀ i, σ'.innerForm 0 (a1 i) y.1 = 0 := fun i => by
      have := hgen (.inl i); simp only [g] at this; rw [inner_productLevelEquiv] at this; simpa using this
    have hg2 : ∀ i, σ'.innerForm 0 (a2 i) y.1 = 0 := fun i => by
      have := hgen (.inr (.inl i)); simp only [g] at this; rw [inner_productLevelEquiv] at this; simpa using this
    have he1 : y.2.1 = 0 := by
      ext i
      have := hgen (.inr (.inr (.inl i))); simp only [g] at this; rw [inner_productLevelEquiv] at this; simpa [EuclideanSpace.inner_single_left] using this
    have he2 : y.2.2 = 0 := by
      ext i
      have := hgen (.inr (.inr (.inr i))); simp only [g] at this; rw [inner_productLevelEquiv] at this; simpa [EuclideanSpace.inner_single_left] using this
    obtain ⟨u, k, hk, hy⟩ := exists_eq_add_of_isCompl_range cp y.1
    have hk0 : k = 0 := by
      have h1 := hker k hk
      rw [hy, map_add, σ'.inner_symm 0 k (Dp u), adj, LinearMap.mem_ker.1 hk, map_zero, zero_add] at h1
      exact σ'.eq_zero_of_inner_self_eq_zero k h1
    obtain ⟨b, k', hk', hu⟩ := exists_eq_add_of_isCompl_range cm u
    have hDp : Dp (Dm b) = y.1 := by
      rw [hy, hk0, add_zero, hu, map_add, LinearMap.mem_ker.1 hk', add_zero]
    have hpair : ∀ (v : Sp) (a k : Sp) (a' : Sneg), Dp k = 0 → v = Dm a' + k → σ'.innerForm 0 a' y.1 = 0 →
        σ.innerForm 0 (Dm b) v = 0 := by
      intro v a k a' hk hv ha
      rw [hv, map_add, ← adj, hDp, σ'.inner_symm, ha, σ.inner_symm 0 (Dm b) k, ← adj, hk, map_zero,
        LinearMap.zero_apply, zero_add]
    refine ⟨Dm b, ?_⟩
    rw [hxy]
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
    congr 1
    ext1
    · exact hDp
    ext1
    · rw [he1]; ext i
      simp [stabilizedOperator, hpair (w₁ i) 0 (k1 i) (a1 i) (LinearMap.mem_ker.1 (hk1 i)) (hv1 i) (hg1 i)]
    · rw [he2]; ext i
      simp [stabilizedOperator, hpair (w₂ i) 0 (k2 i) (a2 i) (LinearMap.mem_ker.1 (hk2 i)) (hv2 i) (hg2 i)]
  obtain ⟨hRF, hsp⟩ := orthogonal_le_and_exists_add_mem_orthogonal R F hFR
  have htw : ∀ y, stabilizedAdjointOperator Dm w₁ w₂ y = 0 ↔ e y ∈ Rᗮ := by
    intro y
    constructor
    · intro h
      rw [Submodule.mem_orthogonal]
      rintro _ ⟨u, rfl⟩
      simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
      rw [inner_stabilizedOperator_eq_stabilizedAdjointOperator σ σ' Dp Dm adj, h, map_zero]
    · intro h
      rw [Submodule.mem_orthogonal] at h
      have := h _ ⟨stabilizedAdjointOperator Dm w₁ w₂ y, rfl⟩
      simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply] at this
      rw [inner_stabilizedOperator_eq_stabilizedAdjointOperator σ σ' Dp Dm adj] at this
      exact σ.eq_zero_of_inner_self_eq_zero _ this
  refine ⟨⟨F.map e.symm.toLinearMap, inferInstance, fun y hy => ?_⟩, fun x => ?_⟩
  · exact ⟨e y, hRF ((htw y).1 hy), by simp⟩
  · obtain ⟨r, ⟨u, rfl⟩, z, hz, hxz⟩ := hsp (e x)
    refine ⟨u, e.symm z, (htw _).2 (by simpa using hz), ?_⟩
    have := congrArg e.symm hxz
    simpa using this

end StabilizedOperatorSplitting
end MonopoleEquations
