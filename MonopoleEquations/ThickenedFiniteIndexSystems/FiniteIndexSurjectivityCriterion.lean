import MonopoleEquations.ThickenedFiniteIndexSystems.FiniteIndexRelativeSign
open scoped Topology
noncomputable section
namespace MonopoleEquations
namespace AugmentedLinearizationSurjectivity

section
variable {W V Q Q' : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup Q'] [NormedSpace ℝ Q']

lemma isFiniteIndex_of_injective_of_finite_complement [FiniteDimensional ℝ Q] (J : W →L[ℝ] V) (i : Q →L[ℝ] V) (p : V →L[ℝ] Q')
    (hinj : Function.Injective J) (hr : ∀ v, v ∈ J.range ↔ p v = 0)
    (hspan : ∀ v, ∃ w q, v = J w + i q) : IsFiniteIndex J := by
  refine ⟨?_, ?_, ?_⟩
  · have : J.ker = ⊥ := LinearMap.ker_eq_bot.mpr hinj
    rw [this]; infer_instance
  · have : (J.range : Set V) = p ⁻¹' {0} := by
      ext v; simp only [SetLike.mem_coe, Set.mem_preimage, Set.mem_singleton_iff]; exact hr v
    rw [this]; exact (isClosed_singleton).preimage p.continuous
  · have hs : Function.Surjective ((J.range).mkQ ∘ₗ (i : Q →ₗ[ℝ] V)) := by
      intro x
      obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ x
      obtain ⟨w, q, rfl⟩ := hspan v
      refine ⟨q, ?_⟩
      simp only [LinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_coe]
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      simp
    exact Module.Finite.of_surjective _ hs

end

section
variable {E V L : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup L] [NormedSpace ℝ L]

lemma isClosed_range_of_isFiniteIndex_prod (D : E →L[ℝ] V) (δ : E →L[ℝ] L) (h : IsFiniteIndex (D.prod δ)) :
    IsClosed (D.range : Set V) := by
  haveI := h.finiteDimensional_cokernel
  let M : Submodule ℝ (V × L) := (D.prod δ).range ⊔ LinearMap.range (LinearMap.inr ℝ V L)
  have hM : IsClosed (M : Set (V × L)) :=
    Submodule.isClosed_mono_of_finiteDimensional_quotient h.isClosed_range le_sup_left
  have he : (D.range : Set V) = (fun x => (x, (0 : L))) ⁻¹' (M : Set (V × L)) := by
    ext x
    simp only [SetLike.mem_coe, Set.mem_preimage]
    constructor
    · rintro ⟨z, rfl⟩
      refine Submodule.mem_sup.mpr ⟨(D z, δ z), ⟨z, rfl⟩, (0, -δ z), ⟨-δ z, rfl⟩, ?_⟩
      simp
    · intro hx
      obtain ⟨a, ⟨z, rfl⟩, b, ⟨l, rfl⟩, hab⟩ := Submodule.mem_sup.mp hx
      refine ⟨z, ?_⟩
      have := congrArg Prod.fst hab
      simpa using this
  rw [he]
  exact hM.preimage (continuous_id.prodMk continuous_const)

lemma surjective_of_isFiniteIndex_prod_of_dense_subset_range (D : E →L[ℝ] V) (δ : E →L[ℝ] L) (h : IsFiniteIndex (D.prod δ)) (S : Set V)
    (hS : Dense S) (hsub : S ⊆ D.range) : Function.Surjective D := by
  have hc := isClosed_range_of_isFiniteIndex_prod D δ h
  intro v
  have : v ∈ closure S := hS v
  have := closure_minimal hsub hc this
  exact this
end

end AugmentedLinearizationSurjectivity
end MonopoleEquations
