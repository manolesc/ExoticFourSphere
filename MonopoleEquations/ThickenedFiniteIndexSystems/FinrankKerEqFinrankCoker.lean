import MonopoleEquations.ThickenedFiniteIndexSystems.FiniteIndexRelativeSign

noncomputable section
namespace MonopoleEquations
namespace FiniteIndexStability
open Module

variable {E : Type} [AddCommGroup E] [Module ℝ E]

theorem finrank_ker_eq_finrank_coker_of_eq_sub (f k : E →ₗ[ℝ] E) (hfk : ∀ x, f x = x - k x)
    [FiniteDimensional ℝ (LinearMap.range k)]
    [FiniteDimensional ℝ (E ⧸ LinearMap.range f)] :
    finrank ℝ (LinearMap.ker f) = finrank ℝ (E ⧸ LinearMap.range f) := by
  set V := LinearMap.range k with hVdef
  have hkV : ∀ x, k x ∈ V := fun x => LinearMap.mem_range_self k x
  have hback : ∀ x, f x ∈ V → x ∈ V := by
    intro x hx
    have : x = f x + k x := by rw [hfk]; abel
    rw [this]; exact V.add_mem hx (hkV x)
  have hmaps : ∀ x ∈ V, f x ∈ V := by
    intro x hx; rw [hfk]; exact V.sub_mem hx (hkV x)
  let g : V →ₗ[ℝ] V := f.restrict hmaps
  let φ : V →ₗ[ℝ] E ⧸ LinearMap.range f := (LinearMap.range f).mkQ ∘ₗ V.subtype
  have hφr : LinearMap.range φ = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro q
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
    refine ⟨⟨k x, hkV x⟩, ?_⟩
    simp only [φ, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
      Submodule.mkQ_apply]
    rw [Submodule.Quotient.eq]
    refine ⟨-x, ?_⟩
    rw [map_neg, hfk]; abel
  have hφk : LinearMap.ker φ = LinearMap.range g := by
    ext ⟨v, hv⟩
    simp only [φ, LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply,
      Submodule.coe_subtype, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      LinearMap.mem_range]
    constructor
    · rintro ⟨y, hy⟩
      have hyV : y ∈ V := hback y (hy ▸ hv)
      exact ⟨⟨y, hyV⟩, Subtype.ext (by simp [g, LinearMap.restrict_apply, hy])⟩
    · rintro ⟨⟨y, hyV⟩, hy⟩
      refine ⟨y, ?_⟩
      have := congrArg Subtype.val hy
      simpa [g, LinearMap.restrict_apply] using this
  have hgk : finrank ℝ (LinearMap.ker g) = finrank ℝ (LinearMap.ker f) := by
    have hle : LinearMap.ker f ≤ V := fun x hx => hback x (by
      rw [LinearMap.mem_ker.mp hx]; exact V.zero_mem)
    have heq : LinearMap.ker g = (LinearMap.ker f).comap V.subtype := by
      ext ⟨v, hv⟩
      simp [g, LinearMap.restrict_apply, Subtype.ext_iff]
    rw [heq]
    exact (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
  have h1 := LinearMap.finrank_range_add_finrank_ker g
  have h2 := LinearMap.finrank_range_add_finrank_ker φ
  rw [hφr, finrank_top, hφk] at h2
  omega

end FiniteIndexStability
end MonopoleEquations
