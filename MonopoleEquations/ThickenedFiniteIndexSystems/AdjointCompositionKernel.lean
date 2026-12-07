import MonopoleEquations.ThickenedFiniteIndexSystems.EllipticRegularity
open scoped Topology RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace AdjointCompositionRegularity
open InnerProductScale

variable {S S' S'' S''' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
  [AddCommGroup S''] [Module ℝ S''] [AddCommGroup S'''] [Module ℝ S''']

section
variable (hE : ContinuousExtensionProperties) {σ : InnerProductScale S} {σ' : InnerProductScale S'} {σ'' : InnerProductScale S''} {σ''' : InnerProductScale S'''}
include hE

theorem isBoundedLinear_comp {j k l : ℕ} {P : S →ₗ[ℝ] S'} {R : S' →ₗ[ℝ] S''} (hP : σ.IsBoundedLinear σ' j k P)
    (hR : σ'.IsBoundedLinear σ'' k l R) : σ.IsBoundedLinear σ'' j l (R ∘ₗ P) :=
  (((hE S σ S' σ' j k).2.2.2.2.2.2.2.2.2.2.2 S'' σ'' l).1 P R hP hR).1

theorem continuousExtension_comp {j k l : ℕ} {P : S →ₗ[ℝ] S'} {R : S' →ₗ[ℝ] S''} (hP : σ.IsBoundedLinear σ' j k P)
    (hR : σ'.IsBoundedLinear σ'' k l R) : σ.continuousExtension σ'' j l (R ∘ₗ P) = σ'.continuousExtension σ'' k l R ∘L σ.continuousExtension σ' j k P :=
  (((hE S σ S' σ' j k).2.2.2.2.2.2.2.2.2.2.2 S'' σ'' l).1 P R hP hR).2

theorem continuousExtension_comp_eq_of_comp_eq {j k l m : ℕ} {P : S →ₗ[ℝ] S'} {R : S' →ₗ[ℝ] S''} {P' : S →ₗ[ℝ] S'''}
    {R' : S''' →ₗ[ℝ] S''} (hP : σ.IsBoundedLinear σ' j k P) (hR : σ'.IsBoundedLinear σ'' k l R) (hP' : σ.IsBoundedLinear σ''' j m P')
    (hR' : σ'''.IsBoundedLinear σ'' m l R') (h : R ∘ₗ P = R' ∘ₗ P') :
    σ'.continuousExtension σ'' k l R ∘L σ.continuousExtension σ' j k P = σ'''.continuousExtension σ'' m l R' ∘L σ.continuousExtension σ''' j m P' := by
  rw [← continuousExtension_comp hE hP hR, ← continuousExtension_comp hE hP' hR', h]

theorem isBoundedLinear_add {j k : ℕ} {P P' : S →ₗ[ℝ] S'} (hP : σ.IsBoundedLinear σ' j k P) (hP' : σ.IsBoundedLinear σ' j k P') :
    σ.IsBoundedLinear σ' j k (P + P') := by
  have := ((hE S σ S' σ' j k).2.2.2.2.2.2.2.2.2.2.1 P P' 1 hP hP').1
  simpa using this

theorem isBoundedLinear_add_smul {j k : ℕ} {P P' : S →ₗ[ℝ] S'} (c : ℝ) (hP : σ.IsBoundedLinear σ' j k P)
    (hP' : σ.IsBoundedLinear σ' j k P') : σ.IsBoundedLinear σ' j k (P + c • P') :=
  ((hE S σ S' σ' j k).2.2.2.2.2.2.2.2.2.2.1 P P' c hP hP').1

theorem isBoundedLinear_id_of_le {j k : ℕ} (h : k ≤ j) : σ.IsBoundedLinear σ j k LinearMap.id :=
  ⟨1, fun u => by rw [LinearMap.id_apply, one_mul]; exact (hE S σ S σ j k).2.2.2.2.1 u h⟩

theorem continuousExtension_id (k : ℕ) : σ.continuousExtension σ k k LinearMap.id = 1 := (hE S σ S σ k k).2.2.2.2.2.2.1

end

theorem adjoint_apply_eq_zero_of_comp_eq_zero {σ : InnerProductScale S} {σ' : InnerProductScale S'} {T : S →ₗ[ℝ] S'} {Ts : S' →ₗ[ℝ] S}
    (adj : ∀ u v, σ'.innerForm 0 (T u) v = σ.innerForm 0 u (Ts v)) (v : S') (h : T (Ts v) = 0) : Ts v = 0 :=
  σ.eq_zero_of_inner_self_eq_zero _ (by rw [← adj (Ts v) v, h]; simp)

theorem inner_comp_adjoint_self_nonneg {σ : InnerProductScale S} {σ' : InnerProductScale S'} {T : S →ₗ[ℝ] S'} {Ts : S' →ₗ[ℝ] S}
    (adj : ∀ u v, σ'.innerForm 0 (T u) v = σ.innerForm 0 u (Ts v)) (v : S') : 0 ≤ σ'.innerForm 0 (T (Ts v)) v := by
  rw [adj]; exact σ.inner_zero_self_nonneg _

theorem ker_comp_adjoint {σ : InnerProductScale S} {σ' : InnerProductScale S'} {T : S →ₗ[ℝ] S'} {Ts : S' →ₗ[ℝ] S}
    (adj : ∀ u v, σ'.innerForm 0 (T u) v = σ.innerForm 0 u (Ts v)) :
    LinearMap.ker (T ∘ₗ Ts) = LinearMap.ker Ts := by
  ext v
  simp only [LinearMap.mem_ker, LinearMap.comp_apply]
  exact ⟨adjoint_apply_eq_zero_of_comp_eq_zero adj v, fun h => by rw [h, map_zero]⟩

theorem range_comp_eq_range_of_isCompl {T : S →ₗ[ℝ] S'} {Ts : S' →ₗ[ℝ] S}
    (h : IsCompl (LinearMap.range Ts) (LinearMap.ker T)) :
    LinearMap.range (T ∘ₗ Ts) = LinearMap.range T := by
  refine le_antisymm (LinearMap.range_comp_le_range _ _) ?_
  rintro _ ⟨u, rfl⟩
  have hu : u ∈ LinearMap.range Ts ⊔ LinearMap.ker T := by rw [h.sup_eq_top]; trivial
  obtain ⟨a, ⟨w, rfl⟩, b, hb, rfl⟩ := Submodule.mem_sup.1 hu
  refine ⟨w, ?_⟩
  rw [LinearMap.mem_ker] at hb
  simp [hb]

theorem algebraicIndex_comp_adjoint_eq_zero {σ : InnerProductScale S} {σ' : InnerProductScale S'} {T : S →ₗ[ℝ] S'} {Ts : S' →ₗ[ℝ] S}
    (adj : ∀ u v, σ'.innerForm 0 (T u) v = σ.innerForm 0 u (Ts v))
    (h1 : IsCompl (LinearMap.range T) (LinearMap.ker Ts))
    (h2 : IsCompl (LinearMap.range Ts) (LinearMap.ker T)) : algebraicIndex (T ∘ₗ Ts) = 0 := by
  unfold algebraicIndex
  have e1 : Module.finrank ℝ (LinearMap.ker (T ∘ₗ Ts)) = Module.finrank ℝ (LinearMap.ker Ts) := by
    rw [ker_comp_adjoint adj]
  have e2 : Module.finrank ℝ (S' ⧸ LinearMap.range (T ∘ₗ Ts)) =
      Module.finrank ℝ (LinearMap.ker Ts) :=
    ((Submodule.quotEquivOfEq _ _ (range_comp_eq_range_of_isCompl h2)).trans
      (Submodule.quotientEquivOfIsCompl _ _ h1)).finrank_eq
  rw [e1, e2, sub_self]

end AdjointCompositionRegularity
end MonopoleEquations
