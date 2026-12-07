import MonopoleEquations.WeightedAnalysis.ConcreteRealization
open scoped Topology RealInnerProductSpace
open Filter
noncomputable section
namespace MonopoleEquations
namespace GaugeFixingIndex
open InnerProductScale

section
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem isFiniteIndex_comp_invertible_and_index_eq (T : X →L[ℝ] Y) (A A' : X →L[ℝ] X) (h1 : A ∘L A' = 1) (h2 : A' ∘L A = 1)
    (hT : IsFiniteIndex T) : IsFiniteIndex (T ∘L A) ∧ index (T ∘L A) = index T := by
  have hs : Function.Surjective A := fun x => ⟨A' x, by simpa using congrArg (fun f => f x) h1⟩
  have hi : Function.Injective A := fun x y hxy => by
    have := congrArg A' hxy
    simpa [← ContinuousLinearMap.comp_apply, h2] using this
  let e : X ≃ₗ[ℝ] X := LinearEquiv.ofBijective (A : X →ₗ[ℝ] X) ⟨hi, hs⟩
  have hr : (T ∘L A).range = T.range := by
    change LinearMap.range ((T : X →ₗ[ℝ] Y) ∘ₗ (A : X →ₗ[ℝ] X)) = LinearMap.range (T : X →ₗ[ℝ] Y)
    exact LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 hs)
  have hk : (T ∘L A).ker = (T.ker).map (e.symm : X →ₗ[ℝ] X) := by
    change LinearMap.ker ((T : X →ₗ[ℝ] Y) ∘ₗ (e : X →ₗ[ℝ] X)) = _
    rw [LinearMap.ker_comp, Submodule.comap_equiv_eq_map_symm]
  have hf : Module.finrank ℝ (T ∘L A).ker = Module.finrank ℝ T.ker := by
    rw [hk]; exact LinearEquiv.finrank_map_eq e.symm _
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [hk]; have := hT.finiteDimensional_ker; infer_instance
  · rw [hr]; exact hT.isClosed_range
  · rw [hr]; exact hT.finiteDimensional_cokernel
  · unfold index; rw [hf, hr]
end

section
variable {S S' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
theorem algebraicIndex_comp_of_inverse (Q : S →ₗ[ℝ] S') (E E' : S →ₗ[ℝ] S) (h1 : ∀ u, E (E' u) = u) (h2 : ∀ u, E' (E u) = u) :
    algebraicIndex (Q ∘ₗ E) = algebraicIndex Q := by
  let e : S ≃ₗ[ℝ] S := LinearEquiv.ofLinear E E' (LinearMap.ext h1) (LinearMap.ext h2)
  have hr : LinearMap.range (Q ∘ₗ E) = LinearMap.range Q :=
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 fun u => ⟨E' u, h1 u⟩)
  have hk : LinearMap.ker (Q ∘ₗ E) = (LinearMap.ker Q).map (e.symm : S →ₗ[ℝ] S) := by
    change LinearMap.ker (Q ∘ₗ (e : S →ₗ[ℝ] S)) = _
    rw [LinearMap.ker_comp, Submodule.comap_equiv_eq_map_symm]
  unfold algebraicIndex
  rw [hk, LinearEquiv.finrank_map_eq, hr]
end

section
variable {S S' S'' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
  [AddCommGroup S''] [Module ℝ S'']
theorem continuousExtension_comp [Fact ContinuousExtensionProperties] (σ : InnerProductScale S) (σ' : InnerProductScale S') (σ'' : InnerProductScale S'') (j k l : ℕ) (P : S →ₗ[ℝ] S')
    (R : S' →ₗ[ℝ] S'') (hP : σ.IsBoundedLinear σ' j k P) (hR : σ'.IsBoundedLinear σ'' k l R) :
    σ.IsBoundedLinear σ'' j l (R ∘ₗ P) ∧ σ.continuousExtension σ'' j l (R ∘ₗ P) = σ'.continuousExtension σ'' k l R ∘L σ.continuousExtension σ' j k P :=
  (((Fact.out : ContinuousExtensionProperties) S σ S' σ' j k).2.2.2.2.2.2.2.2.2.2.2 S'' σ'' l).1 P R hP hR
theorem inclusion_self_eq_one [Fact ContinuousExtensionProperties] (σ : InnerProductScale S) (j : ℕ) : σ.inclusion j j = 1 :=
  ((Fact.out : ContinuousExtensionProperties) S σ S σ j j).2.2.2.2.2.2.1
theorem isBoundedLinear_id_of_le [Fact ContinuousExtensionProperties] (σ : InnerProductScale S) (j k : ℕ) (h : k ≤ j) : σ.IsBoundedLinear σ j k LinearMap.id :=
  ⟨1, fun u => by simpa using ((Fact.out : ContinuousExtensionProperties) S σ S σ j k).2.2.2.2.1 u h⟩

theorem comp_boundedEquiv_and_index_eq [Fact ContinuousExtensionProperties] (σ : InnerProductScale S) (σ' : InnerProductScale S') (d : ℕ) (Q : S →ₗ[ℝ] S')
    (E E' : S →ₗ[ℝ] S) (h1 : ∀ u, E (E' u) = u) (h2 : ∀ u, E' (E u) = u)
    (hb : ∀ k, σ.IsBoundedLinear σ k k E) (hb' : ∀ k, σ.IsBoundedLinear σ k k E') (h : HasEllipticRegularity σ σ' d Q) :
    HasEllipticRegularity σ σ' d (Q ∘ₗ E) ∧ algebraicIndex (Q ∘ₗ E) = algebraicIndex Q := by
  have hEE' : E ∘ₗ E' = LinearMap.id := LinearMap.ext h1
  have hE'E : E' ∘ₗ E = LinearMap.id := LinearMap.ext h2
  have hA : ∀ j, σ.continuousExtension σ j j E ∘L σ.continuousExtension σ j j E' = 1 := by
    intro j; rw [← (continuousExtension_comp σ σ σ j j j E' E (hb' j) (hb j)).2, hEE']; exact inclusion_self_eq_one σ j
  have hA' : ∀ j, σ.continuousExtension σ j j E' ∘L σ.continuousExtension σ j j E = 1 := by
    intro j; rw [← (continuousExtension_comp σ σ σ j j j E E' (hb j) (hb' j)).2, hE'E]; exact inclusion_self_eq_one σ j
  have hi := algebraicIndex_comp_of_inverse Q E E' h1 h2
  refine ⟨⟨fun k => (continuousExtension_comp σ σ σ' (k + d) (k + d) k E Q (hb _) (h.isBoundedLinear k)).1, fun k => ?_, ?_⟩, hi⟩
  · rw [(continuousExtension_comp σ σ σ' (k + d) (k + d) k E Q (hb _) (h.isBoundedLinear k)).2, hi]
    obtain ⟨h3, h4⟩ := isFiniteIndex_comp_invertible_and_index_eq _ _ _ (hA (k + d)) (hA' (k + d)) (h.isFiniteIndex_and_index_eq k).1
    exact ⟨h3, h4.trans (h.isFiniteIndex_and_index_eq k).2⟩
  · intro k x y hxy
    rw [(continuousExtension_comp σ σ σ' (k + d) (k + d) k E Q (hb _) (h.isBoundedLinear k)).2] at hxy
    obtain ⟨z, hz⟩ := h.exists_inclusion_eq_of_extension_eq_inclusion k (σ.continuousExtension σ (k + d) (k + d) E x) y hxy
    refine ⟨σ.continuousExtension σ (k + 1 + d) (k + 1 + d) E' z, ?_⟩
    have hid := isBoundedLinear_id_of_le σ (k + 1 + d) (k + d) (by omega)
    have c1 := (continuousExtension_comp σ σ σ (k + 1 + d) (k + 1 + d) (k + d) E' LinearMap.id (hb' _) hid).2
    have c2 := (continuousExtension_comp σ σ σ (k + 1 + d) (k + d) (k + d) LinearMap.id E' hid (hb' _)).2
    rw [LinearMap.id_comp] at c1
    rw [LinearMap.comp_id] at c2
    have : σ.inclusion (k + 1 + d) (k + d) (σ.continuousExtension σ (k + 1 + d) (k + 1 + d) E' z) =
        σ.continuousExtension σ (k + d) (k + d) E' (σ.inclusion (k + 1 + d) (k + d) z) := by
      change (σ.inclusion (k + 1 + d) (k + d) ∘L σ.continuousExtension σ (k + 1 + d) (k + 1 + d) E') z =
        (σ.continuousExtension σ (k + d) (k + d) E' ∘L σ.inclusion (k + 1 + d) (k + d)) z
      unfold InnerProductScale.inclusion; rw [← c1, ← c2]
    rw [this, hz, ← ContinuousLinearMap.comp_apply, hA' (k + d)]; rfl
end
end GaugeFixingIndex
end MonopoleEquations
