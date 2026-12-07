import MonopoleEquations.ThickenedFiniteIndexSystems.EllipticRegularity
open scoped Topology
noncomputable section
namespace MonopoleEquations
namespace FiniteIndexSplitting
open InnerProductScale
variable {S S' S'' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
  [AddCommGroup S''] [Module ℝ S'']

theorem continuousExtension_comp [Fact ContinuousExtensionProperties] (σ : InnerProductScale S) (σ' : InnerProductScale S') (σ'' : InnerProductScale S'') (j k l : ℕ)
    (P : S →ₗ[ℝ] S') (R : S' →ₗ[ℝ] S'') (hP : σ.IsBoundedLinear σ' j k P) (hR : σ'.IsBoundedLinear σ'' k l R) :
    σ.continuousExtension σ'' j l (R ∘ₗ P) = σ'.continuousExtension σ'' k l R ∘L σ.continuousExtension σ' j k P := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h⟩ := (Fact.out : ContinuousExtensionProperties) S σ S' σ' j k
  exact ((h S'' σ'' l).1 P R hP hR).2

theorem isBoundedLinear_id_of_le [Fact ContinuousExtensionProperties] (σ : InnerProductScale S) (j k : ℕ) (h : k ≤ j) : σ.IsBoundedLinear σ j k LinearMap.id := by
  obtain ⟨-, -, -, -, h5, -⟩ := (Fact.out : ContinuousExtensionProperties) S σ S σ j k
  exact ⟨1, fun u => by simpa using h5 u h⟩

theorem continuousExtension_id (σ : InnerProductScale S) (j k : ℕ) : σ.continuousExtension σ j k LinearMap.id = σ.inclusion j k := rfl

theorem continuousExtension_inclusion [Fact ContinuousExtensionProperties] (σ : InnerProductScale S) (σ' : InnerProductScale S') (k : ℕ) (R : S →ₗ[ℝ] S')
    (h0 : σ.IsBoundedLinear σ' k k R) (h1 : σ.IsBoundedLinear σ' (k + 1) (k + 1) R) (y : σ.CompletedLevel (k + 1)) :
    σ.continuousExtension σ' k k R (σ.inclusion (k + 1) k y) = σ'.inclusion (k + 1) k (σ.continuousExtension σ' (k + 1) (k + 1) R y) := by
  have a1 := continuousExtension_comp σ σ σ' (k + 1) k k LinearMap.id R (isBoundedLinear_id_of_le σ (k + 1) k (by omega)) h0
  have a2 := continuousExtension_comp σ σ' σ' (k + 1) (k + 1) k R LinearMap.id h1 (isBoundedLinear_id_of_le σ' (k + 1) k (by omega))
  rw [LinearMap.comp_id, continuousExtension_id] at a1
  rw [LinearMap.id_comp, continuousExtension_id] at a2
  rw [← ContinuousLinearMap.comp_apply, ← a1, a2, ContinuousLinearMap.comp_apply]

variable {SW SY SL : Type} [AddCommGroup SW] [Module ℝ SW] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL]

theorem finiteIndex_prod_and_regularity_of_split [Fact ContinuousExtensionProperties] [Fact SplittingExtendsToCompletedLevel] [Fact IndexCalculus]
    (σ : InnerProductScale S) (τ : InnerProductScale SW) (σY : InnerProductScale SY) (σL : InnerProductScale SL)
    (T : S →ₗ[ℝ] SW) (pY : SW →ₗ[ℝ] SY) (pL : SW →ₗ[ℝ] SL) (iY : SY →ₗ[ℝ] SW) (iL : SL →ₗ[ℝ] SW)
    (hT : HasEllipticRegularity σ τ 1 T) (bpY : ∀ k, τ.IsBoundedLinear σY k k pY) (bpL : ∀ k, τ.IsBoundedLinear σL k k pL)
    (biY : ∀ k, σY.IsBoundedLinear τ k k iY) (biL : ∀ k, σL.IsBoundedLinear τ k k iL)
    (hs : ∀ w, iL (pL w) + iY (pY w) = w) (hL : ∀ ξ, pL (iL ξ) = ξ ∧ pY (iL ξ) = 0)
    (hY : ∀ y, pY (iY y) = y ∧ pL (iY y) = 0)
    (P' : S →ₗ[ℝ] SY) (D' : S →ₗ[ℝ] SL) (hP' : pY ∘ₗ T = P') (hD' : pL ∘ₗ T = D') :
    (∀ k, IsFiniteIndex ((σ.continuousExtension σY (k + 1) k P').prod (σ.continuousExtension σL (k + 1) k D'))) ∧
    ∀ k (x : σ.CompletedLevel (k + 1)) (y : σY.CompletedLevel (k + 1)) (z : σL.CompletedLevel (k + 1)),
      σ.continuousExtension σY (k + 1) k P' x = σY.inclusion (k + 1) k y →
      σ.continuousExtension σL (k + 1) k D' x = σL.inclusion (k + 1) k z →
      ∃ w : σ.CompletedLevel (k + 2), σ.inclusion (k + 2) (k + 1) w = x := by
  subst hP' hD'
  have split : ∀ k, ∃ e : τ.CompletedLevel k ≃L[ℝ] (σY.CompletedLevel k × σL.CompletedLevel k),
      (∀ x, e x = (τ.continuousExtension σY k k pY x, τ.continuousExtension σL k k pL x)) ∧
      ∀ y z, e.symm (y, z) = σY.continuousExtension τ k k iY y + σL.continuousExtension τ k k iL z := fun k =>
    (Fact.out : SplittingExtendsToCompletedLevel) SW τ SY σY SL σL k pY pL iY iL (bpY k) (bpL k) (biY k) (biL k)
      (fun u => by rw [add_comm]; exact hs u) (fun u => (hY u).1) (fun u => (hL u).1)
      (fun u => (hL u).2) (fun u => (hY u).2)
  have cP : ∀ k, σ.continuousExtension σY (k + 1) k (pY ∘ₗ T) = τ.continuousExtension σY k k pY ∘L σ.continuousExtension τ (k + 1) k T :=
    fun k => continuousExtension_comp σ τ σY (k + 1) k k T pY (hT.isBoundedLinear k) (bpY k)
  have cD : ∀ k, σ.continuousExtension σL (k + 1) k (pL ∘ₗ T) = τ.continuousExtension σL k k pL ∘L σ.continuousExtension τ (k + 1) k T :=
    fun k => continuousExtension_comp σ τ σL (k + 1) k k T pL (hT.isBoundedLinear k) (bpL k)
  refine ⟨fun k => ?_, fun k x y z hy hz => ?_⟩
  · obtain ⟨e, he, -⟩ := split k
    have heq : (σ.continuousExtension σY (k + 1) k (pY ∘ₗ T)).prod (σ.continuousExtension σL (k + 1) k (pL ∘ₗ T)) =
        (e : τ.CompletedLevel k →L[ℝ] σY.CompletedLevel k × σL.CompletedLevel k) ∘L σ.continuousExtension τ (k + 1) k T := by
      ext1 x
      simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, he, cP, cD]
    rw [heq]
    have hA := (hT.isFiniteIndex_and_index_eq k).1
    have hI := (Fact.out : IndexCalculus) (τ.CompletedLevel k) (σY.CompletedLevel k × σL.CompletedLevel k) (e : τ.CompletedLevel k →L[ℝ] σY.CompletedLevel k × σL.CompletedLevel k)
    exact (((Fact.out : IndexCalculus) (σ.CompletedLevel (k + 1)) (τ.CompletedLevel k) (σ.continuousExtension τ (k + 1) k T)).2.2.2.2.1
      (σY.CompletedLevel k × σL.CompletedLevel k) _ hA (hI.1 ⟨e, rfl⟩).1).1
  · obtain ⟨e, he, hes⟩ := split k
    have h1 : e (σ.continuousExtension τ (k + 1) k T x) = (σY.inclusion (k + 1) k y, σL.inclusion (k + 1) k z) := by
      rw [he, ← hy, ← hz, cP, cD]
      rfl
    have hx : σ.continuousExtension τ (k + 1) k T x = τ.inclusion (k + 1) k
        (σY.continuousExtension τ (k + 1) (k + 1) iY y + σL.continuousExtension τ (k + 1) (k + 1) iL z) := by
      rw [← e.symm_apply_apply (σ.continuousExtension τ (k + 1) k T x), h1, hes, map_add,
        continuousExtension_inclusion σY τ k iY (biY k) (biY (k + 1)), continuousExtension_inclusion σL τ k iL (biL k) (biL (k + 1))]
    exact hT.exists_inclusion_eq_of_extension_eq_inclusion k x _ hx

end FiniteIndexSplitting
end MonopoleEquations
