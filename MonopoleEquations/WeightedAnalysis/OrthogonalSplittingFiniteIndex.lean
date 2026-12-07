import MonopoleEquations.WeightedAnalysis.InnerProductScaleProperties
import MonopoleEquations.ThickenedFiniteIndexSystems.NormScaleInclusion
open scoped Topology RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace FiniteIndexOrthogonalSplitting
open InnerProductScale NormScaleExtension

section
variable [Fact ContinuousExtensionProperties] [Fact SplittingExtendsToCompletedLevel] [Fact IndexCalculus]
variable {S W Y M : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup W] [Module ℝ W]
  [AddCommGroup Y] [Module ℝ Y] [AddCommGroup M] [Module ℝ M]

theorem continuousExtension_inclusion {A : Type} [AddCommGroup A] [Module ℝ A] (σA : InnerProductScale A) (σW : InnerProductScale W)
    (i : A →ₗ[ℝ] W) (k : ℕ) (hi : ∀ k, σA.IsBoundedLinear σW k k i) (y : σA.CompletedLevel (k + 1)) :
    σA.continuousExtension σW k k i (σA.inclusion (k + 1) k y) = σW.inclusion (k + 1) k (σA.continuousExtension σW (k + 1) (k + 1) i y) := by
  have h1 := (continuousExtension_comp σA σA σW (isBoundedLinear_id σA (Nat.le_succ k)) (hi k)).2
  have h2 := (continuousExtension_comp σA σW σW (hi (k + 1)) (isBoundedLinear_id σW (Nat.le_succ k))).2
  rw [LinearMap.comp_id] at h1
  rw [LinearMap.id_comp, h1] at h2
  have := congrArg (fun F => F y) h2
  simpa [InnerProductScale.inclusion] using this

theorem isFiniteIndex_prod_of_orthogonalSplitting (σ : InnerProductScale S) (σW : InnerProductScale W) (σY : InnerProductScale Y) (σM : InnerProductScale M) (T : S →ₗ[ℝ] W)
    (pY : W →ₗ[ℝ] Y) (pM : W →ₗ[ℝ] M) (iY : Y →ₗ[ℝ] W) (iM : M →ₗ[ℝ] W)
    (hsp : OrthogonalSplitting σW σY σM pY pM iY iM) (hT : HasEllipticRegularity σ σW 1 T) (k : ℕ) :
    (IsFiniteIndex ((σ.continuousExtension σY (k + 1) k (pY ∘ₗ T)).prod (σ.continuousExtension σM (k + 1) k (pM ∘ₗ T))) ∧
      index ((σ.continuousExtension σY (k + 1) k (pY ∘ₗ T)).prod (σ.continuousExtension σM (k + 1) k (pM ∘ₗ T))) = algebraicIndex T) ∧
    (∀ (x : σ.CompletedLevel (k + 1)) (y : σY.CompletedLevel (k + 1)) (z : σM.CompletedLevel (k + 1)),
      σ.continuousExtension σY (k + 1) k (pY ∘ₗ T) x = σY.inclusion (k + 1) k y →
      σ.continuousExtension σM (k + 1) k (pM ∘ₗ T) x = σM.inclusion (k + 1) k z →
      ∃ w : σ.CompletedLevel (k + 2), σ.inclusion (k + 2) (k + 1) w = x) ∧
    ∃ e : σW.CompletedLevel k ≃L[ℝ] (σY.CompletedLevel k × σM.CompletedLevel k), (∀ x, e x = (σW.continuousExtension σY k k pY x, σW.continuousExtension σM k k pM x)) ∧
      (∀ y z, e.symm (y, z) = σY.continuousExtension σW k k iY y + σM.continuousExtension σW k k iM z) ∧
      ∀ T' : S →ₗ[ℝ] W, σ.IsBoundedLinear σW (k + 1) k T' → (e : _ →L[ℝ] _) ∘L σ.continuousExtension σW (k + 1) k T' =
        (σ.continuousExtension σY (k + 1) k (pY ∘ₗ T')).prod (σ.continuousExtension σM (k + 1) k (pM ∘ₗ T')) := by
  obtain ⟨e, he, hes⟩ := (Fact.out : SplittingExtendsToCompletedLevel) W σW Y σY M σM k pY pM iY iM
    (hsp.isOrderZeroWithAdjoint_left.adjoint_bounded k) (hsp.isOrderZeroWithAdjoint_right.adjoint_bounded k) (hsp.isOrderZeroWithAdjoint_left.bounded k) (hsp.isOrderZeroWithAdjoint_right.bounded k) hsp.incl_proj_add_incl_proj hsp.proj_left_incl_left hsp.proj_right_incl_right hsp.proj_left_incl_right hsp.proj_right_incl_left
  have hcomp : ∀ T' : S →ₗ[ℝ] W, σ.IsBoundedLinear σW (k + 1) k T' → (e : _ →L[ℝ] _) ∘L σ.continuousExtension σW (k + 1) k T' =
      (σ.continuousExtension σY (k + 1) k (pY ∘ₗ T')).prod (σ.continuousExtension σM (k + 1) k (pM ∘ₗ T')) := by
    intro T' hT'
    rw [(continuousExtension_comp σ σW σY hT' (hsp.isOrderZeroWithAdjoint_left.adjoint_bounded k)).2, (continuousExtension_comp σ σW σM hT' (hsp.isOrderZeroWithAdjoint_right.adjoint_bounded k)).2]
    ext1 x
    simp [he]
  have hfac := hcomp T (hT.isBoundedLinear k)
  refine ⟨?_, ?_, e, he, hes, hcomp⟩
  · rw [← hfac]
    have hA := (Fact.out : IndexCalculus)
    have he1 := ((hA _ _ (e : σW.CompletedLevel k →L[ℝ] (σY.CompletedLevel k × σM.CompletedLevel k))).1 ⟨e, rfl⟩)
    have h2 := (hA _ _ (σ.continuousExtension σW (k + 1) k T)).2.2.2.2.1 _ (e : σW.CompletedLevel k →L[ℝ] (σY.CompletedLevel k × σM.CompletedLevel k))
      (hT.isFiniteIndex_and_index_eq k).1 he1.1
    refine ⟨h2.1, ?_⟩
    rw [h2.2, he1.2, (hT.isFiniteIndex_and_index_eq k).2, zero_add]
  · intro x y z hy hz
    have hx : σ.continuousExtension σW (k + 1) k T x =
        σW.inclusion (k + 1) k (σY.continuousExtension σW (k + 1) (k + 1) iY y + σM.continuousExtension σW (k + 1) (k + 1) iM z) := by
      have h1 : e (σ.continuousExtension σW (k + 1) k T x) = (σY.inclusion (k + 1) k y, σM.inclusion (k + 1) k z) := by
        have := congrArg (fun F => F x) hfac
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          ContinuousLinearEquiv.coe_coe] at this
        rw [this, hy, hz]
      have h2 := congrArg e.symm h1
      rw [e.symm_apply_apply, hes] at h2
      rw [h2, map_add, continuousExtension_inclusion σY σW iY k hsp.isOrderZeroWithAdjoint_left.bounded y, continuousExtension_inclusion σM σW iM k hsp.isOrderZeroWithAdjoint_right.bounded z]
    obtain ⟨w, hw⟩ := hT.exists_inclusion_eq_of_extension_eq_inclusion k x _ hx
    exact ⟨w, hw⟩
end
end FiniteIndexOrthogonalSplitting

theorem splitEllipticOperatorFiniteIndex [Fact ContinuousExtensionProperties] [Fact SplittingExtendsToCompletedLevel] [Fact IndexCalculus] : RegularitySplitTarget := by
  intro S _ _ σ W _ _ σW Y _ _ σY M _ _ σM T pY pM iY iM _ _ _ _ hsp hT k
  exact FiniteIndexOrthogonalSplitting.isFiniteIndex_prod_of_orthogonalSplitting σ σW σY σM T pY pM iY iM hsp hT k

instance instFactFold [Fact ContinuousExtensionProperties] [Fact SplittingExtendsToCompletedLevel] [Fact IndexCalculus] :
    Fact RegularitySplitTarget := ⟨splitEllipticOperatorFiniteIndex⟩
end MonopoleEquations
