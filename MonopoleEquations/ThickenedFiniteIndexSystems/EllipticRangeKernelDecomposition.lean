import MonopoleEquations.ThickenedFiniteIndexSystems.RangeKernelAdjointComplement
open scoped Topology RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace EllipticRegularityFiniteKernel
open InnerProductScale

variable {S S' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
variable [Fact ContinuousExtensionProperties] [Fact InclusionProperties] [Fact KerFiniteRangeClosedOfEstimate] [Fact ApproximableIsClosedIdeal] (σ : InnerProductScale S) (σ' : InnerProductScale S')
  {P : S →ₗ[ℝ] S'} {Ps : S' →ₗ[ℝ] S}

theorem finrank_ker_continuousExtension (hP : IsOverdeterminedElliptic σ σ' P Ps) (hσ : σ.IsAdmissible) (hσ' : σ'.IsAdmissible) (k : ℕ) :
    Module.finrank ℝ (LinearMap.ker (σ.continuousExtension σ' (k + 1) k P : σ.CompletedLevel (k + 1) →ₗ[ℝ] σ'.CompletedLevel k)) =
      Module.finrank ℝ (LinearMap.ker P) := by
  set A : σ.CompletedLevel (k + 1) →ₗ[ℝ] σ'.CompletedLevel k := (σ.continuousExtension σ' (k + 1) k P : σ.CompletedLevel (k + 1) →ₗ[ℝ] σ'.CompletedLevel k) with hA
  let f : LinearMap.ker P →ₗ[ℝ] LinearMap.ker A :=
    LinearMap.codRestrict (LinearMap.ker A) ((σ.toCompletedLevel (k + 1)).comp (LinearMap.ker P).subtype)
      fun u => by
        simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype, hA,
          ContinuousLinearMap.coe_coe]
        rw [continuousExtension_toCompletedLevel σ σ' (hP.bounded_succ k), LinearMap.mem_ker.1 u.2, map_zero]
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      have := congrArg Subtype.val hab
      simp only [f, LinearMap.codRestrict_apply, LinearMap.comp_apply,
        Submodule.coe_subtype] at this
      exact Subtype.ext (toCompletedLevel_injective σ _ this)
    · intro y
      obtain ⟨u, hu1, hu2⟩ := exists_solution_of_continuousExtension_eq_zero σ σ' hP hσ hσ' k y.1 (LinearMap.mem_ker.1 y.2)
      exact ⟨⟨u, LinearMap.mem_ker.2 hu2⟩, Subtype.ext hu1⟩
  exact (LinearEquiv.ofBijective f hf).finrank_eq.symm

end EllipticRegularityFiniteKernel

open EllipticRegularityFiniteKernel in
theorem ellipticRangeKernelDecomposition_holds [Fact ContinuousExtensionProperties] [Fact InclusionProperties] [Fact KerFiniteRangeClosedOfEstimate] [Fact ApproximableIsClosedIdeal] : EllipticRangeKernelDecomposition := by
  intro S _ _ σ S' _ _ σ' P Ps hσ hσ' hP
  have hS := isCompl_range_ker_adjoint σ σ' hP hσ hσ'
  have finP := finiteDimensional_ker σ σ' hP.overdetermined_elliptic hσ
  have finPs := finiteDimensional_ker σ' σ hP.adjoint_overdetermined_elliptic hσ'
  have indEq : InnerProductScale.algebraicIndex P =
      (Module.finrank ℝ (LinearMap.ker P) : ℤ) - Module.finrank ℝ (LinearMap.ker Ps) := by
    unfold InnerProductScale.algebraicIndex
    rw [(Submodule.quotientEquivOfIsCompl _ _ hS).finrank_eq]
  have eK : ∀ k, LinearMap.ker Ps ≃ₗ[ℝ] Submodule.map (σ'.toCompletedLevel k) (LinearMap.ker Ps) := fun k =>
    Submodule.equivMapOfInjective _ (toCompletedLevel_injective σ' k) _
  refine ⟨⟨hP.overdetermined_elliptic.bounded_succ, fun k => ⟨⟨(finiteDimensional_ker_and_isClosed_range σ σ' hP.overdetermined_elliptic hσ k).1, (finiteDimensional_ker_and_isClosed_range σ σ' hP.overdetermined_elliptic hσ k).2, ?_⟩, ?_⟩,
    fun k x y h => exists_lift_of_continuousExtension_eq_inclusion σ σ' hP.overdetermined_elliptic k x y h⟩, finP, hS, indEq⟩
  · have := (eK k).finiteDimensional
    exact (Submodule.quotientEquivOfIsCompl _ _ (isCompl_range_continuousExtension_map_ker σ σ' hP hσ hσ' k)).symm.finiteDimensional
  · unfold index
    rw [indEq, finrank_ker_continuousExtension σ σ' hP.overdetermined_elliptic hσ hσ' k,
      (Submodule.quotientEquivOfIsCompl _ _ (isCompl_range_continuousExtension_map_ker σ σ' hP hσ hσ' k)).finrank_eq,
      ← (eK k).finrank_eq]

instance instFactEllipticRangeKernelDecomposition
    [Fact ContinuousExtensionProperties] [Fact InclusionProperties] [Fact KerFiniteRangeClosedOfEstimate] [Fact ApproximableIsClosedIdeal] : Fact EllipticRangeKernelDecomposition :=
  ⟨ellipticRangeKernelDecomposition_holds⟩

end MonopoleEquations
