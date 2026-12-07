import MonopoleEquations.BundlePairOrientation.ScaleCompletionExtension
open scoped Topology
noncomputable section
namespace MonopoleEquations
open InnerProductScale ScaleCompletionExtension

theorem orientationSignEqOneOfComplex_of_approximableIdeal [Fact OrientationSignExtension] [Fact ContinuousExtensionProperties] [Fact HypoellipticLowerOrderPerturbation] [Fact ApproximableIsClosedIdeal] [Fact OrientationActionSignCalculus]
    [Fact OrientationActionSignComplexAndScalar] : OrientationSignEqOneOfComplex := by
  intro S _ _ σ S' _ _ σ' P J a J' b k hP hJ hab hJJ hJJ' haJ hbJ'
  set M : S →ₗ[ℝ] S' := J'.toLinearMap ∘ₗ (J'.toLinearMap ∘ₗ P - P ∘ₗ J.toLinearMap) with hMdef
  set K : S →ₗ[ℝ] S' := (1/2 : ℝ) • M with hKdef
  have hcompM : ∀ j, σ.IsBoundedLinear σ' j j M := fun j => isBoundedLinear_comp (hJ.commutator_isOrderZero j) (hJ.right_isOrderZeroEquiv.1 j)
  have hKb : ∀ j, σ.IsBoundedLinear σ' j j K := fun j => isBoundedLinear_smul _ (hcompM j)
  obtain ⟨hyp', -, hcK⟩ := (Fact.out : HypoellipticLowerOrderPerturbation) S σ S' σ' 0 P K hP.isAdmissible_left hP.isAdmissible_right hP.hasEllipticRegularity (fun j => hKb j)
  set P' : S →ₗ[ℝ] S' := P + K with hP'def
  have hP'J : ∀ u, P' (J u) = J' (P' u) := by
    intro u
    simp only [hP'def, hKdef, hMdef, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.sub_apply, LinearEquiv.coe_coe, map_sub, map_add, map_smul, hJJ, hJJ', map_neg]
    module
  set E := σ.continuousExtension σ' (k + 1) k P with hEdef
  set E' := σ.continuousExtension σ' (k + 1) k P' with hE'def
  have hE' : E' = E + σ.continuousExtension σ' (k + 1) k K := by
    have := (continuousExtension_add_smul (hP.hasEllipticRegularity.isBoundedLinear k) (isBoundedLinear_of_le (hKb k) (Nat.le_succ k)) 1).2
    rw [one_smul, one_smul] at this
    exact this
  have hcK' : IsFiniteRankLimit (σ.continuousExtension σ' (k + 1) k K) := hcK k
  have hdiff : IsFiniteRankLimit (E' - E) := by rw [hE', add_sub_cancel_left]; exact hcK'
  set α := σ.equivExtension (k + 1) a
  set β := σ'.equivExtension k b
  have hcj : IsFiniteRankLimit (conjugate α β E - E) := (((Fact.out : OrientationSignExtension) S σ S' σ').2.2 P a b k hP hab).1
  have hcj' : IsFiniteRankLimit (conjugate α β E' - E') := isFiniteRankLimit_conjugate_sub_self_of_sub α β hcj hdiff
  have hFred : IsFiniteIndex E := (hP.hasEllipticRegularity.isFiniteIndex_and_index_eq k).1
  have hFred' : IsFiniteIndex E' := (hyp'.isFiniteIndex_and_index_eq k).1
  have hinv : orientationActionSign E' α β = orientationActionSign E α β :=
    (((Fact.out : OrientationActionSignCalculus) _ _ E hFred).2 α β hcj).1 E' hdiff
  show orientationActionSign E α β = 1
  rw [← hinv]
  have hb' : σ.IsBoundedLinear σ' (k + 1) k P' := hyp'.isBoundedLinear k
  set Jx := σ.equivExtension (k + 1) J
  set J'x := σ'.equivExtension k J'
  have eJ : ∀ u, Jx (σ.toCompletedLevel (k + 1) u) = σ.toCompletedLevel (k + 1) (J u) := equivExtension_toCompletedLevel (k + 1) hJ.left_isOrderZeroEquiv
  have eJ' : ∀ u, J'x (σ'.toCompletedLevel k u) = σ'.toCompletedLevel k (J' u) := equivExtension_toCompletedLevel k hJ.right_isOrderZeroEquiv
  have ea : ∀ u, α (σ.toCompletedLevel (k + 1) u) = σ.toCompletedLevel (k + 1) (a u) := equivExtension_toCompletedLevel (k + 1) hab.left_isOrderZeroEquiv
  have eb : ∀ u, β (σ'.toCompletedLevel k u) = σ'.toCompletedLevel k (b u) := equivExtension_toCompletedLevel k hab.right_isOrderZeroEquiv
  have eE' : ∀ u, E' (σ.toCompletedLevel (k + 1) u) = σ'.toCompletedLevel k (P' u) := continuousExtension_toCompletedLevel hb'
  refine ((Fact.out : OrientationActionSignComplexAndScalar) _ _ E' hFred' α β).1 hcj' (Jx : σ.CompletedLevel (k + 1) →L[ℝ] σ.CompletedLevel (k + 1))
    (J'x : σ'.CompletedLevel k →L[ℝ] σ'.CompletedLevel k) ?_ ?_ ?_ ?_ ?_
  · refine continuousLinearMap_ext_toCompletedLevel σ (k + 1) _ _ (fun u => ?_)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, eJ, hJJ, map_neg,
      ContinuousLinearMap.neg_apply, ContinuousLinearMap.one_apply]
  · refine continuousLinearMap_ext_toCompletedLevel σ' k _ _ (fun u => ?_)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, eJ', hJJ', map_neg,
      ContinuousLinearMap.neg_apply, ContinuousLinearMap.one_apply]
  · refine continuousLinearMap_ext_toCompletedLevel σ (k + 1) _ _ (fun u => ?_)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, eJ, eE', eJ', hP'J]
  · refine continuousLinearMap_ext_toCompletedLevel σ (k + 1) _ _ (fun u => ?_)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, eJ, ea, haJ]
  · refine continuousLinearMap_ext_toCompletedLevel σ' k _ _ (fun u => ?_)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, eJ', eb, hbJ']

instance instFactOrientationSignEqOneOfComplex
    [Fact OrientationSignExtension] [Fact ContinuousExtensionProperties] [Fact HypoellipticLowerOrderPerturbation] [Fact ApproximableIsClosedIdeal] [Fact OrientationActionSignCalculus]
    [Fact OrientationActionSignComplexAndScalar] : Fact OrientationSignEqOneOfComplex := ⟨orientationSignEqOneOfComplex_of_approximableIdeal⟩

end MonopoleEquations
