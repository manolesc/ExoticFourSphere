import MonopoleEquations.ThickenedFiniteIndexSystems.EllipticRegularity
open scoped Topology RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace LinearizationBundleIndex
open InnerProductScale

variable {S S' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']

theorem exists_continuousLinearEquiv_completedLevel_of_isEquivalent (hE : ContinuousExtensionProperties) (σ τ : InnerProductScale S) (h : σ.IsEquivalent τ) (k : ℕ) :
    ∃ e : σ.CompletedLevel k ≃L[ℝ] τ.CompletedLevel k, (∀ u, e (σ.toCompletedLevel k u) = τ.toCompletedLevel k u) ∧ ∀ u, e.symm (τ.toCompletedLevel k u) = σ.toCompletedLevel k u := by
  obtain ⟨-, -, -, -, -, -, h1, hap, -, -, -, hcomp⟩ := hE S σ S τ k k
  obtain ⟨-, -, -, -, -, -, h1', hap', -, -, -, hcomp'⟩ := hE S τ S σ k k
  obtain ⟨c1, -, -⟩ := hcomp S σ k
  obtain ⟨c2, -, -⟩ := hcomp' S τ k
  have hb := (h k).1
  have hb' := (h k).2
  have e1 := (c1 LinearMap.id LinearMap.id hb hb').2
  have e2 := (c2 LinearMap.id LinearMap.id hb' hb).2
  have i1 : σ.continuousExtension σ k k LinearMap.id = 1 := h1
  have i2 : τ.continuousExtension τ k k LinearMap.id = 1 := h1'
  rw [LinearMap.id_comp, i1] at e1
  rw [LinearMap.id_comp, i2] at e2
  refine ⟨ContinuousLinearEquiv.equivOfInverse (σ.continuousExtension τ k k LinearMap.id) (τ.continuousExtension σ k k LinearMap.id)
    (fun x => by simpa using (congrArg (fun f => f x) e1).symm)
    (fun x => by simpa using (congrArg (fun f => f x) e2).symm), fun u => ?_, fun u => ?_⟩
  · simpa using hap LinearMap.id hb u
  · simpa using hap' LinearMap.id hb' u

theorem conj_continuousExtension_eq_continuousExtension (hE : ContinuousExtensionProperties) {σ τ : InnerProductScale S} {σ' τ' : InnerProductScale S'} {j k : ℕ} (e : σ.CompletedLevel j ≃L[ℝ] τ.CompletedLevel j)
    (e' : σ'.CompletedLevel k ≃L[ℝ] τ'.CompletedLevel k) (he : ∀ u, e.symm (τ.toCompletedLevel j u) = σ.toCompletedLevel j u)
    (he' : ∀ u, e' (σ'.toCompletedLevel k u) = τ'.toCompletedLevel k u) (P : S →ₗ[ℝ] S') (hP : σ.IsBoundedLinear σ' j k P) :
    conjugate e e' (σ.continuousExtension σ' j k P) = τ.continuousExtension τ' j k P := by
  obtain ⟨-, -, -, -, -, -, -, hap, -, -⟩ := hE S σ S' σ' j k
  obtain ⟨-, -, -, -, -, -, -, -, -, huniq, -⟩ := hE S τ S' τ' j k
  refine ((huniq P _ fun u => ?_).2).symm
  simp [conjugate, he, hap P hP, he']

theorem relativeSign_continuousExtension_eq_of_isEquivalent (hE : ContinuousExtensionProperties) (hR : RelativeSignCalculus) (hHA : HypoellipticLowerOrderPerturbation) (hHS : HypoellipticConsequences) (σ τ : InnerProductScale S)
    (σ' τ' : InnerProductScale S') (h1 : σ.IsEquivalent τ) (h2 : σ'.IsEquivalent τ') (hσ : σ.IsAdmissible) (hσ' : σ'.IsAdmissible)
    (T T' : S →ₗ[ℝ] S') (hT : HasEllipticRegularity σ σ' 1 T) (hT' : HasEllipticRegularity σ σ' 1 T') (hK : ∀ k, σ.IsBoundedLinear σ' k k (T' - T))
    (hb : Function.Bijective T) (hb' : Function.Bijective T') :
    relativeSign (τ.continuousExtension τ' (7 + 1) 7 T) (τ.continuousExtension τ' (7 + 1) 7 T') =
      relativeSign (σ.continuousExtension σ' (7 + 1) 7 T) (σ.continuousExtension σ' (7 + 1) 7 T') := by
  obtain ⟨e, -, he⟩ := exists_continuousLinearEquiv_completedLevel_of_isEquivalent hE σ τ h1 (7 + 1)
  obtain ⟨e', he', -⟩ := exists_continuousLinearEquiv_completedLevel_of_isEquivalent hE σ' τ' h2 7
  rw [← conj_continuousExtension_eq_continuousExtension hE e e' he he' T (hT.isBoundedLinear 7), ← conj_continuousExtension_eq_continuousExtension hE e e' he he' T' (hT'.isBoundedLinear 7)]
  obtain ⟨-, -, hR3⟩ := hR (σ.CompletedLevel (7 + 1)) (σ'.CompletedLevel 7)
  have inv : (σ.continuousExtension σ' (7 + 1) 7 T).IsInvertible := ((hHS S σ S' σ' 1 T hσ hσ' hT).2.2.2.1 7).2 hb
  have inv' : (σ.continuousExtension σ' (7 + 1) 7 T').IsInvertible :=
    ((hHS S σ S' σ' 1 T' hσ hσ' hT').2.2.2.1 7).2 hb'
  have cpt : IsFiniteRankLimit (σ.continuousExtension σ' (7 + 1) 7 T' - σ.continuousExtension σ' (7 + 1) 7 T) := by
    obtain ⟨-, -, hc⟩ := hHA S σ S' σ' 0 T (T' - T) hσ hσ' hT (fun k => hK (k + 0))
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hlin, -⟩ := hE S σ S' σ' (7 + 1) 7
    have := (hlin T' T (-1) (hT'.isBoundedLinear 7) (hT.isBoundedLinear 7)).2
    have hsub : T' + (-1 : ℝ) • T = T' - T := by rw [neg_one_smul, sub_eq_add_neg]
    rw [hsub] at this
    have h7 := hc 7
    rw [show 7 + (0 + 1) = 7 + 1 from rfl, this, neg_one_smul, ← sub_eq_add_neg] at h7
    exact h7
  exact (hR3 _ _ inv inv' cpt).2.1 (τ.CompletedLevel (7 + 1)) (τ'.CompletedLevel 7) e e'

end LinearizationBundleIndex
end MonopoleEquations
