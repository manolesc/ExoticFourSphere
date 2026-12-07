import MonopoleEquations.ThickenedFiniteIndexSystems.EllipticRegularityKernelCokernel
import MonopoleEquations.ThickenedFiniteIndexSystems.EllipticRegularityEquivalentScales
open scoped Topology RealInnerProductSpace
open Filter
noncomputable section
namespace MonopoleEquations
namespace NormScaleEllipticRegularity
open InnerProductScale

variable {S S' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']

theorem isBoundedLinear_id (he : ContinuousExtensionProperties) (σ : InnerProductScale S) {j k : ℕ} (h : k ≤ j) : σ.IsBoundedLinear σ j k LinearMap.id :=
  ⟨1, fun u => by simpa using levelNorm_mono he σ h u⟩

theorem hasEllipticRegularity_of_isEquivalent (he : ContinuousExtensionProperties) (hia : IndexCalculus) {σ τ : InnerProductScale S} {σ' τ' : InnerProductScale S'} (hE : σ.IsEquivalent τ)
    (hE' : σ'.IsEquivalent τ') {d : ℕ} {P : S →ₗ[ℝ] S'} (h : HasEllipticRegularity σ σ' d P) : HasEllipticRegularity τ τ' d P := by
  choose e he1 using fun k => exists_continuousLinearEquiv_of_isEquivalent he hE k
  choose e' he2 using fun k => exists_continuousLinearEquiv_of_isEquivalent he hE' k
  have hc : ∀ k, τ.IsBoundedLinear τ' (k + d) k P ∧ τ.continuousExtension τ' (k + d) k P = (e' k : σ'.CompletedLevel k →L[ℝ] τ'.CompletedLevel k) ∘L
      (σ.continuousExtension σ' (k + d) k P ∘L ((e (k + d)).symm : τ.CompletedLevel (k + d) →L[ℝ] σ.CompletedLevel (k + d))) :=
    fun k => isBoundedLinear_and_continuousExtension_eq_comp he (e (k + d)) (he1 _) (e' k) (he2 k) (h.isBoundedLinear k)
  have hincl' : ∀ k, τ'.inclusion (k + 1) k = (e' k : σ'.CompletedLevel k →L[ℝ] τ'.CompletedLevel k) ∘L
      (σ'.inclusion (k + 1) k ∘L ((e' (k + 1)).symm : τ'.CompletedLevel (k + 1) →L[ℝ] σ'.CompletedLevel (k + 1))) :=
    fun k => (isBoundedLinear_and_continuousExtension_eq_comp he (e' (k + 1)) (he2 _) (e' k) (he2 k) (isBoundedLinear_id he σ' (Nat.le_succ k))).2
  have hincl : ∀ k, τ.inclusion (k + 1 + d) (k + d) = (e (k + d) : σ.CompletedLevel (k + d) →L[ℝ] τ.CompletedLevel (k + d)) ∘L
      (σ.inclusion (k + 1 + d) (k + d) ∘L ((e (k + 1 + d)).symm : τ.CompletedLevel (k + 1 + d) →L[ℝ] σ.CompletedLevel (k + 1 + d))) :=
    fun k => (isBoundedLinear_and_continuousExtension_eq_comp he (e (k + 1 + d)) (he1 _) (e (k + d)) (he1 _) (isBoundedLinear_id he σ (by omega))).2
  refine ⟨fun k => (hc k).1, fun k => ?_, fun k x y hxy => ?_⟩
  · rw [(hc k).2]
    have hF := h.isFiniteIndex_and_index_eq k
    have hs := (hia (τ.CompletedLevel (k + d)) (σ.CompletedLevel (k + d))
      ((e (k + d)).symm : τ.CompletedLevel (k + d) →L[ℝ] σ.CompletedLevel (k + d))).1 ContinuousLinearMap.isInvertible_equiv
    have h1 := (hia (τ.CompletedLevel (k + d)) (σ.CompletedLevel (k + d))
      ((e (k + d)).symm : τ.CompletedLevel (k + d) →L[ℝ] σ.CompletedLevel (k + d))).2.2.2.2.1 (σ'.CompletedLevel k)
      (σ.continuousExtension σ' (k + d) k P) hs.1 hF.1
    have hs' := (hia (σ'.CompletedLevel k) (τ'.CompletedLevel k) (e' k : σ'.CompletedLevel k →L[ℝ] τ'.CompletedLevel k)).1
      ContinuousLinearMap.isInvertible_equiv
    have h2 := (hia (τ.CompletedLevel (k + d)) (σ'.CompletedLevel k)
      (σ.continuousExtension σ' (k + d) k P ∘L ((e (k + d)).symm : τ.CompletedLevel (k + d) →L[ℝ] σ.CompletedLevel (k + d)))).2.2.2.2.1
      (τ'.CompletedLevel k) (e' k : σ'.CompletedLevel k →L[ℝ] τ'.CompletedLevel k) h1.1 hs'.1
    exact ⟨h2.1, by rw [h2.2, h1.2, hs.2, hs'.2, hF.2]; ring⟩
  · rw [(hc k).2, hincl' k] at hxy
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at hxy
    obtain ⟨z0, hz0⟩ := h.exists_inclusion_eq_of_extension_eq_inclusion k _ _ ((e' k).injective hxy)
    refine ⟨e (k + 1 + d) z0, ?_⟩
    rw [hincl k]
    simp [hz0]

end NormScaleEllipticRegularity

open NormScaleEllipticRegularity in
theorem hypoellipticConsequences_holds [Fact ContinuousExtensionProperties] [Fact InclusionProperties] [Fact IndexCalculus] : HypoellipticConsequences := by
  intro S _ _ σ S' _ _ σ' d P hσ hσ' h
  have he : ContinuousExtensionProperties := Fact.out
  have hi : InclusionProperties := Fact.out
  have hia : IndexCalculus := Fact.out
  exact ⟨fun k x f hx => exists_toCompletedLevel_eq_of_continuousExtension_eq he hi hσ hσ' h k x f hx, finiteDimensional_ker he h, finiteDimensional_quotient_range he hi hσ hσ' h,
    isInvertible_continuousExtension_iff he hi hσ hσ' h, surjective_continuousExtension_iff he hi hσ hσ' h, injective_continuousExtension_iff he hi hσ hσ' h,
    fun τ τ' hE hE' => ⟨isAdmissible_of_isEquivalent hE hσ, isAdmissible_of_isEquivalent hE' hσ', hasEllipticRegularity_of_isEquivalent he hia hE hE' h⟩⟩

instance instFactHypoellipticConsequences [Fact ContinuousExtensionProperties] [Fact InclusionProperties] [Fact IndexCalculus] :
    Fact HypoellipticConsequences := ⟨hypoellipticConsequences_holds⟩

end MonopoleEquations
