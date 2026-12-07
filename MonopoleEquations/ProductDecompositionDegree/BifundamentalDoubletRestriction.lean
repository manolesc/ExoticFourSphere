import MonopoleEquations.ProductDecompositionDegree.InterpolationPathProperties
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentation
import MonopoleEquations.GaugeRepresentations.MatrixRepresentationCriterion
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace BifundamentalDoubletRepresentation

section
variable {r s s₁ s₂ : ℕ} {V V₁ V₂ : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂]

def restrictionCLM (σ : Fin s₁ → Fin s) : GaugeAmbientAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s₁ := LinearMap.toContinuousLinearMap
  { toFun := GaugeAmbientAlgebra.restrict σ
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

theorem restrictionCLM_apply (σ : Fin s₁ → Fin s) (g : GaugeAmbientAlgebra r s) : restrictionCLM σ g = GaugeAmbientAlgebra.restrict σ g := rfl

theorem restrict_toGaugeAlgebra (σ : Fin s₁ → Fin s) (ξ : InfinitesimalGaugeAlgebra r s) :
    GaugeAmbientAlgebra.restrict σ (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) = InfinitesimalGaugeAlgebra.toGaugeAlgebra (InfinitesimalGaugeAlgebra.restrict σ ξ) := rfl

theorem restrict_basisVector_inr {σ : Fin s₁ → Fin s} (hσ : Function.Injective σ) {b : Fin s} {b₁ : Fin s₁}
    (hb : σ b₁ = b) : InfinitesimalGaugeAlgebra.restrict (r := r) σ (InfinitesimalGaugeAlgebra.basisVector (.inr b)) = InfinitesimalGaugeAlgebra.basisVector (.inr b₁) := by
  ext α
  rcases α with p | c
  · simp [InfinitesimalGaugeAlgebra.restrict, InfinitesimalGaugeAlgebra.basisVector]
  · simp [InfinitesimalGaugeAlgebra.restrict, InfinitesimalGaugeAlgebra.basisVector, ← hb, hσ.eq_iff]

theorem restrict_basisVector_inr_of_notMem_range {σ : Fin s₁ → Fin s} {b : Fin s} (hb : b ∉ Set.range σ) :
    InfinitesimalGaugeAlgebra.restrict (r := r) σ (InfinitesimalGaugeAlgebra.basisVector (.inr b)) = 0 := by
  ext α
  rcases α with p | c
  · simp [InfinitesimalGaugeAlgebra.restrict, InfinitesimalGaugeAlgebra.basisVector]
  · have : σ c ≠ b := fun h => hb ⟨c, h⟩
    simp [InfinitesimalGaugeAlgebra.restrict, InfinitesimalGaugeAlgebra.basisVector, this]

theorem restrict_basisVector_inl (σ : Fin s₁ → Fin s) (p : Fin r × Fin 3) :
    InfinitesimalGaugeAlgebra.restrict σ (InfinitesimalGaugeAlgebra.basisVector (.inl p) : InfinitesimalGaugeAlgebra r s) = InfinitesimalGaugeAlgebra.basisVector (.inl p) := by
  ext α
  rcases α with q | c
  · simp [InfinitesimalGaugeAlgebra.restrict, InfinitesimalGaugeAlgebra.basisVector]
  · simp [InfinitesimalGaugeAlgebra.restrict, InfinitesimalGaugeAlgebra.basisVector]

theorem restrict_basisVector_sumMap {σ : Fin s₁ → Fin s} (hσ : Function.Injective σ) (α : GaugeAlgebraBasisIndex r s₁) :
    InfinitesimalGaugeAlgebra.restrict σ (InfinitesimalGaugeAlgebra.basisVector (Sum.map id σ α) : InfinitesimalGaugeAlgebra r s) = InfinitesimalGaugeAlgebra.basisVector α := by
  have hi : Function.Injective (Sum.map id σ : GaugeAlgebraBasisIndex r s₁ → GaugeAlgebraBasisIndex r s) :=
    Sum.map_injective.2 ⟨Function.injective_id, hσ⟩
  ext β
  simp [InfinitesimalGaugeAlgebra.restrict, InfinitesimalGaugeAlgebra.basisVector, hi.eq_iff]

theorem restrict_mulSingle {σ : Fin s₁ → Fin s} (hσ : Function.Injective σ) {b : Fin s} {b₁ : Fin s₁}
    (hb : σ b₁ = b) (z : ℂ) :
    GaugeAmbientAlgebra.restrict σ ((1, Pi.mulSingle b z) : GaugeAmbientAlgebra r s) = (1, Pi.mulSingle b₁ z) := by
  refine Prod.ext rfl (funext fun c => ?_)
  simp [GaugeAmbientAlgebra.restrict, Pi.mulSingle_apply, ← hb, hσ.eq_iff]

theorem infinitesimalAction_map_of_intertwines {P : QuaternionicRepresentation r s V} {P₁ : QuaternionicRepresentation r s₁ V₁} {σ : Fin s₁ → Fin s} {ι : V₁ →L[ℝ] V}
    (hP : P.IsQuaternionicUnitary) (hP₁ : P₁.IsQuaternionicUnitary) (h : ∀ g v, P.groupAction g (ι v) = ι (P₁.groupAction (GaugeAmbientAlgebra.restrict σ g) v))
    (ξ : InfinitesimalGaugeAlgebra r s) (v : V₁) : P.infinitesimalAction ξ (ι v) = ι (P₁.infinitesimalAction (InfinitesimalGaugeAlgebra.restrict σ ξ) v) := by
  have hd : HasFDerivAt P.groupAction (fderiv ℝ P.groupAction 1) (1 : GaugeAmbientAlgebra r s) :=
    ((hP.contDiff_groupAction.differentiable (by simp)) 1).hasFDerivAt
  have hd₁ : HasFDerivAt P₁.groupAction (fderiv ℝ P₁.groupAction 1) (restrictionCLM σ (1 : GaugeAmbientAlgebra r s)) :=
    ((hP₁.contDiff_groupAction.differentiable (by simp)) 1).hasFDerivAt
  have e1 : HasFDerivAt (fun g => (ContinuousLinearMap.apply ℝ V (ι v)) (P.groupAction g))
      ((ContinuousLinearMap.apply ℝ V (ι v)).comp (fderiv ℝ P.groupAction 1)) 1 :=
    (ContinuousLinearMap.apply ℝ V (ι v)).hasFDerivAt.comp 1 hd
  have e2 : HasFDerivAt (fun g => (ι.comp (ContinuousLinearMap.apply ℝ V₁ v)) (P₁.groupAction (restrictionCLM σ g)))
      ((ι.comp (ContinuousLinearMap.apply ℝ V₁ v)).comp ((fderiv ℝ P₁.groupAction 1).comp (restrictionCLM σ))) 1 :=
    (ι.comp (ContinuousLinearMap.apply ℝ V₁ v)).hasFDerivAt.comp 1 (hd₁.comp 1 (restrictionCLM σ).hasFDerivAt)
  have hfun : (fun g => (ContinuousLinearMap.apply ℝ V (ι v)) (P.groupAction g)) =
      fun g => (ι.comp (ContinuousLinearMap.apply ℝ V₁ v)) (P₁.groupAction (restrictionCLM σ g)) := by
    funext g; exact h g v
  rw [hfun] at e1
  have := congrArg (fun L => L (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ)) (e1.unique e2)
  simpa [QuaternionicRepresentation.infinitesimalAction, restrictionCLM_apply, restrict_toGaugeAlgebra] using this

theorem polarizedMomentMap_subrepresentation_inl {P : QuaternionicRepresentation r s V} {P₁ : QuaternionicRepresentation r s₁ V₁} {σ : Fin s₁ → Fin s} {ι : V₁ →L[ℝ] V}
    {ρ : V →L[ℝ] V₁} (hP : P.IsQuaternionicUnitary) (hP₁ : P₁.IsQuaternionicUnitary) (hs : IsSubrepresentation P₁ P σ ι ρ) (a : Fin 3) (v w : V₁)
    (p : Fin r × Fin 3) : P.polarizedMomentMap a (ι v) (ι w) (.inl p) = P₁.polarizedMomentMap a v w (.inl p) := by
  rw [QuaternionicRepresentation.polarizedMomentMap_apply, QuaternionicRepresentation.polarizedMomentMap_apply, infinitesimalAction_map_of_intertwines hP hP₁ hs.groupAction_incl, restrict_basisVector_inl, hs.quaternionMul_incl, hs.inner_incl_eq_inner_proj, hs.proj_incl]

theorem momentMap_subrepresentation_inl {P : QuaternionicRepresentation r s V} {P₁ : QuaternionicRepresentation r s₁ V₁} {σ : Fin s₁ → Fin s} {ι : V₁ →L[ℝ] V}
    {ρ : V →L[ℝ] V₁} (hP : P.IsQuaternionicUnitary) (hP₁ : P₁.IsQuaternionicUnitary) (hs : IsSubrepresentation P₁ P σ ι ρ) (v : V₁) (a : Fin 3)
    (p : Fin r × Fin 3) : P.momentMap (ι v) a (.inl p) = P₁.momentMap v a (.inl p) :=
  polarizedMomentMap_subrepresentation_inl hP hP₁ hs a v v p

theorem irreducible_of_isSubrepresentation {P : QuaternionicRepresentation r s V} {P₁ : QuaternionicRepresentation r s₁ V₁} {σ : Fin s₁ → Fin s} {ι : V₁ →L[ℝ] V}
    {ρ : V →L[ℝ] V₁} (hP : P.IsQuaternionicUnitary) (hP₁ : P₁.IsQuaternionicUnitary) (hs : IsSubrepresentation P₁ P σ ι ρ) {π₁ : V₁ →L[ℝ] V₁}
    (h : P₁.IsIrreducibleOn π₁) (N : Submodule ℝ V)
    (hN : ∀ v ∈ N, (ι ∘L π₁ ∘L ρ) v = v ∧ (∀ a, P.quaternionMul a v ∈ N) ∧ ∀ ξ, P.infinitesimalAction ξ v ∈ N) :
    N = ⊥ ∨ ∀ v, (ι ∘L π₁ ∘L ρ) v ∈ N := by
  have hinj : Function.Injective ι := fun x y hxy => by
    rw [← hs.proj_incl x, ← hs.proj_incl y, hxy]
  have H := h (N.comap (ι : V₁ →ₗ[ℝ] V)) (fun u hu => by
    obtain ⟨h1, h2, h3⟩ := hN (ι u) hu
    simp only [ContinuousLinearMap.comp_apply, hs.proj_incl] at h1
    refine ⟨hinj h1, fun a => ?_, fun ξ => ?_⟩
    · show ι (P₁.quaternionMul a u) ∈ N
      rw [← hs.quaternionMul_incl]; exact h2 a
    · show ι (P₁.infinitesimalAction ξ u) ∈ N
      rw [GaugeAlgebraCoordinates.eq_sum_smul_basisVector ξ]
      simp only [map_sum, map_smul, ContinuousLinearMap.coe_sum', Finset.sum_apply,
        ContinuousLinearMap.coe_smul', Pi.smul_apply]
      refine N.sum_mem fun α _ => N.smul_mem _ ?_
      rw [← restrict_basisVector_sumMap hs.injective_factorIndex α, ← infinitesimalAction_map_of_intertwines hP hP₁ hs.groupAction_incl]
      exact h3 _)
  rcases H with H | H
  · left
    rw [eq_bot_iff]
    intro v hv
    have hv' := (hN v hv).1
    have : π₁ (ρ v) ∈ N.comap (ι : V₁ →ₗ[ℝ] V) := by
      show ι (π₁ (ρ v)) ∈ N
      simpa using hv'.symm ▸ hv
    rw [H] at this
    have h0 : π₁ (ρ v) = 0 := this
    rw [Submodule.mem_bot, ← hv']
    simp [h0]
  · right
    intro v
    exact H (ρ v)

theorem polarizedMomentMap_eq_add_of_orthogonalProjection {P : QuaternionicRepresentation r s V} {π : V →L[ℝ] V} (idem : π * π = π)
    (symm : ∀ v w, ⟪π v, w⟫ = ⟪v, π w⟫) (hq : ∀ a, π * P.quaternionMul a = P.quaternionMul a * π)
    (hr : ∀ ξ, π * P.infinitesimalAction ξ = P.infinitesimalAction ξ * π) (a : Fin 3) (v w : V) :
    P.polarizedMomentMap a v w = P.polarizedMomentMap a (π v) (π w) + P.polarizedMomentMap a (v - π v) (w - π w) := by
  have hpp : ∀ x, π (π x) = π x := fun x => by
    simpa using congrArg (fun T : V →L[ℝ] V => T x) idem
  have cross : ∀ x y, P.polarizedMomentMap a (π x) (y - π y) = 0 := fun x y => by
    ext α
    rw [QuaternionicRepresentation.polarizedMomentMap_apply]
    have e1 : P.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector α) (π x) = π (P.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector α) x) := by
      simpa using (congrArg (fun T : V →L[ℝ] V => T x) (hr (InfinitesimalGaugeAlgebra.basisVector α))).symm
    have e2 : P.quaternionMul (imaginaryUnits a) (π (P.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector α) x)) = π (P.quaternionMul (imaginaryUnits a) (P.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector α) x)) := by
      simpa using (congrArg (fun T : V →L[ℝ] V => T (P.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector α) x)) (hq (imaginaryUnits a))).symm
    rw [e1, e2, symm, map_sub, hpp, sub_self, inner_zero_right]
    simp
  have cross' : ∀ x y, P.polarizedMomentMap a (x - π x) (π y) = 0 := fun x y => by
    ext α
    rw [QuaternionicRepresentation.polarizedMomentMap_apply, ← symm]
    have e1 : π (P.quaternionMul (imaginaryUnits a) (P.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector α) (x - π x))) = P.quaternionMul (imaginaryUnits a) (P.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector α) (π (x - π x))) := by
      have := congrArg (fun T : V →L[ℝ] V => T (x - π x)) ((congrArg (· * P.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector α)) (hq (imaginaryUnits a))).trans
        (by rw [mul_assoc, hr, ← mul_assoc]))
      simpa [mul_assoc] using this
    rw [e1, map_sub, hpp, sub_self, map_zero, map_zero, inner_zero_left]
    simp
  have key : P.polarizedMomentMap a (π v + (v - π v)) (π w + (w - π w)) =
      P.polarizedMomentMap a (π v) (π w) + P.polarizedMomentMap a (v - π v) (w - π w) := by
    simp only [map_add, ContinuousLinearMap.add_apply, cross, cross']; abel
  rw [show π v + (v - π v) = v by abel, show π w + (w - π w) = w by abel] at key
  exact key

end
end BifundamentalDoubletRepresentation
end MonopoleEquations
