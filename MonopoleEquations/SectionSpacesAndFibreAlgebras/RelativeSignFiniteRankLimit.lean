import MonopoleEquations.ThickenedFiniteIndexSystems.FiniteIndexRelativeSign
open scoped Topology
noncomputable section
namespace MonopoleEquations
namespace RealizationDegreeSign

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

def uniqueRealCoordinateSpaceZero : Unique (RealCoordinateSpace 0) where
  default := 0
  uniq := fun x => by ext i; exact i.elim0

attribute [local instance] uniqueRealCoordinateSpaceZero

def prodZeroSpaceEquiv (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] : F ≃L[ℝ] F × RealCoordinateSpace 0 :=
  (ContinuousLinearEquiv.prodUnique ℝ F (RealCoordinateSpace 0)).symm

theorem relativeSign_eq_one_or_neg_one (S T : E →L[ℝ] F) : relativeSign S T = 1 ∨ relativeSign S T = -1 := by
  unfold relativeSign compactPerturbationSign; split_ifs <;> simp

theorem isInvertible_conjugate {E' F' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F']
    [NormedSpace ℝ F'] (a : E ≃L[ℝ] E') (b : F ≃L[ℝ] F') (S : E →L[ℝ] F) (hS : S.IsInvertible) :
    (conjugate a b S).IsInvertible := by
  obtain ⟨E0, rfl⟩ := hS
  exact ⟨a.symm.trans (E0.trans b), by ext x; simp [conjugate]⟩

theorem prod_zero_eq_conjugate (e : G ≃L[ℝ] F) (En : E →L[ℝ] G) :
    ((e : G →L[ℝ] F) ∘L En).prod (0 : E →L[ℝ] RealCoordinateSpace 0) = conjugate (.refl ℝ E) (e.trans (prodZeroSpaceEquiv F)) En := by
  refine ContinuousLinearMap.ext fun x => Prod.ext ?_ ?_
  · simp [conjugate, prodZeroSpaceEquiv]
  · exact Subsingleton.elim _ _

theorem isInvertible_comp_iff (e : G ≃L[ℝ] F) (En : E →L[ℝ] G) :
    ((e : G →L[ℝ] F) ∘L En).IsInvertible ↔ En.IsInvertible := by
  constructor
  · rintro ⟨F0, hF0⟩
    refine ⟨F0.trans e.symm, ?_⟩
    ext x
    have := congrArg (fun T : E →L[ℝ] F => T x) hF0
    simp only [ContinuousLinearEquiv.coe_coe] at this
    simp [this]
  · rintro ⟨E0, rfl⟩
    exact ⟨E0.trans e, by ext x; simp⟩

theorem isFiniteRankLimit_zero (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : IsFiniteRankLimit (0 : E →L[ℝ] F) := by
  apply subset_closure
  show FiniteDimensional ℝ (LinearMap.range ((0 : E →L[ℝ] F) : E →ₗ[ℝ] F))
  rw [ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero]
  infer_instance

theorem isFiniteRankLimit_sub [Fact ApproximableIsClosedIdeal] (K K' : E →L[ℝ] F) (h : IsFiniteRankLimit K) (h' : IsFiniteRankLimit K') : IsFiniteRankLimit (K' - K) := by
  have hI := (Fact.out : ApproximableIsClosedIdeal) E F E
  have := hI.2.1 _ _ h' (hI.2.2.1 (-1) _ h)
  rwa [neg_one_smul, ← sub_eq_add_neg] at this

theorem isFiniteRankLimit_zero_realCoordinateSpace [Fact ApproximableIsClosedIdeal] : IsFiniteRankLimit (0 : E →L[ℝ] RealCoordinateSpace 0) := by
  have h := (Fact.out : ApproximableIsClosedIdeal) E (RealCoordinateSpace 0) E
  exact h.1 0 (h.2.2.2.2.2.2.2.2 0 (Or.inr inferInstance))

theorem relativeSign_mul_relativeSign_prod_zero [Fact ApproximableIsClosedIdeal] [Fact RelativeSignCalculus] (R : E →L[ℝ] F × RealCoordinateSpace 0) (e : G ≃L[ℝ] F)
    (En En' : E →L[ℝ] G) (hR : R.IsInvertible) (hE : En.IsInvertible) (hE' : En'.IsInvertible)
    (hC : IsFiniteRankLimit (((e : G →L[ℝ] F) ∘L En).prod (0 : E →L[ℝ] RealCoordinateSpace 0) - R))
    (hC' : IsFiniteRankLimit ((e : G →L[ℝ] F) ∘L En' - (e : G →L[ℝ] F) ∘L En)) :
    relativeSign R (((e : G →L[ℝ] F) ∘L En).prod (0 : E →L[ℝ] RealCoordinateSpace 0)) *
      relativeSign R (((e : G →L[ℝ] F) ∘L En').prod (0 : E →L[ℝ] RealCoordinateSpace 0)) = relativeSign En En' := by
  have hI := (Fact.out : ApproximableIsClosedIdeal)
  have hRs := (Fact.out : RelativeSignCalculus)
  set b := e.trans (prodZeroSpaceEquiv F)
  have hAp := prod_zero_eq_conjugate e En
  have hAp' := prod_zero_eq_conjugate e En'
  have hEE : IsFiniteRankLimit (En' - En) := by
    have h5 := (hI E F G).2.2.2.2.1 _ (e.symm : F →L[ℝ] G) hC'
    have : (e.symm : F →L[ℝ] G) ∘L ((e : G →L[ℝ] F) ∘L En' - (e : G →L[ℝ] F) ∘L En) = En' - En := by
      ext x; simp
    rwa [this] at h5
  have hdiff : IsFiniteRankLimit (((e : G →L[ℝ] F) ∘L En').prod (0 : E →L[ℝ] RealCoordinateSpace 0) -
      ((e : G →L[ℝ] F) ∘L En).prod (0 : E →L[ℝ] RealCoordinateSpace 0)) := by
    have h7 := (hI E F (RealCoordinateSpace 0)).2.2.2.2.2.2.1 _ _ hC' (isFiniteRankLimit_zero_realCoordinateSpace (E := E))
    have : ((e : G →L[ℝ] F) ∘L En').prod (0 : E →L[ℝ] RealCoordinateSpace 0) -
        ((e : G →L[ℝ] F) ∘L En).prod (0 : E →L[ℝ] RealCoordinateSpace 0) =
        ((e : G →L[ℝ] F) ∘L En' - (e : G →L[ℝ] F) ∘L En).prod (0 : E →L[ℝ] RealCoordinateSpace 0) := by
      ext x <;> simp
    rwa [this]
  have hCR : IsFiniteRankLimit (R - ((e : G →L[ℝ] F) ∘L En).prod (0 : E →L[ℝ] RealCoordinateSpace 0)) := by
    have h3 := (hI E (F × RealCoordinateSpace 0) E).2.2.1 (-1) _ hC
    have : (-1 : ℝ) • (((e : G →L[ℝ] F) ∘L En).prod (0 : E →L[ℝ] RealCoordinateSpace 0) - R) =
        R - ((e : G →L[ℝ] F) ∘L En).prod (0 : E →L[ℝ] RealCoordinateSpace 0) := by
      rw [neg_one_smul, neg_sub]
    rwa [this] at h3
  have hApI : (((e : G →L[ℝ] F) ∘L En).prod (0 : E →L[ℝ] RealCoordinateSpace 0)).IsInvertible := by
    rw [hAp]; exact isInvertible_conjugate _ _ _ hE
  have hApI' : (((e : G →L[ℝ] F) ∘L En').prod (0 : E →L[ℝ] RealCoordinateSpace 0)).IsInvertible := by
    rw [hAp']; exact isInvertible_conjugate _ _ _ hE'
  obtain ⟨hc1, hc2⟩ := (hRs E (F × RealCoordinateSpace 0)).2.1 _ _ _ hApI hR hApI' hCR hdiff
  rw [hc2, ← hc1, hAp, hAp']
  exact ((hRs E G).2.2 En En' hE hE' hEE).2.1 E (F × RealCoordinateSpace 0) (.refl ℝ E) b
end
end RealizationDegreeSign
end MonopoleEquations
