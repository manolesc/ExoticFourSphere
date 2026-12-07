import MonopoleEquations.ThickenedFiniteIndexSystems.FiniteIndexRelativeSign
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace RealStructureConjugation

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

instance instUniqueRealCoordinateSpaceZero : Unique (RealCoordinateSpace 0) where
  default := 0
  uniq := fun x => by ext i; exact i.elim0

theorem isFiniteRankLimit_conjugate (hC : ApproximableIsClosedIdeal) {E' F' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F'] (a : E ≃L[ℝ] E') (b : F ≃L[ℝ] F')
    (K : E →L[ℝ] F) (hK : IsFiniteRankLimit K) : IsFiniteRankLimit (conjugate a b K) :=
  (hC E' F F').2.2.2.2.1 _ _ ((hC E' E F).2.2.2.2.2.1 _ _ hK)

theorem isInvertible_conjugate {E' F' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F']
    [NormedSpace ℝ F'] (a : E ≃L[ℝ] E') (b : F ≃L[ℝ] F') (S : E →L[ℝ] F) (hS : S.IsInvertible) :
    (conjugate a b S).IsInvertible := by
  obtain ⟨E0, rfl⟩ := hS
  exact ⟨a.symm.trans (E0.trans b), by ext x; simp [conjugate]⟩

theorem relativeSign_conjugate_eq_one (hC : ApproximableIsClosedIdeal) (hR : RelativeSignCalculus) (hA : OrientationActionSignEqRelativeSign) (hI : IndexCalculus)
    (e : G ≃L[ℝ] F) (B : E →L[ℝ] G) (T₀ T : E →L[ℝ] F) (hT₀ : T₀ = (e : G →L[ℝ] F) ∘L B) (hF : IsFiniteIndex T₀)
    (hTT : IsFiniteRankLimit (T₀ - T)) (R : E →L[ℝ] F × RealCoordinateSpace 0) (hRi : R.IsInvertible)
    (hRc : IsFiniteRankLimit (T.prod (0 : E →L[ℝ] RealCoordinateSpace 0) - R)) (α : E ≃L[ℝ] E) (β : F ≃L[ℝ] F)
    (hc : IsFiniteRankLimit (conjugate α (e.trans (β.trans e.symm)) B - B))
    (hs : orientationActionSign B α (e.trans (β.trans e.symm)) = 1) :
    relativeSign R (conjugate α (β.prodCongr (.refl ℝ (RealCoordinateSpace 0))) R) = 1 := by
  let p : (F × RealCoordinateSpace 0) ≃L[ℝ] F := ContinuousLinearEquiv.prodUnique ℝ F (RealCoordinateSpace 0)
  let q : (F × RealCoordinateSpace 0) ≃L[ℝ] G := p.trans e.symm
  let S : E →L[ℝ] G := conjugate (.refl ℝ E) q R
  let β' : G ≃L[ℝ] G := e.trans (β.trans e.symm)
  have hSi : S.IsInvertible := isInvertible_conjugate _ _ _ hRi
  have hBe : B = (e.symm : F →L[ℝ] G) ∘L T₀ := by rw [hT₀]; ext x; simp
  have hFB : IsFiniteIndex B := by
    rw [hBe]
    exact ((hI E F T₀).2.2.2.2.1 G _ hF ((hI F G _).1 ⟨e.symm, rfl⟩).1).1
  have hSB : IsFiniteRankLimit (S - B) := by
    have h1 := isFiniteRankLimit_conjugate hC (.refl ℝ E) q _ hRc
    have h2 := isFiniteRankLimit_conjugate hC (.refl ℝ E) e.symm _ hTT
    have h3 := (hC E G G).2.2.1 (-1) _ ((hC E G G).2.1 _ _ h1 h2)
    convert h3 using 1
    rw [hBe]
    ext x
    simp [S, conjugate, q, p]
  have h1 := ((hA E G B hFB).2 α β' hc).2 S hSi hSB
  have hcS : IsFiniteRankLimit (conjugate α β' S - S) := by
    have h2 := isFiniteRankLimit_conjugate hC α β' _ hSB
    have h3 := (hC E G G).2.1 _ _ ((hC E G G).2.1 _ _ h2 hc) ((hC E G G).2.2.1 (-1) _ hSB)
    convert h3 using 1
    ext x
    simp [conjugate, β']
  have h4 := ((hR E G).2.2 S _ hSi (isInvertible_conjugate α β' S hSi) hcS).2.1 E (F × RealCoordinateSpace 0) (.refl ℝ E) q.symm
  have e1 : conjugate (.refl ℝ E) q.symm S = R := by
    ext1 x
    simp [S, conjugate]
  have e2 : conjugate (.refl ℝ E) q.symm (conjugate α β' S) = conjugate α (β.prodCongr (.refl ℝ (RealCoordinateSpace 0))) R := by
    ext1 x
    refine Prod.ext ?_ (Subsingleton.elim _ _)
    simp [S, conjugate, q, p, β']
  rw [e1, e2] at h4
  rw [h4, ← h1, hs]
end

end RealStructureConjugation
end MonopoleEquations
