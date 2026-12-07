import MonopoleEquations.ThickenedFiniteIndexSystems.FinrankKerEqFinrankCoker
noncomputable section
namespace MonopoleEquations
namespace FiniteIndexStability
open Module ContinuousLinearMap

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

theorem isFiniteRank_comp_left (S : F →L[ℝ] G) (K : E →L[ℝ] F) (hK : IsFiniteRank K) : IsFiniteRank (S ∘L K) := by
  unfold IsFiniteRank at *
  show FiniteDimensional ℝ (LinearMap.range ((S : F →ₗ[ℝ] G) ∘ₗ (K : E →ₗ[ℝ] F)))
  rw [LinearMap.range_comp]
  infer_instance

theorem isFiniteRank_comp_right (K : F →L[ℝ] G) (S : E →L[ℝ] F) (hK : IsFiniteRank K) : IsFiniteRank (K ∘L S) := by
  unfold IsFiniteRank at *
  show FiniteDimensional ℝ (LinearMap.range ((K : F →ₗ[ℝ] G) ∘ₗ (S : E →ₗ[ℝ] F)))
  exact Submodule.finiteDimensional_of_le (LinearMap.range_comp_le_range _ _)

theorem isCompactOperator_of_isFiniteRank (hC : ApproximableIsClosedIdeal) (K : E →L[ℝ] F) (hK : IsFiniteRank K) :
    IsCompactOperator K :=
  (hC E F F).2.2.2.2.2.2.2.1 K ((hC E F F).1 K hK)

theorem isFiniteIndex_one_sub_and_index_eq_zero (hC : ApproximableIsClosedIdeal) (hP : FiniteIndexParametrixCriterion) (K : E →L[ℝ] E) (hK : IsFiniteRank K) :
    IsFiniteIndex (1 - K) ∧ index (1 - K) = 0 := by
  have hfr : IsFiniteIndex (1 - K) := by
    have h1 : ((1 : E →L[ℝ] E) ∘L (1 - K) - 1 : E →L[ℝ] E) = -K := by
      ext x; simp
    have h2 : ((1 - K) ∘L (1 : E →L[ℝ] E) - 1 : E →L[ℝ] E) = -K := by
      ext x; simp
    have hc : IsCompactOperator (-K) := (isCompactOperator_of_isFiniteRank hC K hK).neg
    exact (hP E E (1 - K)).2 1 1 (h1 ▸ hc) (h2 ▸ hc)
  refine ⟨hfr, ?_⟩
  have : FiniteDimensional ℝ (LinearMap.range (K : E →ₗ[ℝ] E)) := hK
  have : FiniteDimensional ℝ (E ⧸ LinearMap.range ((1 - K : E →L[ℝ] E) : E →ₗ[ℝ] E)) := hfr.finiteDimensional_cokernel
  have := finrank_ker_eq_finrank_coker_of_eq_sub ((1 - K : E →L[ℝ] E) : E →ₗ[ℝ] E) (K : E →ₗ[ℝ] E)
    (fun x => by simp)
  unfold index
  rw [this]; simp

theorem isFiniteIndex_sub_and_index_eq_zero_of_isInvertible (hC : ApproximableIsClosedIdeal) (hP : FiniteIndexParametrixCriterion) (hI : IndexCalculus) (L K : E →L[ℝ] F)
    (hL : L.IsInvertible) (hK : IsFiniteRank K) : IsFiniteIndex (L - K) ∧ index (L - K) = 0 := by
  obtain ⟨e, rfl⟩ := hL
  have hK' : IsFiniteRank ((e.symm : F →L[ℝ] E) ∘L K) := isFiniteRank_comp_left _ _ hK
  obtain ⟨h1, h2⟩ := isFiniteIndex_one_sub_and_index_eq_zero hC hP _ hK'
  obtain ⟨h3, h4⟩ := (hI E F (e : E →L[ℝ] F)).1 ⟨e, rfl⟩
  obtain ⟨h5, h6⟩ := (hI E E (1 - (e.symm : F →L[ℝ] E) ∘L K)).2.2.2.2.1 F (e : E →L[ℝ] F) h1 h3
  have heq : (e : E →L[ℝ] F) ∘L (1 - (e.symm : F →L[ℝ] E) ∘L K) = (e : E →L[ℝ] F) - K := by
    ext x; simp
  rw [heq] at h5 h6
  exact ⟨h5, by rw [h6, h2, h4]; rfl⟩

theorem isFiniteIndex_of_isFiniteIndex_stabilization (hC : ApproximableIsClosedIdeal) (hP : FiniteIndexParametrixCriterion) (S : E →L[ℝ] F) (m n : ℕ)
    (h : IsFiniteIndex (stabilization S m n)) : IsFiniteIndex S := by
  obtain ⟨P, hP1, hfinRank, -⟩ := (hP (E × RealCoordinateSpace m) (F × RealCoordinateSpace n) (stabilization S m n)).1 h
  let P' : F →L[ℝ] E := (ContinuousLinearMap.fst ℝ E (RealCoordinateSpace m)) ∘L P ∘L
    (ContinuousLinearMap.inl ℝ F (RealCoordinateSpace n))
  have e1 : P' ∘L S - 1 = (ContinuousLinearMap.fst ℝ E (RealCoordinateSpace m)) ∘L
      (P ∘L stabilization S m n - 1) ∘L (ContinuousLinearMap.inl ℝ E (RealCoordinateSpace m)) := by
    ext x; simp [P', stabilization]
  have e2 : S ∘L P' - 1 = (ContinuousLinearMap.fst ℝ F (RealCoordinateSpace n)) ∘L
      (stabilization S m n ∘L P - 1) ∘L (ContinuousLinearMap.inl ℝ F (RealCoordinateSpace n)) := by
    ext x; simp [P', stabilization]
  have c1 : IsCompactOperator (P' ∘L S - 1 : E →L[ℝ] E) := by
    rw [e1]
    exact isCompactOperator_of_isFiniteRank hC _ (isFiniteRank_comp_left _ _ (isFiniteRank_comp_right _ _ hP1))
  have c2 : IsCompactOperator (S ∘L P' - 1 : F →L[ℝ] F) := by
    rw [e2]
    exact isCompactOperator_of_isFiniteRank hC _ (isFiniteRank_comp_left _ _ (isFiniteRank_comp_right _ _ hfinRank))
  exact (hP E F S).2 P' P' c1 c2

end FiniteIndexStability
end MonopoleEquations
