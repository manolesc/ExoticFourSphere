import MonopoleEquations.ThickenedFiniteIndexSystems.FiniteIndexRelativeSign
open scoped Topology
noncomputable section
namespace MonopoleEquations
namespace TrivialThickeningValidity

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

theorem isFiniteRank_zero : IsFiniteRank (0 : E →L[ℝ] F) := by
  unfold IsFiniteRank
  have : (0 : E →L[ℝ] F).range = ⊥ := by
    ext y; simp [eq_comm]
  rw [this]; infer_instance

theorem isFiniteRankLimit_zero : IsFiniteRankLimit (0 : E →L[ℝ] F) := subset_closure isFiniteRank_zero

theorem isFiniteRankLimit_of_isFiniteRank (hC : ApproximableIsClosedIdeal) {K : E →L[ℝ] F} (h : IsFiniteRank K) : IsFiniteRankLimit K := (hC E F F).1 K h

theorem isFiniteRankLimit_add (hC : ApproximableIsClosedIdeal) {K K' : E →L[ℝ] F} (h : IsFiniteRankLimit K) (h' : IsFiniteRankLimit K') : IsFiniteRankLimit (K + K') :=
  (hC E F F).2.1 K K' h h'

theorem isFiniteRankLimit_smul (hC : ApproximableIsClosedIdeal) (c : ℝ) {K : E →L[ℝ] F} (h : IsFiniteRankLimit K) : IsFiniteRankLimit (c • K) :=
  (hC E F F).2.2.1 c K h

theorem isFiniteRankLimit_neg (hC : ApproximableIsClosedIdeal) {K : E →L[ℝ] F} (h : IsFiniteRankLimit K) : IsFiniteRankLimit (-K) := by
  have := isFiniteRankLimit_smul hC (-1) h; rwa [neg_one_smul] at this

theorem isFiniteRankLimit_clm_comp (hC : ApproximableIsClosedIdeal) {K : E →L[ℝ] F} (S : F →L[ℝ] G) (h : IsFiniteRankLimit K) : IsFiniteRankLimit (S ∘L K) :=
  (hC E F G).2.2.2.2.1 K S h

theorem isFiniteRankLimit_comp_clm (hC : ApproximableIsClosedIdeal) {K : F →L[ℝ] G} (S : E →L[ℝ] F) (h : IsFiniteRankLimit K) : IsFiniteRankLimit (K ∘L S) :=
  (hC E F G).2.2.2.2.2.1 K S h

theorem isFiniteRankLimit_prod (hC : ApproximableIsClosedIdeal) {K : E →L[ℝ] F} {K' : E →L[ℝ] G} (h : IsFiniteRankLimit K) (h' : IsFiniteRankLimit K') :
    IsFiniteRankLimit (K.prod K') := (hC E F G).2.2.2.2.2.2.1 K K' h h'

theorem isCompactOperator_of_isFiniteRankLimit (hC : ApproximableIsClosedIdeal) {K : E →L[ℝ] F} (h : IsFiniteRankLimit K) : IsCompactOperator K :=
  (hC E F F).2.2.2.2.2.2.2.1 K h

theorem isFiniteRankLimit_of_finiteDimensional_domain (hC : ApproximableIsClosedIdeal) [FiniteDimensional ℝ E] (K : E →L[ℝ] F) : IsFiniteRankLimit K :=
  isFiniteRankLimit_of_isFiniteRank hC ((hC E F F).2.2.2.2.2.2.2.2 K (Or.inl inferInstance))

theorem isFiniteRankLimit_of_finiteDimensional_codomain (hC : ApproximableIsClosedIdeal) [FiniteDimensional ℝ F] (K : E →L[ℝ] F) : IsFiniteRankLimit K :=
  isFiniteRankLimit_of_isFiniteRank hC ((hC E F F).2.2.2.2.2.2.2.2 K (Or.inr inferInstance))

theorem isFiniteRankLimit_sum (hC : ApproximableIsClosedIdeal) {ι : Type} (s : Finset ι) (K : ι → E →L[ℝ] F)
    (h : ∀ i ∈ s, IsFiniteRankLimit (K i)) : IsFiniteRankLimit (∑ i ∈ s, K i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isFiniteRankLimit_zero : IsFiniteRankLimit (0 : E →L[ℝ] F))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isFiniteRankLimit_add hC (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end

theorem eq_zero_of_realCoordinateSpace_zero (m : RealCoordinateSpace 0) : m = 0 := by
  ext i; exact Fin.elim0 i

def prodRealCoordinateZeroEquiv (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] : (F × RealCoordinateSpace 0) ≃L[ℝ] F :=
  ContinuousLinearEquiv.equivOfInverse (ContinuousLinearMap.fst ℝ F (RealCoordinateSpace 0))
    (ContinuousLinearMap.inl ℝ F (RealCoordinateSpace 0)) (fun p => by
      obtain ⟨a, b⟩ := p; simp [eq_zero_of_realCoordinateSpace_zero b]) (fun y => by simp)

@[simp] theorem prodRealCoordinateZeroEquiv_apply (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (p : F × RealCoordinateSpace 0) :
    prodRealCoordinateZeroEquiv F p = p.1 := rfl

@[simp] theorem prodRealCoordinateZeroEquiv_symm_apply (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (y : F) :
    (prodRealCoordinateZeroEquiv F).symm y = (y, 0) := rfl

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem isFiniteIndex_comp_fst_and_index_eq (hI : IndexCalculus) {T : E →L[ℝ] F} (hT : IsFiniteIndex T) (N : ℕ) :
    IsFiniteIndex (T ∘L ContinuousLinearMap.fst ℝ E (RealCoordinateSpace N)) ∧
      index (T ∘L ContinuousLinearMap.fst ℝ E (RealCoordinateSpace N)) = index T + N := by
  have h1 := (hI E F T).2.2.2.1 hT N 0
  have hφ := (hI (F × RealCoordinateSpace 0) F (prodRealCoordinateZeroEquiv F : (F × RealCoordinateSpace 0) →L[ℝ] F)).1 ContinuousLinearMap.isInvertible_equiv
  have h2 := (hI (E × RealCoordinateSpace N) (F × RealCoordinateSpace 0) (stabilization T N 0)).2.2.2.2.1 F (prodRealCoordinateZeroEquiv F : (F × RealCoordinateSpace 0) →L[ℝ] F) h1.1 hφ.1
  have e : (prodRealCoordinateZeroEquiv F : (F × RealCoordinateSpace 0) →L[ℝ] F) ∘L stabilization T N 0 = T ∘L ContinuousLinearMap.fst ℝ E (RealCoordinateSpace N) := by
    ext p <;> simp [stabilization]
  rw [e] at h2
  refine ⟨h2.1, ?_⟩
  rw [h2.2, hφ.2, h1.2]; push_cast; ring

theorem isFiniteIndex_add_and_index_eq (hC : ApproximableIsClosedIdeal) (hS : IndexStability) {T : E →L[ℝ] F} (hT : IsFiniteIndex T) {K : E →L[ℝ] F}
    (hK : IsFiniteRankLimit K) : IsFiniteIndex (T + K) ∧ index (T + K) = index T :=
  (hS E F T hT).2.1 K (isCompactOperator_of_isFiniteRankLimit hC hK)

end
end TrivialThickeningValidity
end MonopoleEquations
