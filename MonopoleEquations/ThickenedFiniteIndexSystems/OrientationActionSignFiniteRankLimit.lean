import Mathlib
import MonopoleEquations.ThickenedFiniteIndexSystems.FiniteIndexRelativeSign
open scoped Topology
noncomputable section
namespace MonopoleEquations
namespace OrientationActionSignAlgebra

variable {E F G H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

theorem isFiniteRank_zero : IsFiniteRank (0 : E →L[ℝ] F) := by
  have : (0 : E →L[ℝ] F).range ≤ ⊥ := by
    rintro _ ⟨x, rfl⟩
    simp
  exact Submodule.finiteDimensional_of_le this

theorem isFiniteRankLimit_zero (hC : ApproximableIsClosedIdeal) : IsFiniteRankLimit (0 : E →L[ℝ] F) := (hC E F F).1 _ isFiniteRank_zero

theorem isFiniteRankLimit_add (hC : ApproximableIsClosedIdeal) {K K' : E →L[ℝ] F} (h : IsFiniteRankLimit K) (h' : IsFiniteRankLimit K') : IsFiniteRankLimit (K + K') :=
  (hC E F F).2.1 K K' h h'

theorem isFiniteRankLimit_neg (hC : ApproximableIsClosedIdeal) {K : E →L[ℝ] F} (h : IsFiniteRankLimit K) : IsFiniteRankLimit (-K) := by
  have := (hC E F F).2.2.1 (-1) K h
  simpa using this

theorem isFiniteRankLimit_sub (hC : ApproximableIsClosedIdeal) {K K' : E →L[ℝ] F} (h : IsFiniteRankLimit K) (h' : IsFiniteRankLimit K') : IsFiniteRankLimit (K - K') := by
  rw [sub_eq_add_neg]
  exact isFiniteRankLimit_add hC h (isFiniteRankLimit_neg hC h')

theorem isFiniteRankLimit_comp_left (hC : ApproximableIsClosedIdeal) {K : E →L[ℝ] F} (S : F →L[ℝ] G) (h : IsFiniteRankLimit K) :
    IsFiniteRankLimit (S ∘L K) := (hC E F G).2.2.2.2.1 K S h

theorem isFiniteRankLimit_comp_right (hC : ApproximableIsClosedIdeal) {K : F →L[ℝ] G} (S : E →L[ℝ] F) (h : IsFiniteRankLimit K) :
    IsFiniteRankLimit (K ∘L S) := (hC E F G).2.2.2.2.2.1 K S h

theorem isFiniteRankLimit_prod (hC : ApproximableIsClosedIdeal) {K : E →L[ℝ] F} {K' : E →L[ℝ] G} (h : IsFiniteRankLimit K) (h' : IsFiniteRankLimit K') :
    IsFiniteRankLimit (K.prod K') := (hC E F G).2.2.2.2.2.2.1 K K' h h'

theorem isFiniteRankLimit_prodMap (hC : ApproximableIsClosedIdeal) {K : E →L[ℝ] F} {K' : G →L[ℝ] H} (h : IsFiniteRankLimit K) (h' : IsFiniteRankLimit K') :
    IsFiniteRankLimit (K.prodMap K') := by
  have : K.prodMap K' = (K ∘L ContinuousLinearMap.fst ℝ E G).prod
      (K' ∘L ContinuousLinearMap.snd ℝ E G) := by
    ext <;> simp
  rw [this]
  exact isFiniteRankLimit_prod hC (isFiniteRankLimit_comp_right hC _ h) (isFiniteRankLimit_comp_right hC _ h')

theorem isFiniteRankLimit_stabilization (hC : ApproximableIsClosedIdeal) {K : E →L[ℝ] F} (h : IsFiniteRankLimit K) (m n : ℕ) : IsFiniteRankLimit (stabilization K m n) :=
  isFiniteRankLimit_prodMap hC h (isFiniteRankLimit_zero hC)

theorem stabilization_sub (X Y : E →L[ℝ] F) (m n : ℕ) : stabilization X m n - stabilization Y m n = stabilization (X - Y) m n := by
  ext <;> simp [stabilization]

theorem conjugate_sub (a : E ≃L[ℝ] G) (b : F ≃L[ℝ] H) (X Y : E →L[ℝ] F) :
    conjugate a b (X - Y) = conjugate a b X - conjugate a b Y := by
  ext x; simp [conjugate]

theorem isFiniteRankLimit_conjugate (hC : ApproximableIsClosedIdeal) (a : E ≃L[ℝ] G) (b : F ≃L[ℝ] H) {K : E →L[ℝ] F} (h : IsFiniteRankLimit K) :
    IsFiniteRankLimit (conjugate a b K) :=
  isFiniteRankLimit_comp_left hC _ (isFiniteRankLimit_comp_right hC _ h)

theorem isFiniteRankLimit_conjugate_sub_of_sub (hC : ApproximableIsClosedIdeal) (a : E ≃L[ℝ] E) (b : F ≃L[ℝ] F) {X Y : E →L[ℝ] F}
    (hXY : IsFiniteRankLimit (X - Y)) (hY : IsFiniteRankLimit (conjugate a b Y - Y)) : IsFiniteRankLimit (conjugate a b X - X) := by
  have : conjugate a b X - X = (conjugate a b (X - Y) + (conjugate a b Y - Y)) - (X - Y) := by
    rw [conjugate_sub]; abel
  rw [this]
  exact isFiniteRankLimit_sub hC (isFiniteRankLimit_add hC (isFiniteRankLimit_conjugate hC a b hXY) hY) hXY

theorem isInvertible_conjugate (a : E ≃L[ℝ] G) (b : F ≃L[ℝ] H) {T : E →L[ℝ] F} (hT : T.IsInvertible) :
    (conjugate a b T).IsInvertible := by
  obtain ⟨M, rfl⟩ := hT
  refine ⟨(a.symm.trans M).trans b, ?_⟩
  ext x; simp [conjugate]

theorem conjugate_conjugate {G' H' : Type} [NormedAddCommGroup G'] [NormedSpace ℝ G'] [NormedAddCommGroup H']
    [NormedSpace ℝ H'] (a : E ≃L[ℝ] G) (b : F ≃L[ℝ] H) (a' : G ≃L[ℝ] G') (b' : H ≃L[ℝ] H')
    (X : E →L[ℝ] F) : conjugate a' b' (conjugate a b X) = conjugate (a.trans a') (b.trans b') X := by
  ext x; simp [conjugate]

theorem conjugate_prodCongr_stabilization (a : E ≃L[ℝ] G) (b : F ≃L[ℝ] H) (X : E →L[ℝ] F) (m n : ℕ) :
    conjugate (a.prodCongr (.refl ℝ (RealCoordinateSpace m))) (b.prodCongr (.refl ℝ (RealCoordinateSpace n))) (stabilization X m n) =
      stabilization (conjugate a b X) m n := by
  ext x <;> simp [conjugate, stabilization]

end OrientationActionSignAlgebra
end MonopoleEquations
