import Mathlib
import MonopoleEquations.ThickenedFiniteIndexSystems.FiniteIndexRelativeSign
open scoped Topology
noncomputable section
namespace MonopoleEquations
namespace InvertibleCompactPerturbationPaths

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem isFiniteRank_zero : IsFiniteRank (0 : E →L[ℝ] F) := by
  unfold IsFiniteRank
  have : (0 : E →L[ℝ] F).range = ⊥ := by
    ext y; simp
  rw [this]; infer_instance

theorem isFiniteRankLimit_add (hC : ApproximableIsClosedIdeal) {K K' : E →L[ℝ] F} (h : IsFiniteRankLimit K) (h' : IsFiniteRankLimit K') : IsFiniteRankLimit (K + K') :=
  (hC E F F).2.1 K K' h h'

theorem isFiniteRankLimit_smul (hC : ApproximableIsClosedIdeal) (c : ℝ) {K : E →L[ℝ] F} (h : IsFiniteRankLimit K) : IsFiniteRankLimit (c • K) :=
  (hC E F F).2.2.1 c K h

theorem isFiniteRankLimit_neg (hC : ApproximableIsClosedIdeal) {K : E →L[ℝ] F} (h : IsFiniteRankLimit K) : IsFiniteRankLimit (-K) := by
  simpa using isFiniteRankLimit_smul hC (-1) h

theorem isFiniteRankLimit_comp (hC : ApproximableIsClosedIdeal) {K : E →L[ℝ] F} (S : F →L[ℝ] F) (h : IsFiniteRankLimit K) : IsFiniteRankLimit (S ∘L K) :=
  (hC E F F).2.2.2.2.1 K S h

theorem compactPerturbationSign_eq_one_or_eq_neg_one (T : E →L[ℝ] E) : compactPerturbationSign T = 1 ∨ compactPerturbationSign T = -1 := by
  unfold compactPerturbationSign; split_ifs <;> simp

theorem compactPerturbationSign_eq_one_iff_joinedIn (T : E →L[ℝ] E) : compactPerturbationSign T = 1 ↔ JoinedIn (invertibleCompactPerturbations E) 1 T := by
  unfold compactPerturbationSign; split_ifs with h <;> simp [h]

theorem int_eq_of_eq_one_iff {a b : ℤ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (h : a = 1 ↔ b = 1) :
    a = b := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all

theorem compactPerturbationSign_eq_of_joinedIn {T S : E →L[ℝ] E} (h : JoinedIn (invertibleCompactPerturbations E) T S) : compactPerturbationSign T = compactPerturbationSign S := by
  apply int_eq_of_eq_one_iff (compactPerturbationSign_eq_one_or_eq_neg_one T) (compactPerturbationSign_eq_one_or_eq_neg_one S)
  rw [compactPerturbationSign_eq_one_iff_joinedIn, compactPerturbationSign_eq_one_iff_joinedIn]
  exact ⟨fun h1 => h1.trans h, fun h1 => h1.trans h.symm⟩

theorem isFiniteRankLimit_zero : IsFiniteRankLimit (0 : E →L[ℝ] F) := by
  unfold IsFiniteRankLimit; exact subset_closure isFiniteRank_zero

theorem one_mem_invertibleCompactPerturbations : (1 : E →L[ℝ] E) ∈ invertibleCompactPerturbations E :=
  ⟨⟨ContinuousLinearEquiv.refl ℝ E, rfl⟩, by simpa using (isFiniteRankLimit_zero : IsFiniteRankLimit (0 : E →L[ℝ] E))⟩

theorem compactPerturbationSign_one : compactPerturbationSign (1 : E →L[ℝ] E) = 1 := by
  rw [compactPerturbationSign_eq_one_iff_joinedIn]; exact JoinedIn.refl one_mem_invertibleCompactPerturbations

theorem isOpen_setOf_isInvertible : IsOpen {T : E →L[ℝ] F | T.IsInvertible} := by
  have : {T : E →L[ℝ] F | T.IsInvertible} = Set.range ((↑) : (E ≃L[ℝ] F) → E →L[ℝ] F) := by
    ext T; simp [ContinuousLinearMap.IsInvertible]
  rw [this]; exact ContinuousLinearEquiv.isOpen

theorem exists_ball_subset_isInvertible {T : E →L[ℝ] F} (hT : T.IsInvertible) :
    ∃ r > 0, Metric.ball T r ⊆ {X : E →L[ℝ] F | X.IsInvertible} :=
  Metric.isOpen_iff.1 isOpen_setOf_isInvertible T hT

theorem joinedIn_of_dist_lt (hC : ApproximableIsClosedIdeal) {T S : E →L[ℝ] E} {r : ℝ}
    (hr : Metric.ball T r ⊆ {X : E →L[ℝ] E | X.IsInvertible})
    (hT : T ∈ invertibleCompactPerturbations E) (hS : IsFiniteRankLimit (S - 1)) (hd : dist S T < r) : JoinedIn (invertibleCompactPerturbations E) T S := by
  apply JoinedIn.of_segment_subset
  intro z hz
  have hrpos : 0 < r := lt_of_le_of_lt dist_nonneg hd
  have hzb : z ∈ Metric.ball T r :=
    (convex_ball T r).segment_subset (Metric.mem_ball_self hrpos) hd hz
  refine ⟨hr hzb, ?_⟩
  obtain ⟨a, b, -, -, hab, rfl⟩ := hz
  have h1 : (1 : E →L[ℝ] E) = (a + b) • (1 : E →L[ℝ] E) := by rw [hab, one_smul]
  have : a • T + b • S - 1 = a • (T - 1) + b • (S - 1) := by
    conv_lhs => rw [h1]
    simp only [add_smul, smul_sub]; abel
  rw [this]
  exact isFiniteRankLimit_add hC (isFiniteRankLimit_smul hC a hT.2) (isFiniteRankLimit_smul hC b hS)

end InvertibleCompactPerturbationPaths
end MonopoleEquations
