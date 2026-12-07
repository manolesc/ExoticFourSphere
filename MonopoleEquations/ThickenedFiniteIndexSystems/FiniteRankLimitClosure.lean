import MonopoleEquations.ThickenedFiniteIndexSystems.FiniteIndexRelativeSign

noncomputable section
namespace MonopoleEquations
namespace OrientationActionSign

variable {E F G H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

lemma compactPerturbationSign_eq_one_or_neg_one (T : E →L[ℝ] E) : compactPerturbationSign T = 1 ∨ compactPerturbationSign T = -1 := by
  unfold compactPerturbationSign; split_ifs <;> simp

lemma relativeSign_eq_one_or_neg_one (S T : E →L[ℝ] F) : relativeSign S T = 1 ∨ relativeSign S T = -1 := compactPerturbationSign_eq_one_or_neg_one _

lemma isFiniteRank_zero : IsFiniteRank (0 : E →L[ℝ] F) := by
  unfold IsFiniteRank
  rw [ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero]
  infer_instance

section
variable (hC : ApproximableIsClosedIdeal)
include hC

lemma isFiniteRankLimit_zero : IsFiniteRankLimit (0 : E →L[ℝ] F) := (hC E F F).1 0 isFiniteRank_zero

lemma isFiniteRankLimit_add {K K' : E →L[ℝ] F} (h : IsFiniteRankLimit K) (h' : IsFiniteRankLimit K') : IsFiniteRankLimit (K + K') :=
  (hC E F F).2.1 K K' h h'

lemma isFiniteRankLimit_smul (c : ℝ) {K : E →L[ℝ] F} (h : IsFiniteRankLimit K) : IsFiniteRankLimit (c • K) := (hC E F F).2.2.1 c K h

lemma isFiniteRankLimit_sub {K K' : E →L[ℝ] F} (h : IsFiniteRankLimit K) (h' : IsFiniteRankLimit K') : IsFiniteRankLimit (K - K') := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ K']
  exact isFiniteRankLimit_add hC h (isFiniteRankLimit_smul hC _ h')

lemma isFiniteRankLimit_comp_left {K : E →L[ℝ] F} (S : F →L[ℝ] G) (h : IsFiniteRankLimit K) : IsFiniteRankLimit (S ∘L K) :=
  (hC E F G).2.2.2.2.1 K S h

lemma isFiniteRankLimit_comp_right {K : F →L[ℝ] G} (S : E →L[ℝ] F) (h : IsFiniteRankLimit K) : IsFiniteRankLimit (K ∘L S) :=
  (hC E F G).2.2.2.2.2.1 K S h

lemma isFiniteRankLimit_of_finiteDimensional (K : E →L[ℝ] F) (h : FiniteDimensional ℝ E ∨ FiniteDimensional ℝ F) : IsFiniteRankLimit K :=
  (hC E F F).1 K ((hC E F F).2.2.2.2.2.2.2.2 K h)

lemma isFiniteRankLimit_conjugate (a : E ≃L[ℝ] G) (b : F ≃L[ℝ] H) {K : E →L[ℝ] F} (h : IsFiniteRankLimit K) : IsFiniteRankLimit (conjugate a b K) := by
  unfold conjugate
  exact isFiniteRankLimit_comp_left hC _ (isFiniteRankLimit_comp_right hC _ h)

lemma isFiniteRankLimit_prodMap_zero {K : E →L[ℝ] F} (h : IsFiniteRankLimit K) : IsFiniteRankLimit (K.prodMap (0 : G →L[ℝ] H)) := by
  have : K.prodMap (0 : G →L[ℝ] H) =
      (ContinuousLinearMap.inl ℝ F H) ∘L (K ∘L ContinuousLinearMap.fst ℝ E G) := by
    ext x <;> simp
  rw [this]
  exact isFiniteRankLimit_comp_left hC _ (isFiniteRankLimit_comp_right hC _ h)

lemma isFiniteRankLimit_zero_prodMap [FiniteDimensional ℝ G] (S : G →L[ℝ] H) :
    IsFiniteRankLimit ((0 : E →L[ℝ] F).prodMap S) := by
  have : (0 : E →L[ℝ] F).prodMap S =
      (ContinuousLinearMap.inr ℝ F H) ∘L (S ∘L ContinuousLinearMap.snd ℝ E G) := by
    ext x <;> simp
  rw [this]
  exact isFiniteRankLimit_comp_left hC _ (isFiniteRankLimit_comp_right hC _ (isFiniteRankLimit_of_finiteDimensional hC S (Or.inl inferInstance)))

end

lemma conjugate_sub (a : E ≃L[ℝ] G) (b : F ≃L[ℝ] H) (X Y : E →L[ℝ] F) :
    conjugate a b (X - Y) = conjugate a b X - conjugate a b Y := by
  ext x; simp [conjugate]

lemma stabilization_sub (X Y : E →L[ℝ] F) (m n : ℕ) : stabilization (X - Y) m n = stabilization X m n - stabilization Y m n := by
  ext x <;> simp [stabilization]

lemma conjugate_prodCongr_stabilization (a : E ≃L[ℝ] E) (b : F ≃L[ℝ] F) (B : E →L[ℝ] F) (m n : ℕ) :
    conjugate (a.prodCongr (.refl ℝ (RealCoordinateSpace m))) (b.prodCongr (.refl ℝ (RealCoordinateSpace n))) (stabilization B m n) =
      stabilization (conjugate a b B) m n := by
  ext x <;> simp [conjugate, stabilization]

lemma isInvertible_conjugate (a : E ≃L[ℝ] G) (b : F ≃L[ℝ] H) {T : E →L[ℝ] F} (h : T.IsInvertible) :
    (conjugate a b T).IsInvertible := by
  obtain ⟨A, rfl⟩ := h
  exact ⟨a.symm.trans (A.trans b), by ext x; simp [conjugate]⟩

lemma isInvertible_prodMap {T : E →L[ℝ] F} (h : T.IsInvertible) (S : G ≃L[ℝ] H) :
    (T.prodMap (S : G →L[ℝ] H)).IsInvertible := by
  obtain ⟨A, rfl⟩ := h
  exact ⟨A.prodCongr S, by ext x <;> simp⟩

end OrientationActionSign
end MonopoleEquations
