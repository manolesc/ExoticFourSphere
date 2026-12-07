import MonopoleEquations.GaugeRepresentations.TrifundamentalMomentMap
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace BifundamentalSubrepresentations

theorem trifundamentalRep_weightedMomentMapNormSq_one (h : TrifundamentalMomentNormSqSum) (v : QuaternionInnerProductSpace (Fin 4)) : trifundamentalRep.weightedMomentMapNormSq 1 v = 3 * ‖v‖ ^ 4 := by
  have e4 : ‖v‖ ^ 4 = (‖v‖ ^ 2) ^ 2 := by ring
  have hT := h (fun m => v m)
  rw [e4, QuaternionInnerProductSpace.norm_sq_eq_normSqSum, ← hT]
  simp only [QuaternionicRepresentation.weightedMomentMapNormSq, Pi.one_apply, one_mul, Fintype.sum_sum_type, Finset.univ_eq_empty,
    Finset.sum_empty, add_zero, Fintype.sum_prod_type, (trifundamentalRep_momentMap_eq v _ _).1, (trifundamentalRep_momentMap_eq v _ _).2.1, (trifundamentalRep_momentMap_eq v _ _).2.2, matrixEntriesSqSum,
    Fin.sum_univ_three]
  ring

section
variable {ι κ : Type}
@[simp] theorem inl_apply_inl (v : QuaternionInnerProductSpace ι) (i : ι) : (QuaternionInnerProductSpace.inl (κ := κ) v) (.inl i) = v i := rfl
@[simp] theorem inl_apply_inr (v : QuaternionInnerProductSpace ι) (i : κ) : (QuaternionInnerProductSpace.inl (κ := κ) v) (.inr i) = 0 := rfl
@[simp] theorem inr_apply_inl (v : QuaternionInnerProductSpace κ) (i : ι) : (QuaternionInnerProductSpace.inr (ι := ι) v) (.inl i) = 0 := rfl
@[simp] theorem inr_apply_inr (v : QuaternionInnerProductSpace κ) (i : κ) : (QuaternionInnerProductSpace.inr (ι := ι) v) (.inr i) = v i := rfl
end

theorem bifundamentalDoubletFirstRep_groupAction_inl (g : GaugeAmbientAlgebra 2 2) (v : QuaternionInnerProductSpace BifundamentalIndex) : bifundamentalDoubletFirstRep.groupAction g (QuaternionInnerProductSpace.inl v) = QuaternionInnerProductSpace.inl (bifundamentalRep.groupAction (g.1, ![g.2 0]) v) := by
  refine PiLp.ext ?_; rintro (i | i) <;>
    simp [bifundamentalDoubletFirstRep, bifundamentalRep, QuaternionicRepresentation.ofMatrix, QuaternionInnerProductSpace.rightMatrixAction_apply, blockDiagonal, Fintype.sum_sum_type]

theorem bifundamentalDoubletSecondRep_groupAction_inl (g : GaugeAmbientAlgebra 2 2) (v : QuaternionInnerProductSpace BifundamentalIndex) : bifundamentalDoubletSecondRep.groupAction g (QuaternionInnerProductSpace.inl v) = QuaternionInnerProductSpace.inl (bifundamentalRep.groupAction (g.1, ![g.2 0]) v) := by
  refine PiLp.ext ?_; rintro (i | i) <;>
    simp [bifundamentalDoubletSecondRep, bifundamentalRep, QuaternionicRepresentation.ofMatrix, QuaternionInnerProductSpace.rightMatrixAction_apply, blockDiagonal, Fintype.sum_sum_type]

theorem bifundamentalTrifundamentalRep_groupAction_inr (g : GaugeAmbientAlgebra 3 1) (v : QuaternionInnerProductSpace (Fin 4)) : bifundamentalTrifundamentalRep.groupAction g (QuaternionInnerProductSpace.inr v) = QuaternionInnerProductSpace.inr (trifundamentalRep.groupAction (g.1, 1) v) := by
  refine PiLp.ext ?_; rintro (i | i) <;>
    simp [bifundamentalTrifundamentalRep, trifundamentalRep, QuaternionicRepresentation.ofMatrix, QuaternionInnerProductSpace.rightMatrixAction_apply, blockDiagonal, Fintype.sum_sum_type]

@[simp] theorem doubletMomentSp_zero (k j : Fin 3) : doubletMomentSp (fun _ => 0) k j = 0 := by simp [doubletMomentSp, quaternionMomentMatrix]
@[simp] theorem doubletMomentCircle_zero (k : Fin 3) : doubletMomentCircle (fun _ => 0) k = 0 := by simp [doubletMomentCircle]
@[simp] theorem bifundamentalMomentFirst_zero (k j : Fin 3) : bifundamentalMomentFirst (fun _ => 0) k j = 0 := by simp [bifundamentalMomentFirst, quaternionMomentMatrix]
@[simp] theorem bifundamentalMomentSecond_zero (k j : Fin 3) : bifundamentalMomentSecond (fun _ => 0) k j = 0 := by simp [bifundamentalMomentSecond]
@[simp] theorem bifundamentalMomentCircle_zero (k : Fin 3) : bifundamentalMomentCircle (fun _ => 0) k = 0 := by simp [bifundamentalMomentCircle]

theorem bifundamentalDoubletFirstRep_momentMap_inl (v : QuaternionInnerProductSpace BifundamentalIndex) (k : Fin 3) :
    (∀ p, bifundamentalDoubletFirstRep.momentMap (QuaternionInnerProductSpace.inl v) k (.inl p) = bifundamentalRep.momentMap v k (.inl p)) ∧
    bifundamentalDoubletFirstRep.momentMap (QuaternionInnerProductSpace.inl v) k (.inr 0) = bifundamentalRep.momentMap v k (.inr 0) ∧ bifundamentalDoubletFirstRep.momentMap (QuaternionInnerProductSpace.inl v) k (.inr 1) = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := (Fact.out : BifundamentalDoubletFirstRepMomentMapEq) (QuaternionInnerProductSpace.inl v) k
  obtain ⟨s0, s1, s2⟩ := (Fact.out : BifundamentalRepMomentMapEq) v k
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨a, j⟩; fin_cases a
    · simp [h0, s0]
    · simp [h1, s1]
  · simp [h2, s2]
  · simp [h3]

theorem bifundamentalDoubletSecondRep_momentMap_inl (v : QuaternionInnerProductSpace BifundamentalIndex) (k : Fin 3) :
    (∀ p, bifundamentalDoubletSecondRep.momentMap (QuaternionInnerProductSpace.inl v) k (.inl p) = bifundamentalRep.momentMap v k (.inl p)) ∧
    bifundamentalDoubletSecondRep.momentMap (QuaternionInnerProductSpace.inl v) k (.inr 0) = bifundamentalRep.momentMap v k (.inr 0) ∧ bifundamentalDoubletSecondRep.momentMap (QuaternionInnerProductSpace.inl v) k (.inr 1) = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := (Fact.out : BifundamentalDoubletSecondRepMomentMapEq) (QuaternionInnerProductSpace.inl v) k
  obtain ⟨s0, s1, s2⟩ := (Fact.out : BifundamentalRepMomentMapEq) v k
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨a, j⟩; fin_cases a
    · simp [h0, s0]
    · simp [h1, s1]
  · simp [h2, s2]
  · simp [h3]

theorem bifundamentalTrifundamentalRep_momentMap_inr (v : QuaternionInnerProductSpace (Fin 4)) (k : Fin 3) :
    (∀ p, bifundamentalTrifundamentalRep.momentMap (QuaternionInnerProductSpace.inr v) k (.inl p) = trifundamentalRep.momentMap v k (.inl p)) ∧ bifundamentalTrifundamentalRep.momentMap (QuaternionInnerProductSpace.inr v) k (.inr 0) = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := (Fact.out : BifundamentalTrifundamentalRepMomentMapEq) (QuaternionInnerProductSpace.inr v) k
  refine ⟨?_, ?_⟩
  · rintro ⟨a, j⟩; fin_cases a
    · simp [h0, (trifundamentalRep_momentMap_eq v k j).1]
    · simp [h1, (trifundamentalRep_momentMap_eq v k j).2.1]
    · simp [h2, (trifundamentalRep_momentMap_eq v k j).2.2]
  · simp [h3]

end BifundamentalSubrepresentations
end MonopoleEquations
