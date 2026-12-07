import MonopoleEquations.GaugeRepresentations.SecondRepRankOneForm
open scoped Quaternion RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
open SecondRepComplexCoordinates

theorem rankOneNormalFormOfPenaltyZero_of_quarticCrossInvariantProperties [Fact QuarticCrossInvariantProperties] : RankOneNormalFormOfPenaltyZero := by
  intro v hv
  have zX : ∀ k, doubletMomentCircle (fun b => v (.inr b)) k = 0 := fun k => by
    rw [← ((Fact.out : BifundamentalDoubletSecondRepMomentMapEq) v k).2.2.2]; exact momentMap_eq_zero_of_momentMapPenalty_eq_zero hv k _ (by simp [GaugeAlgebraBasisIndex.factor])
  have hom : complexSymplecticForm (positiveChargeDoubletCoords v) (negativeChargeDoubletCoords v) = 0 := by
    have := (Fact.out : ComplexMomentMapIdentities).2.2.2.1 (fun b => v (.inr b))
    rw [show doubletMomentCircle (fun b => v (.inr b)) = fun _ => 0 from funext zX, complexMoment_zero] at this
    have h := this.symm
    rw [mul_eq_zero] at h
    exact h.resolve_left Complex.I_ne_zero
  obtain ⟨g2, hg2, h1, h2⟩ := exists_unit_rotation_snd_eq_zero_of_complexSymplecticForm_eq_zero _ _ hom
  have m2 := ofQuaternionPair_mem_unitary norm_one hg2
  have hv1 : momentMapPenalty (bifundamentalDoubletSecondRep.groupAction (ofQuaternionPair 1 g2) v) = 0 := by rw [momentMapPenalty_groupAction m2]; exact hv
  have hP1 : positiveChargeDoubletCoords (bifundamentalDoubletSecondRep.groupAction (ofQuaternionPair 1 g2) v) = (rightMulStarMatrix g2).mulVec (positiveChargeDoubletCoords v) := by
    simp only [positiveChargeDoubletCoords, groupAction_ofQuaternionPair_one_left_inr]; exact positiveChargePart_mul_star _ _
  have hM1 : negativeChargeDoubletCoords (bifundamentalDoubletSecondRep.groupAction (ofQuaternionPair 1 g2) v) = (rightMulStarMatrix g2).mulVec (negativeChargeDoubletCoords v) := by
    simp only [negativeChargeDoubletCoords, groupAction_ofQuaternionPair_one_left_inr]; exact negativeChargePart_mul_star _ _
  obtain ⟨g1, hg1, ho⟩ := exists_norm_one_sum_mul_star_eq_zero (positiveChargeBifundamentalCoords (bifundamentalDoubletSecondRep.groupAction (ofQuaternionPair 1 g2) v))
  have m1 := ofQuaternionPair_mem_unitary hg1 norm_one
  have hv2 : momentMapPenalty (bifundamentalDoubletSecondRep.groupAction (ofQuaternionPair g1 1) (bifundamentalDoubletSecondRep.groupAction (ofQuaternionPair 1 g2) v)) = 0 := by
    rw [momentMapPenalty_groupAction m1]; exact hv1
  have hpos₂ : positiveChargeDoubletCoords (bifundamentalDoubletSecondRep.groupAction (ofQuaternionPair g1 1) (bifundamentalDoubletSecondRep.groupAction (ofQuaternionPair 1 g2) v)) = positiveChargeDoubletCoords (bifundamentalDoubletSecondRep.groupAction (ofQuaternionPair 1 g2) v) := by
    simp only [positiveChargeDoubletCoords, groupAction_ofQuaternionPair_one_right_inr]
  have hneg₂ : negativeChargeDoubletCoords (bifundamentalDoubletSecondRep.groupAction (ofQuaternionPair g1 1) (bifundamentalDoubletSecondRep.groupAction (ofQuaternionPair 1 g2) v)) = negativeChargeDoubletCoords (bifundamentalDoubletSecondRep.groupAction (ofQuaternionPair 1 g2) v) := by
    simp only [negativeChargeDoubletCoords, groupAction_ofQuaternionPair_one_right_inr]
  have hU2 : ∀ a k, positiveChargeBifundamentalCoords (bifundamentalDoubletSecondRep.groupAction (ofQuaternionPair g1 1) (bifundamentalDoubletSecondRep.groupAction (ofQuaternionPair 1 g2) v)) a k =
      ((rightMulStarMatrix g1).mulVec (fun a => positiveChargeBifundamentalCoords (bifundamentalDoubletSecondRep.groupAction (ofQuaternionPair 1 g2) v) a k)) a := by
    intro a k
    simp only [positiveChargeBifundamentalCoords, bifundamentalPositiveCharge, groupAction_ofQuaternionPair_one_right_inl]
    exact congrFun (positiveChargePart_mul_star (fun b => bifundamentalDoubletSecondRep.groupAction (ofQuaternionPair 1 g2) v (.inl (b, k))) g1) a
  have ho2 : ∑ k, positiveChargeBifundamentalCoords (bifundamentalDoubletSecondRep.groupAction (ofQuaternionPair g1 1) (bifundamentalDoubletSecondRep.groupAction (ofQuaternionPair 1 g2) v)) 0 k *
      star (positiveChargeBifundamentalCoords (bifundamentalDoubletSecondRep.groupAction (ofQuaternionPair g1 1) (bifundamentalDoubletSecondRep.groupAction (ofQuaternionPair 1 g2) v)) 1 k) = 0 := by
    simp only [hU2]; exact ho
  obtain ⟨u, u', x, x', c1, c2, c3, c4, c5, c6, c7, c8⟩ :=
    exists_rankOne_form_of_momentMapPenalty_eq_zero _ hv2 (by rw [hpos₂, hP1]; exact h1) (by rw [hneg₂, hM1]; exact h2) ho2
  refine ⟨u, u', x, x', c1, c2, c3, c4, c5, ?_, fun Λ => ?_, ?_⟩
  · rw [← c6, norm_groupAction m1, norm_groupAction m2]
  · rw [← c7 Λ, momentMapExcess_groupAction m1, momentMapExcess_groupAction m2]
  · rw [← c8, quarticCrossInvariant_groupAction m1, quarticCrossInvariant_groupAction m2]

instance instFactRankOneNormalFormOfPenaltyZero [Fact QuarticCrossInvariantProperties] : Fact RankOneNormalFormOfPenaltyZero := ⟨rankOneNormalFormOfPenaltyZero_of_quarticCrossInvariantProperties⟩

end MonopoleEquations
