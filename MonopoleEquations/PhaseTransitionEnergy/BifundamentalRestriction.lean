import MonopoleEquations.PhaseTransitionEnergy.PhaseTransitionCutoffData
open scoped Quaternion RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace BifundamentalRestriction

theorem doubletMomentSp_zero (k j : Fin 3) : doubletMomentSp (fun _ => (0 : ℍ)) k j = 0 := by simp [doubletMomentSp, quaternionMomentMatrix]
theorem doubletMomentCircle_zero (k : Fin 3) : doubletMomentCircle (fun _ => (0 : ℍ)) k = 0 := by simp [doubletMomentCircle]

def bifundamentalPart (v : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) : QuaternionInnerProductSpace BifundamentalIndex := WithLp.toLp 2 fun i => v (.inl i)

theorem norm_bifundamentalPart_of_inr_eq_zero (v : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) (hv : ∀ b, v (.inr b) = 0) : ‖bifundamentalPart v‖ = ‖v‖ := by
  have h : ‖bifundamentalPart v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]
    simp [bifundamentalPart, hv]
  have := norm_nonneg (bifundamentalPart v); have := norm_nonneg v
  nlinarith [sq_nonneg (‖bifundamentalPart v‖ - ‖v‖), sq_nonneg (‖bifundamentalPart v‖ + ‖v‖)]

def restrictedCouplings (t : GaugeFactor 2 2 → ℝ) : GaugeFactor 2 1 → ℝ := Sum.elim (fun i => t (.inl i)) fun _ => t (.inr 0)

theorem weightedMomentMapNormSq_firstRep_of_inr_eq_zero [Fact BifundamentalRepMomentMapEq] [Fact BifundamentalDoubletFirstRepMomentMapEq] (t : GaugeFactor 2 2 → ℝ) (v : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2))
    (hv : ∀ b, v (.inr b) = 0) : bifundamentalDoubletFirstRep.weightedMomentMapNormSq t v = bifundamentalRep.weightedMomentMapNormSq (restrictedCouplings t) (bifundamentalPart v) := by
  unfold QuaternionicRepresentation.weightedMomentMapNormSq
  refine Finset.sum_congr rfl fun k _ => ?_
  obtain ⟨h1, h2, h3, h4⟩ := (Fact.out : BifundamentalDoubletFirstRepMomentMapEq) v k
  obtain ⟨s1, s2, s3⟩ := (Fact.out : BifundamentalRepMomentMapEq) (bifundamentalPart v) k
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one,
    GaugeAlgebraBasisIndex.factor, Sum.map_inl, Sum.map_inr, id, h1, h2, h3, h4, s1, s2, s3, restrictedCouplings, Sum.elim_inl,
    Sum.elim_inr, hv, doubletMomentSp_zero, doubletMomentCircle_zero]
  simp [bifundamentalPart]

theorem weightedMomentMapNormSq_secondRep_of_inr_eq_zero [Fact BifundamentalRepMomentMapEq] [Fact BifundamentalDoubletSecondRepMomentMapEq] (t : GaugeFactor 2 2 → ℝ) (v : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2))
    (hv : ∀ b, v (.inr b) = 0) : bifundamentalDoubletSecondRep.weightedMomentMapNormSq t v = bifundamentalRep.weightedMomentMapNormSq (restrictedCouplings t) (bifundamentalPart v) := by
  unfold QuaternionicRepresentation.weightedMomentMapNormSq
  refine Finset.sum_congr rfl fun k _ => ?_
  obtain ⟨h1, h2, h3, h4⟩ := (Fact.out : BifundamentalDoubletSecondRepMomentMapEq) v k
  obtain ⟨s1, s2, s3⟩ := (Fact.out : BifundamentalRepMomentMapEq) (bifundamentalPart v) k
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one,
    GaugeAlgebraBasisIndex.factor, Sum.map_inl, Sum.map_inr, id, h1, h2, h3, h4, s1, s2, s3, restrictedCouplings, Sum.elim_inl,
    Sum.elim_inr, hv, doubletMomentSp_zero, doubletMomentCircle_zero]
  simp [bifundamentalPart]

end BifundamentalRestriction

open BifundamentalRestriction in
theorem quarticMomentMapBoundOnStratum_holds [Fact BifundamentalRepMomentMapEq] [Fact BifundamentalDoubletFirstRepMomentMapEq] [Fact BifundamentalDoubletSecondRepMomentMapEq] [Fact MomentMapNormSqLowerBounds] : QuarticMomentMapBoundOnStratum := by
  intro t h0 h1 h2 _ v hv
  have hb := (Fact.out : MomentMapNormSqLowerBounds).1 (restrictedCouplings t) (by simpa [restrictedCouplings] using h0) (by simpa [restrictedCouplings] using h1)
    (by simpa [restrictedCouplings] using h2) (bifundamentalPart v)
  rw [norm_bifundamentalPart_of_inr_eq_zero v hv, one_mul] at hb
  exact ⟨(weightedMomentMapNormSq_firstRep_of_inr_eq_zero t v hv).symm ▸ hb, (weightedMomentMapNormSq_secondRep_of_inr_eq_zero t v hv).symm ▸ hb⟩

instance instFactQuarticMomentMapBoundOnStratum [Fact BifundamentalRepMomentMapEq] [Fact BifundamentalDoubletFirstRepMomentMapEq] [Fact BifundamentalDoubletSecondRepMomentMapEq]
    [Fact MomentMapNormSqLowerBounds] : Fact QuarticMomentMapBoundOnStratum := ⟨quarticMomentMapBoundOnStratum_holds⟩

end MonopoleEquations
