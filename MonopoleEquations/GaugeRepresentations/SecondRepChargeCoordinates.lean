import MonopoleEquations.GaugeRepresentations.SecondRepGroupActionInvariance
open scoped Quaternion RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace SecondRepComplexCoordinates

theorem complexMoment_add (f g : Fin 3 → ℝ) : complexMoment (fun k => f k + g k) = complexMoment f + complexMoment g := by
  apply Complex.ext <;> simp [complexMoment]

theorem sum_complexSymmetricMoment (u w : Fin 2 → Fin 3 → ℂ) (j : Fin 3) : ∑ k, complexSymmetricMoment (fun a => u a k) (fun a => w a k) j =
    ![-Complex.I * (u 0 ⬝ᵥ w 1 + u 1 ⬝ᵥ w 0), u 0 ⬝ᵥ w 0 + u 1 ⬝ᵥ w 1,
      Complex.I * (u 0 ⬝ᵥ w 0 - u 1 ⬝ᵥ w 1)] j := by
  fin_cases j <;> simp [complexSymmetricMoment, dotProduct, Fin.sum_univ_three] <;> ring

theorem eq_zero_of_complex_linear_system (A B C D : ℂ) (h : ∀ j : Fin 3, ![-Complex.I * (B + C), A + D, Complex.I * (A - D)] j = 0)
    (h4 : Complex.I * (B - C) = 0) : A = 0 ∧ B = 0 ∧ C = 0 ∧ D = 0 := by
  have h1 := h 0
  have h2 := h 1
  have h3 := h 2
  simp [Complex.I_ne_zero] at h1 h2 h3 h4
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (h2 + h3) / 2
  · linear_combination (h1 + h4) / 2
  · linear_combination (h1 - h4) / 2
  · linear_combination (h2 - h3) / 2

def positiveChargeBifundamentalCoords (w : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) : Fin 2 → Fin 3 → ℂ := bifundamentalPositiveCharge fun i => w (.inl i)
def negativeChargeBifundamentalCoords (w : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) : Fin 2 → Fin 3 → ℂ := bifundamentalNegativeCharge fun i => w (.inl i)
def positiveChargeDoubletCoords (w : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) : Fin 2 → ℂ := positiveChargePart fun b => w (.inr b)
def negativeChargeDoubletCoords (w : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) : Fin 2 → ℂ := negativeChargePart fun b => w (.inr b)

theorem momentMap_eq_zero_of_momentMapPenalty_eq_zero {v : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)} (h : momentMapPenalty v = 0) (k : Fin 3) (α : GaugeAlgebraBasisIndex 2 2)
    (hα : α.factor ≠ .inl 1) : bifundamentalDoubletSecondRep.momentMap v k α = 0 := by
  unfold momentMapPenalty QuaternionicRepresentation.weightedMomentMapNormSq at h
  have hnn : ∀ (a : Fin 3) (β : GaugeAlgebraBasisIndex 2 2),
      0 ≤ (Sum.elim ![(1 : ℝ), 0] ![1, 1] : GaugeFactor 2 2 → ℝ) β.factor * bifundamentalDoubletSecondRep.momentMap v a β ^ 2 := by
    intro a β
    rcases β with ⟨c, j⟩ | b
    · fin_cases c <;> simp [GaugeAlgebraBasisIndex.factor] <;> positivity
    · fin_cases b <;> simp [GaugeAlgebraBasisIndex.factor] <;> positivity
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => Finset.sum_nonneg fun β _ => hnn a β)).mp h k
    (Finset.mem_univ _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun β _ => hnn k β)).mp h1 α (Finset.mem_univ _)
  have ht : (Sum.elim ![(1 : ℝ), 0] ![1, 1] : GaugeFactor 2 2 → ℝ) α.factor = 1 := by
    rcases α with ⟨c, j⟩ | b
    · fin_cases c
      · simp [GaugeAlgebraBasisIndex.factor]
      · simp [GaugeAlgebraBasisIndex.factor] at hα
    · fin_cases b <;> simp [GaugeAlgebraBasisIndex.factor]
  rw [ht, one_mul] at h2
  exact pow_eq_zero_iff two_ne_zero |>.mp h2

theorem sq_norm_eq_sum_complexNormSq_coords (w : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) : ‖w‖ ^ 2 =
    (complexNormSq (positiveChargeBifundamentalCoords w 0) + complexNormSq (positiveChargeBifundamentalCoords w 1) + complexNormSq (negativeChargeBifundamentalCoords w 0) + complexNormSq (negativeChargeBifundamentalCoords w 1) + complexNormSq (positiveChargeDoubletCoords w) + complexNormSq (negativeChargeDoubletCoords w)) / 2 := by
  have hx := ((Fact.out : RealMomentMapIdentities).2.2.1 fun b => w (.inr b)).2
  have hc := fun k : Fin 3 => ((Fact.out : RealMomentMapIdentities).2.2.1 fun b => w (.inl (b, k))).2
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  rw [QuaternionInnerProductSpace.norm_sq_eq_normSqSum]
  unfold normSqSum at hx h0 h1 h2 ⊢
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, Fin.sum_univ_three] at hx h0 h1 h2 ⊢
  simp only [complexNormSq, positiveChargeBifundamentalCoords, negativeChargeBifundamentalCoords, positiveChargeDoubletCoords, negativeChargeDoubletCoords, bifundamentalPositiveCharge, bifundamentalNegativeCharge, Fin.sum_univ_two, Fin.sum_univ_three]
  linarith

theorem momentMapExcess_eq_coords (w : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) (Λ : ℝ) : momentMapExcess Λ w =
    vectorEntriesSqSum (fun m => (Complex.I * ((crossProduct (positiveChargeBifundamentalCoords w 0) (star (positiveChargeBifundamentalCoords w 0)) + crossProduct (negativeChargeBifundamentalCoords w 0) (star (negativeChargeBifundamentalCoords w 0))) m +
      (crossProduct (positiveChargeBifundamentalCoords w 1) (star (positiveChargeBifundamentalCoords w 1)) + crossProduct (negativeChargeBifundamentalCoords w 1) (star (negativeChargeBifundamentalCoords w 1))) m)).re +
      (realMomentVector (positiveChargeDoubletCoords w) m + realMomentVector (negativeChargeDoubletCoords w) m) / 2) +
    (1 + Λ) * complexNormSq ((2 : ℂ) • (crossProduct (positiveChargeBifundamentalCoords w 0) (negativeChargeBifundamentalCoords w 1) - crossProduct (positiveChargeBifundamentalCoords w 1) (negativeChargeBifundamentalCoords w 0)) + complexSymmetricMoment (positiveChargeDoubletCoords w) (negativeChargeDoubletCoords w)) -
    (‖w‖ ^ 2) ^ 2 := by
  have hM := (Fact.out : BifundamentalDoubletSecondRepMomentMapEq) w
  have t1 : ∀ j, bifundamentalDoubletSecondRep.momentMap w 0 (.inl (1, j)) =
      (Complex.I * ((crossProduct (positiveChargeBifundamentalCoords w 0) (star (positiveChargeBifundamentalCoords w 0)) + crossProduct (negativeChargeBifundamentalCoords w 0) (star (negativeChargeBifundamentalCoords w 0))) j +
      (crossProduct (positiveChargeBifundamentalCoords w 1) (star (positiveChargeBifundamentalCoords w 1)) + crossProduct (negativeChargeBifundamentalCoords w 1) (star (negativeChargeBifundamentalCoords w 1))) j)).re +
      (realMomentVector (positiveChargeDoubletCoords w) j + realMomentVector (negativeChargeDoubletCoords w) j) / 2 := by
    intro j
    rw [(hM 0).2.1 j, (Fact.out : RealMomentMapIdentities).2.1]
    have e := congrArg Complex.re ((Fact.out : RealMomentMapIdentities).2.2.2.2.2 (fun i => w (.inl i)) j)
    rw [Complex.ofReal_re, Fin.sum_univ_two] at e
    rw [e]; rfl
  have hc : ∀ j, complexMoment (fun k => bifundamentalDoubletSecondRep.momentMap w k (.inl (1, j))) =
      ((2 : ℂ) • (crossProduct (positiveChargeBifundamentalCoords w 0) (negativeChargeBifundamentalCoords w 1) - crossProduct (positiveChargeBifundamentalCoords w 1) (negativeChargeBifundamentalCoords w 0)) + complexSymmetricMoment (positiveChargeDoubletCoords w) (negativeChargeDoubletCoords w)) j := by
    intro j
    rw [show (fun k => bifundamentalDoubletSecondRep.momentMap w k (.inl (1, j))) = fun k => bifundamentalMomentSecond (fun i => w (.inl i)) k j +
      doubletMomentSp (fun b => w (.inr b)) k j from funext fun k => (hM k).2.1 j, complexMoment_add, (Fact.out : ComplexMomentMapIdentities).2.2.2.2.2.2,
      (Fact.out : ComplexMomentMapIdentities).2.2.1]
    simp [positiveChargeBifundamentalCoords, negativeChargeBifundamentalCoords, positiveChargeDoubletCoords, negativeChargeDoubletCoords]
  have t23 : vectorEntriesSqSum (fun j => bifundamentalDoubletSecondRep.momentMap w 1 (.inl (1, j))) + vectorEntriesSqSum (fun j => bifundamentalDoubletSecondRep.momentMap w 2 (.inl (1, j))) =
      complexNormSq ((2 : ℂ) • (crossProduct (positiveChargeBifundamentalCoords w 0) (negativeChargeBifundamentalCoords w 1) - crossProduct (positiveChargeBifundamentalCoords w 1) (negativeChargeBifundamentalCoords w 0)) + complexSymmetricMoment (positiveChargeDoubletCoords w) (negativeChargeDoubletCoords w)) := by
    unfold vectorEntriesSqSum complexNormSq
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hc j]
    simp [complexMoment, Complex.sq_norm, Complex.normSq_apply]
    ring
  unfold momentMapExcess
  rw [t23]
  simp only [t1]
  ring

theorem quarticCrossInvariant_eq_coords [Fact QuarticCrossInvariantProperties] (w : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) : quarticCrossInvariant w =
    ∑ m, (realMomentVector (positiveChargeDoubletCoords w) m + realMomentVector (negativeChargeDoubletCoords w) m) / 2 *
      ((Complex.I * ((crossProduct (positiveChargeBifundamentalCoords w 0) (star (positiveChargeBifundamentalCoords w 0)) - crossProduct (negativeChargeBifundamentalCoords w 0) (star (negativeChargeBifundamentalCoords w 0))) m +
      (crossProduct (positiveChargeBifundamentalCoords w 1) (star (positiveChargeBifundamentalCoords w 1)) - crossProduct (negativeChargeBifundamentalCoords w 1) (star (negativeChargeBifundamentalCoords w 1))) m)).re / 2) := by
  unfold quarticCrossInvariant
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(Fact.out : RealMomentMapIdentities).2.1, (Fact.out : QuarticCrossInvariantProperties).2.2.2.2.2.2, Fin.sum_univ_two]
  rfl

end SecondRepComplexCoordinates
end MonopoleEquations
