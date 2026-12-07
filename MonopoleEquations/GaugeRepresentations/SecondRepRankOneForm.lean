import MonopoleEquations.GaugeRepresentations.SecondRepChargeCoordinates
open scoped Quaternion RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace SecondRepComplexCoordinates

theorem eq_zero_of_complexNormSq_eq_zero {n : ℕ} {y : Fin n → ℂ} (h : complexNormSq y = 0) : y = 0 := by
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖y i‖)).mp h i (Finset.mem_univ _)
  simpa using this

theorem complexNormSq_zero {n : ℕ} : complexNormSq (0 : Fin n → ℂ) = 0 := by simp [complexNormSq]
theorem complexNormSq_neg {n : ℕ} (y : Fin n → ℂ) : complexNormSq (-y) = complexNormSq y := by simp [complexNormSq]
theorem complexNormSq_star {n : ℕ} (y : Fin n → ℂ) : complexNormSq (fun k => star (y k)) = complexNormSq y := by simp [complexNormSq]

theorem complexMoment_zero : complexMoment (fun _ : Fin 3 => (0 : ℝ)) = 0 := by apply Complex.ext <;> simp [complexMoment]

theorem exists_rankOne_form_of_momentMapPenalty_eq_zero [Fact QuarticCrossInvariantProperties] (w : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) (hp : momentMapPenalty w = 0) (hx1 : positiveChargeDoubletCoords w 1 = 0) (hx2 : negativeChargeDoubletCoords w 1 = 0)
    (ho : ∑ k, positiveChargeBifundamentalCoords w 0 k * star (positiveChargeBifundamentalCoords w 1 k) = 0) :
    ∃ (u u' : Fin 3 → ℂ) (x x' : Fin 2 → ℂ), u ⬝ᵥ u' = 0 ∧ complexNormSq u = complexNormSq u' ∧ x 1 = 0 ∧ x' 1 = 0 ∧ complexNormSq x = complexNormSq x' ∧
      ‖w‖ ^ 2 = (complexNormSq u + complexNormSq u' + complexNormSq x + complexNormSq x') / 2 ∧ (∀ Λ, momentMapExcess Λ w = rankOneMomentMapExcess Λ u u' x x') ∧
      quarticCrossInvariant w = rankOneQuarticCrossInvariant u u' x x' := by
  have hM := (Fact.out : BifundamentalDoubletSecondRepMomentMapEq) w
  have z1 : ∀ k j, bifundamentalMomentFirst (fun i => w (.inl i)) k j = 0 := fun k j => by
    rw [← (hM k).1 j]; exact momentMap_eq_zero_of_momentMapPenalty_eq_zero hp k _ (by simp [GaugeAlgebraBasisIndex.factor])
  have z0 : ∀ k, bifundamentalMomentCircle (fun i => w (.inl i)) k = 0 := fun k => by
    rw [← (hM k).2.2.1]; exact momentMap_eq_zero_of_momentMapPenalty_eq_zero hp k _ (by simp [GaugeAlgebraBasisIndex.factor])
  have zX : ∀ k, doubletMomentCircle (fun b => w (.inr b)) k = 0 := fun k => by
    rw [← (hM k).2.2.2]; exact momentMap_eq_zero_of_momentMapPenalty_eq_zero hp k _ (by simp [GaugeAlgebraBasisIndex.factor])
  have hcx : ∀ j : Fin 3, ![-Complex.I * (positiveChargeBifundamentalCoords w 0 ⬝ᵥ negativeChargeBifundamentalCoords w 1 + positiveChargeBifundamentalCoords w 1 ⬝ᵥ negativeChargeBifundamentalCoords w 0), positiveChargeBifundamentalCoords w 0 ⬝ᵥ negativeChargeBifundamentalCoords w 0 + positiveChargeBifundamentalCoords w 1 ⬝ᵥ negativeChargeBifundamentalCoords w 1,
      Complex.I * (positiveChargeBifundamentalCoords w 0 ⬝ᵥ negativeChargeBifundamentalCoords w 0 - positiveChargeBifundamentalCoords w 1 ⬝ᵥ negativeChargeBifundamentalCoords w 1)] j = 0 := by
    intro j
    have := (Fact.out : ComplexMomentMapIdentities).2.2.2.2.1 (fun i => w (.inl i)) j
    rw [sum_complexSymmetricMoment] at this
    simp only [z1] at this
    exact this.symm.trans complexMoment_zero
  have h0c : Complex.I * (positiveChargeBifundamentalCoords w 0 ⬝ᵥ negativeChargeBifundamentalCoords w 1 - positiveChargeBifundamentalCoords w 1 ⬝ᵥ negativeChargeBifundamentalCoords w 0) = 0 := by
    have := (Fact.out : ComplexMomentMapIdentities).2.2.2.2.2.1 (fun i => w (.inl i))
    rw [show bifundamentalMomentCircle (fun i => w (.inl i)) = fun _ => 0 from funext z0, complexMoment_zero] at this
    exact this.symm
  obtain ⟨dA, dB, dC, dD⟩ := eq_zero_of_complex_linear_system _ _ _ _ hcx h0c
  have e4 : ∀ j, ∑ k, (realMomentVector (fun a => positiveChargeBifundamentalCoords w a k) j + realMomentVector (fun a => negativeChargeBifundamentalCoords w a k) j) = 0 := fun j => by
    have := (Fact.out : RealMomentMapIdentities).2.2.2.1 (fun i => w (.inl i)) j
    rw [z1] at this
    have h : ∑ k, (realMomentVector (fun a => bifundamentalPositiveCharge (fun i => w (.inl i)) a k) j + realMomentVector (fun a => bifundamentalNegativeCharge (fun i => w (.inl i)) a k) j) = 0 := by
      linarith
    exact h
  have e5 : ∑ k, ∑ a, (‖negativeChargeBifundamentalCoords w a k‖ ^ 2 - ‖positiveChargeBifundamentalCoords w a k‖ ^ 2) = 0 := by
    have := (Fact.out : RealMomentMapIdentities).2.2.2.2.1 (fun i => w (.inl i))
    rw [z0] at this
    have h : ∑ k, ∑ a, (‖bifundamentalNegativeCharge (fun i => w (.inl i)) a k‖ ^ 2 - ‖bifundamentalPositiveCharge (fun i => w (.inl i)) a k‖ ^ 2) = 0 := by
      linarith
    exact h
  have eX : ∑ a, (‖negativeChargeDoubletCoords w a‖ ^ 2 - ‖positiveChargeDoubletCoords w a‖ ^ 2) = 0 := by
    have := ((Fact.out : RealMomentMapIdentities).2.2.1 (fun b => w (.inr b))).1
    rw [zX] at this
    have h : ∑ a, (‖negativeChargePart (fun b => w (.inr b)) a‖ ^ 2 - ‖positiveChargePart (fun b => w (.inr b)) a‖ ^ 2) = 0 := by linarith
    exact h
  have hv01 : ∑ k, negativeChargeBifundamentalCoords w 0 k * star (negativeChargeBifundamentalCoords w 1 k) = 0 := by
    have e1 := e4 1
    have e2 := e4 2
    have hr := congrArg Complex.re ho
    have hi := congrArg Complex.im ho
    simp [realMomentVector, Fin.sum_univ_three] at e1 e2 hr hi
    apply Complex.ext <;> simp [Fin.sum_univ_three] <;> linarith
  have hAD : complexNormSq (positiveChargeBifundamentalCoords w 0) = complexNormSq (negativeChargeBifundamentalCoords w 1) := by
    have e0 := e4 0
    simp [realMomentVector, Fin.sum_univ_three] at e0
    simp [Fin.sum_univ_three, Fin.sum_univ_two] at e5
    unfold complexNormSq; simp [Fin.sum_univ_three]; linarith
  have hBC : complexNormSq (positiveChargeBifundamentalCoords w 1) = complexNormSq (negativeChargeBifundamentalCoords w 0) := by
    have e0 := e4 0
    simp [realMomentVector, Fin.sum_univ_three] at e0
    simp [Fin.sum_univ_three, Fin.sum_univ_two] at e5
    unfold complexNormSq; simp [Fin.sum_univ_three]; linarith
  have hxx : complexNormSq (positiveChargeDoubletCoords w) = complexNormSq (negativeChargeDoubletCoords w) := by
    simp [Fin.sum_univ_two] at eX
    unfold complexNormSq; simp [Fin.sum_univ_two]; linarith
  by_cases hB : complexNormSq (positiveChargeBifundamentalCoords w 1) = 0
  · have hu1 : positiveChargeBifundamentalCoords w 1 = 0 := eq_zero_of_complexNormSq_eq_zero hB
    have hv0 : negativeChargeBifundamentalCoords w 0 = 0 := eq_zero_of_complexNormSq_eq_zero (by rw [← hBC]; exact hB)
    refine ⟨positiveChargeBifundamentalCoords w 0, negativeChargeBifundamentalCoords w 1, positiveChargeDoubletCoords w, negativeChargeDoubletCoords w, dB, hAD, hx1, hx2, hxx, ?_, fun Λ => ?_, ?_⟩
    · rw [sq_norm_eq_sum_complexNormSq_coords, hu1, hv0, complexNormSq_zero]; ring
    · rw [momentMapExcess_eq_coords, sq_norm_eq_sum_complexNormSq_coords, hu1, hv0]; unfold rankOneMomentMapExcess; simp [complexNormSq_zero] <;> first | (congr 1; funext m; ring) | exact Finset.sum_congr rfl fun m _ => by ring
    · rw [quarticCrossInvariant_eq_coords, hu1, hv0]; unfold rankOneQuarticCrossInvariant; simp <;> first | (congr 1; funext m; ring) | exact Finset.sum_congr rfl fun m _ => by ring
  · by_cases hA : complexNormSq (positiveChargeBifundamentalCoords w 0) = 0
    · have hu0 : positiveChargeBifundamentalCoords w 0 = 0 := eq_zero_of_complexNormSq_eq_zero hA
      have hv1 : negativeChargeBifundamentalCoords w 1 = 0 := eq_zero_of_complexNormSq_eq_zero (by rw [← hAD]; exact hA)
      refine ⟨positiveChargeBifundamentalCoords w 1, -negativeChargeBifundamentalCoords w 0, positiveChargeDoubletCoords w, negativeChargeDoubletCoords w, by rw [dotProduct_neg, dC, neg_zero], by rw [complexNormSq_neg]; exact hBC,
        hx1, hx2, hxx, ?_, fun Λ => ?_, ?_⟩
      · rw [sq_norm_eq_sum_complexNormSq_coords, hu0, hv1, complexNormSq_zero, complexNormSq_neg]; ring
      · rw [momentMapExcess_eq_coords, sq_norm_eq_sum_complexNormSq_coords, hu0, hv1]; unfold rankOneMomentMapExcess; simp [complexNormSq_zero, complexNormSq_neg] <;> first | (congr 1; funext m; ring) | exact Finset.sum_congr rfl fun m _ => by ring
      · rw [quarticCrossInvariant_eq_coords, hu0, hv1]; unfold rankOneQuarticCrossInvariant; simp <;> first | (congr 1; funext m; ring) | exact Finset.sum_congr rfl fun m _ => by ring
    · exfalso
      have hC : complexNormSq (negativeChargeBifundamentalCoords w 0) ≠ 0 := by rw [← hBC]; exact hB
      have hD : complexNormSq (negativeChargeBifundamentalCoords w 1) ≠ 0 := by rw [← hAD]; exact hA
      refine false_of_four_pairwise_orthogonal_ne_zero ![positiveChargeBifundamentalCoords w 0, positiveChargeBifundamentalCoords w 1, fun k => star (negativeChargeBifundamentalCoords w 0 k), fun k => star (negativeChargeBifundamentalCoords w 1 k)] (fun i h0 => ?_)
        (fun i j hij => ?_)
      · have hc := congrArg complexNormSq h0
        rw [complexNormSq_zero] at hc
        fin_cases i
        · exact hA hc
        · exact hB hc
        · change complexNormSq (fun k => star (negativeChargeBifundamentalCoords w 0 k)) = 0 at hc
          rw [complexNormSq_star] at hc; exact hC hc
        · change complexNormSq (fun k => star (negativeChargeBifundamentalCoords w 1 k)) = 0 at hc
          rw [complexNormSq_star] at hc; exact hD hc
      · have hos := congrArg star ho
        have hvs := congrArg star hv01
        have dAs := congrArg star dA
        have dBs := congrArg star dB
        have dCs := congrArg star dC
        have dStarD := congrArg star dD
        simp [dotProduct, Fin.sum_univ_three] at ho hv01 dA dB dC dD hos hvs dAs dBs dCs dStarD
        fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three] at hij ⊢ <;>
          first
          | linear_combination ho | linear_combination hos | linear_combination hv01 | linear_combination hvs
          | linear_combination dA | linear_combination dAs | linear_combination dB | linear_combination dBs
          | linear_combination dC | linear_combination dCs | linear_combination dD | linear_combination dStarD

end SecondRepComplexCoordinates
end MonopoleEquations
