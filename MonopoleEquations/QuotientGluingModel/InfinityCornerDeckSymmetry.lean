import MonopoleEquations.QuotientGluingModel.InfinityCornerVerticalChart

open Set Complex FourManifoldQuotient MonopoleEquations.BubbleGluing

noncomputable section
namespace MonopoleEquations.InfinityCornerTubeCharts

variable {k : Parameters}

lemma verticalTubeChart_eq_of_isCornerInfinityZero (h : InfinityCornerEstimates k) (p : ComplexTwoSpace) (hp : p ∈ horizontalTubeDomain k) (p' : ComplexTwoSpace) (hp' : p' ∈ verticalTubeDomain k)
    (hc : IsCornerInfinityZero p p') : verticalTubeChart k p' = negInversionSymmetry (horizontalTubeChart k p) := by
  obtain ⟨uM, -, -, hnB⟩ := h.horizontalTubeChart_bounds p hp
  obtain ⟨-, hx, -, -⟩ := verticalTubeChart_location_of_mem h p' hp'
  have hw : p.2 ≠ 0 := hp.2.2.1
  have hdl := hundredth_mul_cutoffRadius_sq_le h
  have hwbig : 1000000 < ‖p.2‖ := by
    apply lt_norm_of_inv_norm_lt _ hw
    rw [hc.1, norm_neg, norm_inv] at hx
    linarith
  have hw4 : 4 ≤ ‖p.2‖ := by linarith
  have hchiw := cutoffNearOne_eq_zero_of_two_le_norm h p.2 (by linarith)
  have hXw : (horizontalTubeChart k p).1 = p.2 := by
    show p.2 * (1 - k.cutoffNearOne p.2 * horizontalZCoord k p / 2) = p.2
    rw [hchiw]; simp
  have hBH : horizontalCoefficient k p.2 = -p.2 := by
    simp only [horizontalCoefficient, hchiw, Complex.ofReal_zero, sub_zero, one_mul, zero_mul, add_zero]
    exact h.basicCutoffProperties.cutoffOneSub_eq_neg_of_le_norm _ hw4
  have hm : ‖p.1 * p.2‖ < 1/100 := by
    rw [hBH, mul_neg, norm_neg] at hnB; exact hnB
  have hm0 : p.1 * p.2 ≠ 0 := mul_ne_zero hp.1 hw
  have hz' : horizontalZCoord k p = 4 * (p.1 * p.2) / (2 + p.1 * p.2) := by
    simp only [horizontalZCoord, hBH]; congr 1 <;> ring
  obtain ⟨hfeq, hsnd⟩ := eq_of_transitionAtZero_eq_neg p.2 (p.1 * p.2) p'.2 hw hm0 hm hc.2
  have hm' : ‖p.1‖ * ‖p.2‖ < 1/100 := by rw [← norm_mul]; exact hm
  have hfsmall : ‖p'.2‖ ≤ 1/2 := by
    have h2m : 1 ≤ ‖2 - p.1 * p.2‖ := by
      have := norm_sub_norm_le (2 : ℂ) (p.1 * p.2); simp at this; linarith
    rw [hfeq]
    calc ‖-2 * (p.1 * p.2) / (2 - p.1 * p.2)‖ ≤ ‖-2 * (p.1 * p.2)‖ := by
          rw [norm_div]; exact div_le_self (norm_nonneg _) h2m
      _ ≤ 1/2 := by rw [norm_mul]; simp; linarith
  have hchif := cutoffNearOne_eq_zero_of_norm_le_half h _ hfsmall
  have hS : (horizontalTubeChart k p).2 = 2 / (2 - 4 * (p.1 * p.2) / (2 + p.1 * p.2)) := by
    show 2 / (2 - horizontalZCoord k p) = _; rw [hz']
  have hvert : (verticalTubeChart k p').2 = -2 * (2 * (1 - p'.2)) / (-p.2⁻¹ * (4 * p'.2)) := by
    show -2 * (2 * (1 - p'.2) - (k.cutoffNearOne p'.2 : ℂ) * p'.1 * (1 + p'.2)) /
      (p'.1 * (4 * p'.2 + (k.cutoffNearOne p'.2 : ℂ) * p'.1 * (1 + p'.2))) = _
    rw [hchif, hc.1]
    simp only [Complex.ofReal_zero, zero_mul, sub_zero, add_zero]
  rw [negInversionSymmetry_eq_of_mem _ uM]
  refine Prod.ext ?_ ?_
  · dsimp only; rw [verticalTubeChart_fst, hc.1, hXw]
  · dsimp only; rw [hvert, hXw, hS]; exact hsnd

lemma horizontalTubeChart_ne_negInversionSymmetry (h : InfinityCornerEstimates k) (p : ComplexTwoSpace) (hp : p ∈ horizontalTubeDomain k) (p' : ComplexTwoSpace) (hp' : p' ∈ verticalTubeDomain k) :
    horizontalTubeChart k p ≠ negInversionSymmetry (verticalTubeChart k p') := by
  intro heq
  obtain ⟨uM, -, hz, -⟩ := h.horizontalTubeChart_bounds p hp
  obtain ⟨vM, -, -, hd⟩ := verticalTubeChart_location_of_mem h p' hp'
  have e : negInversionSymmetry (horizontalTubeChart k p) = deckInvolution (verticalTubeChart k p') := by rw [heq]; exact (h.isOrderFourSymmetry.sq_eq_deckInvolution _ vM).1
  rw [← e, rulingCoordinate_negInversionSymmetry _ uM] at hd
  have hdl := hundredth_mul_cutoffRadius_sq_le h
  have hsm := norm_one_sub_two_div_two_sub_le (horizontalZCoord k p) (by linarith)
  have hS : (horizontalTubeChart k p).2 = 2 / (2 - horizontalZCoord k p) := rfl
  rw [hS] at hd
  have h2 : ‖(1 : ℂ)‖ ≤ ‖1 - 2 / (2 - horizontalZCoord k p)‖ + ‖1 - 2 / (2 - horizontalZCoord k p) - 1‖ := by
    calc ‖(1 : ℂ)‖ = ‖(1 - 2 / (2 - horizontalZCoord k p)) - (1 - 2 / (2 - horizontalZCoord k p) - 1)‖ := by ring_nf
      _ ≤ _ := norm_sub_le _ _
  have := cutoffRadius_lt h
  simp only [norm_one] at h2
  linarith

lemma horizontalTubeChart_eq_symm_deck_iff (h : InfinityCornerEstimates k) (p : ComplexTwoSpace) (hp : p ∈ horizontalTubeDomain k) (p' : ComplexTwoSpace) (hp' : p' ∈ verticalTubeDomain k) :
    horizontalTubeChart k p = negInversionSymmetry (deckInvolution (verticalTubeChart k p')) ↔ verticalTubeChart k p' = negInversionSymmetry (horizontalTubeChart k p) := by
  have uM := (h.horizontalTubeChart_bounds p hp).1
  have vM := (verticalTubeChart_location_of_mem h p' hp').1
  constructor
  · intro heq
    have e1 : horizontalTubeChart k p = deckInvolution (negInversionSymmetry (verticalTubeChart k p')) := by rw [heq, (h.isOrderFourSymmetry.sq_eq_deckInvolution _ vM).2.1]
    rw [e1, (h.isOrderFourSymmetry.sq_eq_deckInvolution _ (h.isOrderFourSymmetry.mapsTo vM)).2.1, (h.isOrderFourSymmetry.sq_eq_deckInvolution _ vM).1, (h.isOrderFourSymmetry.sq_eq_deckInvolution _ vM).2.2]
  · intro heq
    rw [heq, (h.isOrderFourSymmetry.sq_eq_deckInvolution _ (h.isOrderFourSymmetry.mapsTo uM)).2.1, (h.isOrderFourSymmetry.sq_eq_deckInvolution _ uM).1, (h.isOrderFourSymmetry.sq_eq_deckInvolution _ uM).2.2]

lemma tubePairOverlapsAtCorners_horizontal_verticalInv (h : InfinityCornerEstimates k) : TubePairOverlapsAtCorners k .horizontal .verticalInv ∧ TubePairOverlapsAtCorners k .horizontal .verticalInvDeck := by
  refine ⟨fun p hp p' hp' => ?_, fun p hp p' hp' => ?_⟩
  · show horizontalTubeChart k p = negInversionSymmetry (deckInvolution (verticalTubeChart k p')) ↔ IsCornerInfinityZero p p' ∨ False
    rw [or_false, horizontalTubeChart_eq_symm_deck_iff h p hp p' hp']
    exact ⟨isCornerInfinityZero_of_verticalTubeChart_eq h p hp p' hp', verticalTubeChart_eq_of_isCornerInfinityZero h p hp p' hp'⟩
  · show horizontalTubeChart k p = negInversionSymmetry (verticalTubeChart k p') ↔ False ∨ False
    rw [or_false, iff_false]
    exact horizontalTubeChart_ne_negInversionSymmetry h p hp p' hp'

end MonopoleEquations.InfinityCornerTubeCharts
