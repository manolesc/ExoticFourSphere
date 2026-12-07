import MonopoleEquations.QuotientGluingModel.InfinityCornerEstimates

open Set Complex FourManifoldQuotient MonopoleEquations.BubbleGluing

noncomputable section
namespace MonopoleEquations.InfinityCornerTubeCharts

variable {k : Parameters}

lemma verticalTubeChart_location_of_mem (h : InfinityCornerEstimates k) (p' : ComplexTwoSpace) (hp' : p' ∈ verticalTubeDomain k) : verticalTubeChart k p' ∈ genericLocus ∧ ‖p'.1‖ < 1/100 * k.cutoffRadius ^ 2 ∧
    rulingCoordinate (verticalTubeChart k p') = k.tubeShear p'.1 p'.2 ∧ ‖rulingCoordinate (deckInvolution (verticalTubeChart k p')) - 1‖ < 1/100 * k.cutoffRadius := by
  obtain ⟨e, hd⟩ := h.verticalTubeEqRescaledChart k (cutoffRadius_pos h) (by have := cutoffRadius_lt h; linarith) p' hp'.2.2.2
  have := h.verticalTube_bounds _ (hd.1 hp')
  rw [← e, verticalTubeChart_fst] at this
  exact this

lemma lt_norm_of_inv_norm_lt (X : ℂ) (hX : X ≠ 0) (h : ‖X‖⁻¹ < 1/1000000) : 1000000 < ‖X‖ := by
  have hp : 0 < ‖X‖ := norm_pos_iff.2 hX
  have := mul_inv_cancel₀ hp.ne'
  nlinarith

lemma isCornerInfinityZero_of_verticalTubeChart_eq (h : InfinityCornerEstimates k) (p : ComplexTwoSpace) (hp : p ∈ horizontalTubeDomain k) (p' : ComplexTwoSpace) (hp' : p' ∈ verticalTubeDomain k)
    (heq : verticalTubeChart k p' = negInversionSymmetry (horizontalTubeChart k p)) : IsCornerInfinityZero p p' := by
  obtain ⟨uM, -, hz, hnB⟩ := h.horizontalTubeChart_bounds p hp
  obtain ⟨-, hx, hG, -⟩ := verticalTubeChart_location_of_mem h p' hp'
  have hf : rulingCoordinate (verticalTubeChart k p') = 1 - 2 / (2 - horizontalZCoord k p) := by
    rw [heq, rulingCoordinate_negInversionSymmetry _ uM]; rfl
  have hdl := hundredth_mul_cutoffRadius_sq_le h
  have hz1 : ‖horizontalZCoord k p‖ ≤ 1 := by linarith
  have hsm := norm_one_sub_two_div_two_sub_le _ hz1
  have hfsmall : ‖p'.2‖ ≤ 1/2 := by
    have h1 := h.norm_tubeShear_sub_le p'.1 p'.2 (hx.trans (hundredth_mul_cutoffRadius_sq_lt h))
    rw [← hG, hf] at h1
    have h2 : ‖p'.2‖ ≤ ‖1 - 2 / (2 - horizontalZCoord k p)‖ + ‖1 - 2 / (2 - horizontalZCoord k p) - p'.2‖ := by
      calc ‖p'.2‖ = ‖(1 - 2 / (2 - horizontalZCoord k p)) - (1 - 2 / (2 - horizontalZCoord k p) - p'.2)‖ := by ring_nf
        _ ≤ _ := norm_sub_le _ _
    linarith
  have hchif := cutoffNearOne_eq_zero_of_norm_le_half h _ hfsmall
  have hGf : k.tubeShear p'.1 p'.2 = p'.2 := by
    simp only [Parameters.tubeShear, hchif, Complex.ofReal_zero, zero_mul, add_zero, sub_zero]; ring
  have hfeq : p'.2 = 1 - 2 / (2 - horizontalZCoord k p) := by rw [← hGf, ← hG, hf]
  have h1 : p'.1 = -(horizontalTubeChart k p).1⁻¹ := by rw [← verticalTubeChart_fst k p', heq, negInversionSymmetry_eq_of_mem _ uM]
  have hXbig : 1000000 < ‖(horizontalTubeChart k p).1‖ := by
    apply lt_norm_of_inv_norm_lt _ uM.1
    rw [h1, norm_neg, norm_inv] at hx
    linarith
  have hX2 : ‖(horizontalTubeChart k p).1‖ ≤ ‖p.2‖ * 2 := by
    show ‖p.2 * (1 - k.cutoffNearOne p.2 * horizontalZCoord k p / 2)‖ ≤ _
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have hc := norm_cutoffNearOne_le_one h p.2
    calc ‖1 - (k.cutoffNearOne p.2 : ℂ) * horizontalZCoord k p / 2‖ ≤ ‖(1 : ℂ)‖ + ‖(k.cutoffNearOne p.2 : ℂ) * horizontalZCoord k p / 2‖ :=
          norm_sub_le _ _
      _ ≤ 2 := by
          rw [norm_div, norm_mul]; simp only [norm_one, Complex.norm_ofNat]
          have := mul_le_mul hc hz1 (norm_nonneg _) zero_le_one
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
  have hz' : horizontalZCoord k p = 4 * (p.1 * p.2) / (2 + p.1 * p.2) := by
    simp only [horizontalZCoord, hBH]; congr 1 <;> ring
  refine ⟨by rw [h1, hXw], ?_⟩
  rw [hfeq, hz']
  exact transitionAtZero_one_sub_two_div_eq_neg _ hm

end MonopoleEquations.InfinityCornerTubeCharts
