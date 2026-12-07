import MonopoleEquations.ControlledCharts.TubeCoordinateChanges
open scoped Topology Real ComplexConjugate
open Set Metric Filter FourManifoldQuotient MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.GluingDepthEstimates
namespace GluingHypotheses
variable {c : ConstantChoice} {g : GluingData} {CN CH : ℝ} (H : GluingHypotheses c g CN CH)
include H

lemma lt_scaledLogNormRadius_verticalInv_verticalInvDeck {u u' : ComplexTwoSpace} (hu : u ∈ g.middlePieceAwayFromCorners) (hS : IsShallow c (5 / 4 * g.depth) u) (hu' : u' ∈ genericLocus)
    (hcl : ∀ D, |Real.log (c.lengthOffset + c.depth D u') - Real.log (c.lengthOffset + c.depth D u)| ≤ 1 / 10 ^ 5)
    (p' : ComplexTwoSpace) (hp' : p' ∈ tubeDomain c.parameters .verticalInv) (ht : tubeChart c.parameters .verticalInv p' = u') (hT : u' ∈ tube c.parameters .verticalInvDeck)
    (hsec : ∀ p ∈ tubeDomain c.parameters .verticalInv, tubeChart c.parameters .verticalInv p = u → u ∈ tube c.parameters .verticalInvDeck →
      35 ≤ g.scaledLogNormRadius (p.1 / (g.expNegTwoThirdsDepth : ℂ), localCoordAtOne p.2 / (g.expNegTwoThirdsDepth : ℂ))) :
    30 < g.scaledLogNormRadius (p'.1 / (g.expNegTwoThirdsDepth : ℂ), localCoordAtOne p'.2 / (g.expNegTwoThirdsDepth : ℂ)) := by
  refine H.lt_scaledLogNormRadius_of_coordChange (D := .verticalInv) (j := 2) hu hS hu' hcl rfl (fun p => (p.1 / (g.expNegTwoThirdsDepth : ℂ), localCoordAtOne p.2 / (g.expNegTwoThirdsDepth : ℂ)))
    (coordChangeNegBoth g.depth) ?_ (le_of_abs_coordChangeNegBoth_le H.depth_pos) (abs_coordChangeNegBoth_sub_le g.depth) hsec p' hp' ht ?_
  · intro p hp1 hb
    rw [endCoordinate_two_of_isVertical rfl] at hb; rw [endDepth_of_isVertical rfl, endCoordinate_two_of_isVertical rfl]; simp only [coordChangeNegBoth]
    constructor
    · rw [logNorm_div hp1 (expNegTwoThirdsDepth_ne_zero g), logNorm_expNegTwoThirdsDepth]; ring
    · rw [logNorm_div hb (expNegTwoThirdsDepth_ne_zero g), logNorm_expNegTwoThirdsDepth]; ring
  · obtain ⟨r, hr, hrt⟩ := hT
    rw [endCoordinate_two_of_isVertical rfl]
    rcases (H.tubeOverlapsAtCorners .verticalInv .verticalInvDeck (by decide) p' hp' r hr).1 (ht.trans hrt.symm) with h | h
    · exact (h : False).elim
    · have h' : IsCornerIndexTwo c.parameters r p' := h
      exact localCoordAtOne_ne_zero (ne_zero_and_ne_one_of_mem_tubeDomain hp').2.2 (h'.2.1.trans H.cutoffRadius_lt_one)

lemma lt_scaledLogNormRadius_vertical_verticalDeck {u u' : ComplexTwoSpace} (hu : u ∈ g.middlePieceAwayFromCorners) (hS : IsShallow c (5 / 4 * g.depth) u) (hu' : u' ∈ genericLocus)
    (hcl : ∀ D, |Real.log (c.lengthOffset + c.depth D u') - Real.log (c.lengthOffset + c.depth D u)| ≤ 1 / 10 ^ 5)
    (p' : ComplexTwoSpace) (hp' : p' ∈ tubeDomain c.parameters .vertical) (ht : tubeChart c.parameters .vertical p' = u') (hT : u' ∈ tube c.parameters .verticalDeck)
    (hsec : ∀ p ∈ tubeDomain c.parameters .vertical, tubeChart c.parameters .vertical p = u → u ∈ tube c.parameters .verticalDeck →
      35 ≤ g.scaledLogNormRadius (p.1 / (g.expNegTwoThirdsDepth : ℂ), localCoordAtOne p.2 / (g.expNegTwoThirdsDepth : ℂ))) :
    30 < g.scaledLogNormRadius (p'.1 / (g.expNegTwoThirdsDepth : ℂ), localCoordAtOne p'.2 / (g.expNegTwoThirdsDepth : ℂ)) := by
  refine H.lt_scaledLogNormRadius_of_coordChange (D := .vertical) (j := 2) hu hS hu' hcl rfl (fun p => (p.1 / (g.expNegTwoThirdsDepth : ℂ), localCoordAtOne p.2 / (g.expNegTwoThirdsDepth : ℂ)))
    (coordChangeNegBoth g.depth) ?_ (le_of_abs_coordChangeNegBoth_le H.depth_pos) (abs_coordChangeNegBoth_sub_le g.depth) hsec p' hp' ht ?_
  · intro p hp1 hb
    rw [endCoordinate_two_of_isVertical rfl] at hb; rw [endDepth_of_isVertical rfl, endCoordinate_two_of_isVertical rfl]; simp only [coordChangeNegBoth]
    constructor
    · rw [logNorm_div hp1 (expNegTwoThirdsDepth_ne_zero g), logNorm_expNegTwoThirdsDepth]; ring
    · rw [logNorm_div hb (expNegTwoThirdsDepth_ne_zero g), logNorm_expNegTwoThirdsDepth]; ring
  · obtain ⟨r, hr, hrt⟩ := hT
    rw [endCoordinate_two_of_isVertical rfl]
    rcases (H.tubeOverlapsAtCorners .vertical .verticalDeck (by decide) p' hp' r hr).1 (ht.trans hrt.symm) with h | h
    · have h' : IsCornerIndexTwo c.parameters p' r := h
      exact localCoordAtOne_ne_zero (ne_zero_and_ne_one_of_mem_tubeDomain hp').2.2 (h'.1.trans H.cutoffRadius_lt_one)
    · exact (h : False).elim

lemma lt_scaledLogNormRadius_vertical_horizontalNegDeck {u u' : ComplexTwoSpace} (hu : u ∈ g.middlePieceAwayFromCorners) (hS : IsShallow c (5 / 4 * g.depth) u) (hu' : u' ∈ genericLocus)
    (hcl : ∀ D, |Real.log (c.lengthOffset + c.depth D u') - Real.log (c.lengthOffset + c.depth D u)| ≤ 1 / 10 ^ 5)
    (p' : ComplexTwoSpace) (hp' : p' ∈ tubeDomain c.parameters .vertical) (ht : tubeChart c.parameters .vertical p' = u') (hT : u' ∈ tube c.parameters .horizontalNegDeck)
    (hsec : ∀ p ∈ tubeDomain c.parameters .vertical, tubeChart c.parameters .vertical p = u → u ∈ tube c.parameters .horizontalNegDeck →
      35 ≤ g.scaledLogNormRadius (-(g.expNegDepth:ℂ) / ((g.expNegTwoThirdsDepth:ℂ) * p.1), (g.expNegDepth:ℂ)^2 / ((g.expNegTwoThirdsDepth:ℂ) * p.1^2 * transitionAtZero p.2))) :
    30 < g.scaledLogNormRadius (-(g.expNegDepth:ℂ) / ((g.expNegTwoThirdsDepth:ℂ) * p'.1), (g.expNegDepth:ℂ)^2 / ((g.expNegTwoThirdsDepth:ℂ) * p'.1^2 * transitionAtZero p'.2)) := by
  refine H.lt_scaledLogNormRadius_of_coordChange (D := .vertical) (j := 0) hu hS hu' hcl rfl
    (fun p => (-(g.expNegDepth:ℂ) / ((g.expNegTwoThirdsDepth:ℂ) * p.1), (g.expNegDepth:ℂ)^2 / ((g.expNegTwoThirdsDepth:ℂ) * p.1^2 * transitionAtZero p.2)))
    (coordChangeShear g.depth) ?_ (le_of_abs_coordChangeShear_le H.depth_pos (by decide)) (abs_coordChangeShear_sub_le g.depth) hsec p' hp' ht ?_
  · intro p hp1 hb
    rw [endCoordinate_zero_of_isVertical rfl] at hb; rw [endDepth_of_isVertical rfl, endCoordinate_zero_of_isVertical rfl]; simp only [coordChangeShear]
    have hQp := mul_ne_zero (expNegTwoThirdsDepth_ne_zero g) (pow_ne_zero 2 hp1)
    constructor
    · rw [logNorm_div (neg_ne_zero.2 (expNegDepth_ne_zero g)) (mul_ne_zero (expNegTwoThirdsDepth_ne_zero g) hp1), logNorm_neg, logNorm_mul (expNegTwoThirdsDepth_ne_zero g) hp1, logNorm_expNegDepth, logNorm_expNegTwoThirdsDepth]
      ring
    · rw [logNorm_div (pow_ne_zero 2 (expNegDepth_ne_zero g)) (mul_ne_zero hQp hb), logNorm_pow, logNorm_mul hQp hb,
        logNorm_mul (expNegTwoThirdsDepth_ne_zero g) (pow_ne_zero 2 hp1), logNorm_pow, logNorm_expNegDepth, logNorm_expNegTwoThirdsDepth]
      push_cast; ring
  · obtain ⟨r, hr, hrt⟩ := hT
    rw [endCoordinate_zero_of_isVertical rfl]
    rcases (H.tubeOverlapsAtCorners .vertical .horizontalNegDeck (by decide) p' hp' r hr).1 (ht.trans hrt.symm) with h | h
    · exact (h : False).elim
    · have h' : IsCornerInfinityZero r p' := h
      obtain ⟨hr1, hr2, -⟩ := ne_zero_and_ne_one_of_mem_tubeDomain hr
      rw [h'.2]; exact neg_ne_zero.2 (mul_ne_zero hr1 hr2)

lemma lt_scaledLogNormRadius_verticalInv_horizontal {u u' : ComplexTwoSpace} (hu : u ∈ g.middlePieceAwayFromCorners) (hS : IsShallow c (5 / 4 * g.depth) u) (hu' : u' ∈ genericLocus)
    (hcl : ∀ D, |Real.log (c.lengthOffset + c.depth D u') - Real.log (c.lengthOffset + c.depth D u)| ≤ 1 / 10 ^ 5)
    (p' : ComplexTwoSpace) (hp' : p' ∈ tubeDomain c.parameters .verticalInv) (ht : tubeChart c.parameters .verticalInv p' = u') (hT : u' ∈ tube c.parameters .horizontal)
    (hsec : ∀ p ∈ tubeDomain c.parameters .verticalInv, tubeChart c.parameters .verticalInv p = u → u ∈ tube c.parameters .horizontal →
      35 ≤ g.scaledLogNormRadius (-(g.expNegDepth:ℂ) / ((g.expNegTwoThirdsDepth:ℂ) * conj p.1), -conj (transitionAtZero p.2) / (g.expNegTwoThirdsDepth:ℂ))) :
    30 < g.scaledLogNormRadius (-(g.expNegDepth:ℂ) / ((g.expNegTwoThirdsDepth:ℂ) * conj p'.1), -conj (transitionAtZero p'.2) / (g.expNegTwoThirdsDepth:ℂ)) := by
  refine H.lt_scaledLogNormRadius_of_coordChange (D := .verticalInv) (j := 0) hu hS hu' hcl rfl
    (fun p => (-(g.expNegDepth:ℂ) / ((g.expNegTwoThirdsDepth:ℂ) * conj p.1), -conj (transitionAtZero p.2) / (g.expNegTwoThirdsDepth:ℂ)))
    (coordChangeNegSnd g.depth) ?_ (le_of_abs_coordChangeNegSnd_le H.depth_pos (by decide)) (abs_coordChangeNegSnd_sub_le g.depth) hsec p' hp' ht ?_
  · intro p hp1 hb
    rw [endCoordinate_zero_of_isVertical rfl] at hb; rw [endDepth_of_isVertical rfl, endCoordinate_zero_of_isVertical rfl]; simp only [coordChangeNegSnd]
    have hc1 : conj p.1 ≠ 0 := (map_ne_zero _).2 hp1
    have hcv : conj (transitionAtZero p.2) ≠ 0 := (map_ne_zero _).2 hb
    constructor
    · rw [logNorm_div (neg_ne_zero.2 (expNegDepth_ne_zero g)) (mul_ne_zero (expNegTwoThirdsDepth_ne_zero g) hc1), logNorm_neg, logNorm_mul (expNegTwoThirdsDepth_ne_zero g) hc1, logNorm_expNegDepth, logNorm_expNegTwoThirdsDepth,
        logNorm_conj]
      ring
    · rw [logNorm_div (neg_ne_zero.2 hcv) (expNegTwoThirdsDepth_ne_zero g), logNorm_neg, logNorm_conj, logNorm_expNegTwoThirdsDepth]; ring
  · obtain ⟨r, hr, hrt⟩ := hT
    rw [endCoordinate_zero_of_isVertical rfl]
    rcases (H.tubeOverlapsAtCorners .verticalInv .horizontal (by decide) p' hp' r hr).1 (ht.trans hrt.symm) with h | h
    · exact (h : False).elim
    · have h' : IsCornerInfinityZero r p' := h
      obtain ⟨hr1, hr2, -⟩ := ne_zero_and_ne_one_of_mem_tubeDomain hr
      rw [h'.2]; exact neg_ne_zero.2 (mul_ne_zero hr1 hr2)

end GluingHypotheses
end MonopoleEquations.GluingDepthEstimates
