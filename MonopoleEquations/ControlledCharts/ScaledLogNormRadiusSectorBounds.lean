import MonopoleEquations.ControlledCharts.ScaledLogNormRadiusVerticalBounds
open scoped Topology Real ComplexConjugate
open Set Metric Filter FourManifoldQuotient MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.GluingDepthEstimates
namespace GluingHypotheses
variable {c : ConstantChoice} {g : GluingData} {CN CH : ℝ} (H : GluingHypotheses c g CN CH)
include H

lemma lt_scaledLogNormRadius_verticalDeck_horizontalNeg {u u' : ComplexTwoSpace} (hu : u ∈ g.middlePieceAwayFromCorners) (hS : IsShallow c (5 / 4 * g.depth) u) (hu' : u' ∈ genericLocus)
    (hcl : ∀ D, |Real.log (c.lengthOffset + c.depth D u') - Real.log (c.lengthOffset + c.depth D u)| ≤ 1 / 10 ^ 5)
    (p' : ComplexTwoSpace) (hp' : p' ∈ tubeDomain c.parameters .verticalDeck) (ht : tubeChart c.parameters .verticalDeck p' = u') (hT : u' ∈ tube c.parameters .horizontalNeg)
    (hsec : ∀ p ∈ tubeDomain c.parameters .verticalDeck, tubeChart c.parameters .verticalDeck p = u → u ∈ tube c.parameters .horizontalNeg →
      35 ≤ g.scaledLogNormRadius (-(g.expNegDepth:ℂ) / ((g.expNegTwoThirdsDepth:ℂ) * conj p.1), -(g.expNegDepth:ℂ)^2 / ((g.expNegTwoThirdsDepth:ℂ) * conj p.1^2 * conj (transitionAtZero p.2)))) :
    30 < g.scaledLogNormRadius (-(g.expNegDepth:ℂ) / ((g.expNegTwoThirdsDepth:ℂ) * conj p'.1), -(g.expNegDepth:ℂ)^2 / ((g.expNegTwoThirdsDepth:ℂ) * conj p'.1^2 * conj (transitionAtZero p'.2))) := by
  refine H.lt_scaledLogNormRadius_of_coordChange (D := .verticalDeck) (j := 0) hu hS hu' hcl rfl
    (fun p => (-(g.expNegDepth:ℂ) / ((g.expNegTwoThirdsDepth:ℂ) * conj p.1), -(g.expNegDepth:ℂ)^2 / ((g.expNegTwoThirdsDepth:ℂ) * conj p.1^2 * conj (transitionAtZero p.2))))
    (coordChangeShear g.depth) ?_ (le_of_abs_coordChangeShear_le H.depth_pos (by decide)) (abs_coordChangeShear_sub_le g.depth) hsec p' hp' ht ?_
  · intro p hp1 hb
    rw [endCoordinate_zero_of_isVertical rfl] at hb; rw [endDepth_of_isVertical rfl, endCoordinate_zero_of_isVertical rfl]; simp only [coordChangeShear]
    have hc1 : conj p.1 ≠ 0 := (map_ne_zero _).2 hp1
    have hcv : conj (transitionAtZero p.2) ≠ 0 := (map_ne_zero _).2 hb
    have hQp := mul_ne_zero (expNegTwoThirdsDepth_ne_zero g) (pow_ne_zero 2 hc1)
    constructor
    · rw [logNorm_div (neg_ne_zero.2 (expNegDepth_ne_zero g)) (mul_ne_zero (expNegTwoThirdsDepth_ne_zero g) hc1), logNorm_neg, logNorm_mul (expNegTwoThirdsDepth_ne_zero g) hc1, logNorm_expNegDepth, logNorm_expNegTwoThirdsDepth,
        logNorm_conj]
      ring
    · rw [logNorm_div (neg_ne_zero.2 (pow_ne_zero 2 (expNegDepth_ne_zero g))) (mul_ne_zero hQp hcv), logNorm_neg, logNorm_pow,
        logNorm_mul hQp hcv, logNorm_mul (expNegTwoThirdsDepth_ne_zero g) (pow_ne_zero 2 hc1), logNorm_pow, logNorm_conj, logNorm_conj, logNorm_expNegDepth, logNorm_expNegTwoThirdsDepth]
      push_cast; ring
  · obtain ⟨r, hr, hrt⟩ := hT
    rw [endCoordinate_zero_of_isVertical rfl]
    rcases (H.tubeOverlapsAtCorners .verticalDeck .horizontalNeg (by decide) p' hp' r hr).1 (ht.trans hrt.symm) with h | h
    · exact (h : False).elim
    · have h' : IsCornerInfinityZero r p' := h
      obtain ⟨hr1, hr2, -⟩ := ne_zero_and_ne_one_of_mem_tubeDomain hr
      rw [h'.2]; exact neg_ne_zero.2 (mul_ne_zero hr1 hr2)

lemma lt_scaledLogNormRadius_verticalInvDeck_horizontalNeg {u u' : ComplexTwoSpace} (hu : u ∈ g.middlePieceAwayFromCorners) (hS : IsShallow c (5 / 4 * g.depth) u) (hu' : u' ∈ genericLocus)
    (hcl : ∀ D, |Real.log (c.lengthOffset + c.depth D u') - Real.log (c.lengthOffset + c.depth D u)| ≤ 1 / 10 ^ 5)
    (p' : ComplexTwoSpace) (hp' : p' ∈ tubeDomain c.parameters .verticalInvDeck) (ht : tubeChart c.parameters .verticalInvDeck p' = u') (hT : u' ∈ tube c.parameters .horizontalNeg)
    (hsec : ∀ p ∈ tubeDomain c.parameters .verticalInvDeck, tubeChart c.parameters .verticalInvDeck p = u → u ∈ tube c.parameters .horizontalNeg →
      35 ≤ g.scaledLogNormRadius (-(g.expNegDepth:ℂ) / ((g.expNegTwoThirdsDepth:ℂ) * p.1), -transitionAtInfinity p.2 / (g.expNegTwoThirdsDepth:ℂ))) :
    30 < g.scaledLogNormRadius (-(g.expNegDepth:ℂ) / ((g.expNegTwoThirdsDepth:ℂ) * p'.1), -transitionAtInfinity p'.2 / (g.expNegTwoThirdsDepth:ℂ)) := by
  refine H.lt_scaledLogNormRadius_of_coordChange (D := .verticalInvDeck) (j := 1) hu hS hu' hcl rfl
    (fun p => (-(g.expNegDepth:ℂ) / ((g.expNegTwoThirdsDepth:ℂ) * p.1), -transitionAtInfinity p.2 / (g.expNegTwoThirdsDepth:ℂ)))
    (coordChangeNegSnd g.depth) ?_ (le_of_abs_coordChangeNegSnd_le H.depth_pos (by decide)) (abs_coordChangeNegSnd_sub_le g.depth) hsec p' hp' ht ?_
  · intro p hp1 hb
    rw [endCoordinate_one_of_isVertical rfl] at hb; rw [endDepth_of_isVertical rfl, endCoordinate_one_of_isVertical rfl]; simp only [coordChangeNegSnd]
    constructor
    · rw [logNorm_div (neg_ne_zero.2 (expNegDepth_ne_zero g)) (mul_ne_zero (expNegTwoThirdsDepth_ne_zero g) hp1), logNorm_neg, logNorm_mul (expNegTwoThirdsDepth_ne_zero g) hp1, logNorm_expNegDepth, logNorm_expNegTwoThirdsDepth]
      ring
    · rw [logNorm_div (neg_ne_zero.2 hb) (expNegTwoThirdsDepth_ne_zero g), logNorm_neg, logNorm_expNegTwoThirdsDepth]; ring
  · obtain ⟨r, hr, hrt⟩ := hT
    rw [endCoordinate_one_of_isVertical rfl]
    rcases (H.tubeOverlapsAtCorners .verticalInvDeck .horizontalNeg (by decide) p' hp' r hr).1 (ht.trans hrt.symm) with h | h
    · exact (h : False).elim
    · have h' : IsCornerZeroInfinity r p' := h
      obtain ⟨hr1, -, -⟩ := ne_zero_and_ne_one_of_mem_tubeDomain hr
      rw [← h'.1]; exact hr1

lemma lt_scaledLogNormRadius_of_inSector {u u' : ComplexTwoSpace} (hu : u ∈ g.middlePieceAwayFromCorners) (hS : IsShallow c (5 / 4 * g.depth) u) (hu' : u' ∈ genericLocus)
    (hcl : ∀ D, |Real.log (c.lengthOffset + c.depth D u') - Real.log (c.lengthOffset + c.depth D u)| ≤ 1 / 10 ^ 5)
    (i : Fin 6) (κ : ComplexTwoSpace) (hI : g.InSector i u' κ) : 30 < g.scaledLogNormRadius κ := by
  obtain ⟨hT, p', hp', ht, rfl⟩ := hI
  have hsec : ∀ p ∈ tubeDomain g.params (g.sectors i).chartFace, tubeChart g.params (g.sectors i).chartFace p = u → u ∈ tube g.params (g.sectors i).adjacentFace →
      35 ≤ g.scaledLogNormRadius ((g.sectors i).chart p) := fun p hp hpu hT' => hu.2 i _ ⟨hT', p, hp, hpu, rfl⟩
  rw [H.params_eq] at hT hp' ht hsec
  fin_cases i
  · exact H.lt_scaledLogNormRadius_verticalInv_verticalInvDeck hu hS hu' hcl p' hp' ht hT hsec
  · exact H.lt_scaledLogNormRadius_vertical_horizontalNegDeck hu hS hu' hcl p' hp' ht hT hsec
  · exact H.lt_scaledLogNormRadius_verticalInv_horizontal hu hS hu' hcl p' hp' ht hT hsec
  · exact H.lt_scaledLogNormRadius_vertical_verticalDeck hu hS hu' hcl p' hp' ht hT hsec
  · exact H.lt_scaledLogNormRadius_verticalDeck_horizontalNeg hu hS hu' hcl p' hp' ht hT hsec
  · exact H.lt_scaledLogNormRadius_verticalInvDeck_horizontalNeg hu hS hu' hcl p' hp' ht hT hsec

end GluingHypotheses
end MonopoleEquations.GluingDepthEstimates
