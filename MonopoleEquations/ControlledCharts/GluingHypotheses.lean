import MonopoleEquations.ControlledCharts.SmoothRampAndLogNorm
open scoped Topology Real ComplexConjugate
open Set Metric Filter FourManifoldQuotient MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.GluingDepthEstimates

structure GluingHypotheses (c : ConstantChoice) (g : GluingData) (CN CH : ℝ) : Prop where
  params_eq : g.params = c.parameters
  tubeErrorConst_nonneg : 0 ≤ CN
  heightBound_nonneg : 0 ≤ CH
  depthThreshold_nonneg : 0 ≤ depthThreshold c.parameters
  two_mul_depthThreshold_add_two_le_initialDepth : 2 * depthThreshold c.parameters + 2 ≤ c.initialDepth
  one_le_lengthOffset : 1 ≤ c.lengthOffset
  cutoffRadius_lt_one : c.parameters.cutoffRadius < 1
  sum_constants_le_depth : 10 ^ 7 * (c.lengthOffset + c.initialDepth + CN + CH + 1) ≤ g.depth
  depth_nonneg : ∀ D, ∀ u ∈ genericLocus, 0 ≤ c.depth D u
  exists_mem_deepLocus_of_le_depth : ∀ D, ∀ u ∈ genericLocus, 2 * c.initialDepth + 3 ≤ c.depth D u → ∃ p ∈ c.deepLocus D, tubeChart c.parameters D p = u
  exists_mem_tubeDomain_of_depth_ne_zero : ∀ D, ∀ u ∈ genericLocus, c.depth D u ≠ 0 → ∃ p ∈ tubeDomain c.parameters D, tubeChart c.parameters D p = u
  depth_tubeChart_eq_tubeLogWeight_of_mem_deepLocus : ∀ D, ∀ p ∈ c.deepLocus D, c.depth D (tubeChart c.parameters D p) = tubeLogWeight c.initialDepth D p ∧
    ∀ j, c.depth (neighborFace D j) (tubeChart c.parameters D p) = c.neighbourDepth D j p.2
  mem_tubeDomain_of_mem_deepLocus : ∀ D, ∀ p ∈ c.deepLocus D, p ∈ tubeDomain c.parameters D
  endDepth_le_two_of_depthThreshold_le : ∀ D (w : ℂ) (j j' : Fin 3), j ≠ j' → depthThreshold c.parameters ≤ endDepth D j w → endDepth D j' w ≤ 2
  abs_depth_tubeChart_sub_max_le : ∀ D, ∀ p ∈ tubeDomain c.parameters D, |c.depth D (tubeChart c.parameters D p) - max (tubeLogWeight c.initialDepth D p) 0| ≤ CN ∧
    ∀ j, |c.depth (neighborFace D j) (tubeChart c.parameters D p) - c.neighbourDepth D j p.2| ≤ CN
  heightOverBoundary_close : ∀ D, ∀ p ∈ g.normalizedTubeDomain D,
    |logNorm p.1 - heightOverBoundary g.depth D (tubeLogWeight c.initialDepth D (g.fromNormalized D p)) (fun j => c.neighbourDepth D j (g.fromNormalized D p).2)| ≤ CH
  exists_fromNormalized_eq : ∀ D, ∀ p ∈ tubeDomain c.parameters D, ∃ p' ∈ g.normalizedTubeDomain D, g.fromNormalized D p' = p
  tubeOverlapsAtCorners : TubeOverlapsAtCorners c.parameters

def depthChangeBound (c : ConstantChoice) (g : GluingData) (CH : ℝ) : ℝ := 2 * (c.lengthOffset + 5 / 4 * g.depth + (2 * c.initialDepth + 3 + 2 * CH)) / 10 ^ 5

namespace GluingHypotheses
variable {c : ConstantChoice} {g : GluingData} {CN CH : ℝ} (H : GluingHypotheses c g CN CH)
include H

lemma depth_pos : 0 < g.depth := by
  have := H.sum_constants_le_depth; have := H.one_le_lengthOffset; have := H.tubeErrorConst_nonneg; have := H.heightBound_nonneg; have := H.depthThreshold_nonneg
  have := H.two_mul_depthThreshold_add_two_le_initialDepth; nlinarith

lemma two_le_initialDepth : 2 ≤ c.initialDepth := by have := H.depthThreshold_nonneg; have := H.two_mul_depthThreshold_add_two_le_initialDepth; linarith

lemma depthThreshold_le_initialDepth : depthThreshold c.parameters ≤ c.initialDepth := by have := H.depthThreshold_nonneg; have := H.two_mul_depthThreshold_add_two_le_initialDepth; linarith

lemma neighbourDepth_nonneg (D : TubeFace) (j : Fin 3) (w : ℂ) : 0 ≤ c.neighbourDepth D j w := smoothRamp_nonneg (by linarith [H.two_le_initialDepth])

lemma neighbourDepth_eq_zero_of_ne_zero (D : TubeFace) (w : ℂ) : ∀ j j', j ≠ j' → c.neighbourDepth D j w ≠ 0 → c.neighbourDepth D j' w = 0 := by
  intro j j' hj h
  have h1 : c.initialDepth < endDepth D j w := lt_of_smoothRamp_ne_zero h
  have h2 := H.endDepth_le_two_of_depthThreshold_le D w j j' hj (by linarith [H.depthThreshold_le_initialDepth])
  exact smoothRamp_eq_zero_of_le (by linarith [H.two_le_initialDepth])

lemma neg_le_heightOverBoundary_of_deep {u : ComplexTwoSpace} (hu : u ∈ g.setOfLogRadiusGe 0) {D : TubeFace} (hl : 2 * c.initialDepth + 3 ≤ c.depth D u) :
    -CH ≤ heightOverBoundary g.depth D (c.depth D u) (fun j => c.depth (neighborFace D j) u) := by
  obtain ⟨p, hpD, hpu⟩ := H.exists_mem_deepLocus_of_le_depth D u hu.1 hl
  obtain ⟨p', hp', hnp⟩ := H.exists_fromNormalized_eq D p (H.mem_tubeDomain_of_mem_deepLocus D p hpD)
  have ht : g.normalizedTubeChart D p' = u := by simp only [GluingData.normalizedTubeChart, hnp, H.params_eq, hpu]
  have h0 : 0 ≤ logNorm p'.1 := (scaledLogNorm_nonneg_iff g H.depth_pos _).1 (hu.2 D p' hp' ht)
  have hh := H.heightOverBoundary_close D p' hp'
  rw [hnp] at hh
  obtain ⟨e1, e2⟩ := H.depth_tubeChart_eq_tubeLogWeight_of_mem_deepLocus D p hpD
  rw [hpu] at e1 e2
  have hfun : (fun j => c.neighbourDepth D j p.2) = (fun j => c.depth (neighborFace D j) u) := funext fun j => (e2 j).symm
  rw [hfun, ← e1] at hh
  linarith [(abs_le.1 hh).2]

lemma depth_le_of_isShallow {u : ComplexTwoSpace} (hu : u ∈ g.middlePieceAwayFromCorners) (hS : IsShallow c (5 / 4 * g.depth) u) (D : TubeFace) :
    c.depth D u ≤ 5 / 4 * g.depth + (2 * c.initialDepth + 3 + 2 * CH) := by
  have hL := H.depth_pos; have hCH := H.heightBound_nonneg; have hs := H.two_le_initialDepth
  by_cases hD : c.depth D u < 2 * c.initialDepth + 3
  · linarith
  push Not at hD
  have hg := H.neg_le_heightOverBoundary_of_deep hu.1 hD
  have hn : ∀ E, 0 ≤ c.depth E u := fun E => H.depth_nonneg E u hu.1.1
  have := hn .vertical; have := hn .verticalDeck; have := hn .verticalInv; have := hn .verticalInvDeck
  have := hn .horizontal; have := hn .horizontalNegDeck; have := hn .horizontalNeg; have := hn .horizontalDeck
  have := hS.1; have := hS.2
  cases D <;> simp [heightOverBoundary, cornerInTriangle, faceMultiplicity, isVertical, Fin.sum_univ_three, neighborFace] at hg ⊢ <;> linarith

lemma abs_depth_sub_le_of_abs_log_sub_le {u u' : ComplexTwoSpace} (hu : u ∈ g.middlePieceAwayFromCorners) (hS : IsShallow c (5 / 4 * g.depth) u) (hu' : u' ∈ genericLocus)
    (hcl : ∀ D, |Real.log (c.lengthOffset + c.depth D u') - Real.log (c.lengthOffset + c.depth D u)| ≤ 1 / 10 ^ 5) (D : TubeFace) :
    |c.depth D u' - c.depth D u| ≤ depthChangeBound c g CH := by
  have h0 := H.depth_nonneg D u hu.1.1; have h0' := H.depth_nonneg D u' hu'; have hA := H.one_le_lengthOffset
  have := abs_sub_le_of_abs_log_sub_le (by linarith) (by linarith) (hcl D)
  have hd := H.depth_le_of_isShallow hu hS D
  have e : c.lengthOffset + c.depth D u' - (c.lengthOffset + c.depth D u) = c.depth D u' - c.depth D u := by ring
  rw [e] at this
  unfold depthChangeBound; linarith

end GluingHypotheses
end MonopoleEquations.GluingDepthEstimates
