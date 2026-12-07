import MonopoleEquations.ControlledCharts.GluingHypotheses
open scoped Topology Real ComplexConjugate
open Set Metric Filter FourManifoldQuotient MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.GluingDepthEstimates
namespace GluingHypotheses
variable {c : ConstantChoice} {g : GluingData} {CN CH : ℝ} (H : GluingHypotheses c g CN CH)
include H

lemma depthChangeBound_nonneg : 0 ≤ depthChangeBound c g CH := by
  unfold depthChangeBound; have := H.depth_pos; have := H.one_le_lengthOffset; have := H.two_le_initialDepth; have := H.heightBound_nonneg; linarith

lemma neg_one_lt_scaledLogNorm_of_tubeChart_eq {u u' : ComplexTwoSpace} (hu : u ∈ g.middlePieceAwayFromCorners) (hS : IsShallow c (5 / 4 * g.depth) u) (hu' : u' ∈ genericLocus)
    (hcl : ∀ D, |Real.log (c.lengthOffset + c.depth D u') - Real.log (c.lengthOffset + c.depth D u)| ≤ 1 / 10 ^ 5)
    (D : TubeFace) (p' : ComplexTwoSpace) (hp' : p' ∈ g.normalizedTubeDomain D) (ht : g.normalizedTubeChart D p' = u') : -1 < g.scaledLogNorm p'.1 := by
  rw [neg_one_lt_scaledLogNorm_iff g H.depth_pos]
  have hnp : g.fromNormalized D p' ∈ tubeDomain c.parameters D := by have := hp'.2.2; rwa [H.params_eq] at this
  have htub' : tubeChart c.parameters D (g.fromNormalized D p') = u' := by rw [← H.params_eq]; exact ht
  obtain ⟨n1, n2⟩ := H.abs_depth_tubeChart_sub_max_le D _ hnp
  rw [htub'] at n1 n2
  have hh := H.heightOverBoundary_close D p' hp'
  have hcl' := H.abs_depth_sub_le_of_abs_log_sub_le hu hS hu' hcl
  have hdU := H.depth_le_of_isShallow hu hS
  have hL := H.sum_constants_le_depth; have hA := H.one_le_lengthOffset; have hCN := H.tubeErrorConst_nonneg; have hCH := H.heightBound_nonneg; have hs := H.two_le_initialDepth
  have hE0 := H.depthChangeBound_nonneg
  have ha' : tubeLogWeight c.initialDepth D (g.fromNormalized D p') ≤ c.depth D u' + CN := by
    have := le_max_left (tubeLogWeight c.initialDepth D (g.fromNormalized D p')) 0; linarith [(abs_le.1 n1).1]
  have hab := abs_le.1 hh
  by_cases hD : 2 * c.initialDepth + 3 ≤ c.depth D u
  · have hg := H.neg_le_heightOverBoundary_of_deep hu.1 hD
    have hm := sub_le_heightOverBoundary_of_abs_sub_le g.depth D (a := tubeLogWeight c.initialDepth D (g.fromNormalized D p')) (a0 := c.depth D u) (e := CN + depthChangeBound c g CH)
      (b := fun j => c.neighbourDepth D j (g.fromNormalized D p').2) (b0 := fun j => c.depth (neighborFace D j) u) (by linarith)
      (by linarith [(abs_le.1 (hcl' D)).2]) (fun j => by
        have h1 := abs_le.1 (n2 j); have h2 := abs_le.1 (hcl' (neighborFace D j))
        rw [abs_le]; constructor <;> linarith)
    unfold depthChangeBound at hm; linarith
  · push Not at hD
    have hb0 : ∀ j, 0 ≤ c.neighbourDepth D j (g.fromNormalized D p').2 := fun j => H.neighbourDepth_nonneg D j _
    have hbβ : ∀ j, c.neighbourDepth D j (g.fromNormalized D p').2 ≤ 5 / 4 * g.depth + (2 * c.initialDepth + 3 + 2 * CH) + depthChangeBound c g CH + CN :=
      fun j => by
        have h1 := abs_le.1 (n2 j); have h2 := abs_le.1 (hcl' (neighborFace D j)); have h3 := hdU (neighborFace D j)
        linarith
    have hsum := sum_ite_cornerInTriangle_le D _ _ hb0 hbβ (H.neighbourDepth_eq_zero_of_ne_zero D _)
    have hm := div_four_le_heightOverBoundary g.depth D (a := tubeLogWeight c.initialDepth D (g.fromNormalized D p')) (α := 2 * c.initialDepth + 3 + depthChangeBound c g CH + CN)
      (β := 5 / 4 * g.depth + (2 * c.initialDepth + 3 + 2 * CH) + depthChangeBound c g CH + CN) (by linarith)
      (by unfold depthChangeBound; linarith) (by unfold depthChangeBound; linarith) (by unfold depthChangeBound; linarith)
      (by linarith [(abs_le.1 (hcl' D)).2]) hb0 hbβ hsum
    unfold depthChangeBound at hm; linarith

lemma lt_scaledLogNormRadius_of_coordChange {u u' : ComplexTwoSpace} (hu : u ∈ g.middlePieceAwayFromCorners) (hS : IsShallow c (5 / 4 * g.depth) u) (hu' : u' ∈ genericLocus)
    (hcl : ∀ D, |Real.log (c.lengthOffset + c.depth D u') - Real.log (c.lengthOffset + c.depth D u)| ≤ 1 / 10 ^ 5)
    {D : TubeFace} {j : Fin 3} (hV : isVertical D = true) (ch : ComplexTwoSpace → ComplexTwoSpace) (cf : ℝ → ℝ → ℝ × ℝ)
    (hcf : ∀ p : ComplexTwoSpace, p.1 ≠ 0 → endCoordinate D j p.2 ≠ 0 →
      logNorm (ch p).1 = (cf (-logNorm p.1) (endDepth D j p.2)).1 ∧ logNorm (ch p).2 = (cf (-logNorm p.1) (endDepth D j p.2)).2)
    (hshape : ∀ X Y, |(cf X Y).1| ≤ 30 * (g.depth / 1000) → |(cf X Y).2| ≤ 30 * (g.depth / 1000) →
      g.depth / 4 ≤ Y ∧ g.depth / 4 ≤ 2 * X - (if j = 2 then Y else 0))
    (hlip : ∀ X Y X' Y' e, |X - X'| ≤ e → |Y - Y'| ≤ e →
      |(cf X Y).1 - (cf X' Y').1| ≤ 3 * e ∧ |(cf X Y).2 - (cf X' Y').2| ≤ 3 * e)
    (hsec : ∀ p ∈ tubeDomain c.parameters D, tubeChart c.parameters D p = u → u ∈ tube c.parameters (neighborFace D j) → 35 ≤ g.scaledLogNormRadius (ch p))
    (p' : ComplexTwoSpace) (hp' : p' ∈ tubeDomain c.parameters D) (ht : tubeChart c.parameters D p' = u') (hbz : endCoordinate D j p'.2 ≠ 0) :
    30 < g.scaledLogNormRadius (ch p') := by
  by_contra hlt; push Not at hlt
  have hL0 := H.depth_pos
  obtain ⟨k1, k2⟩ := (scaledLogNormRadius_le_iff g _ 30).1 hlt
  rw [abs_scaledLogNorm_le_iff g hL0] at k1 k2
  obtain ⟨hp1, -, -⟩ := ne_zero_and_ne_one_of_mem_tubeDomain hp'
  obtain ⟨c1, c2⟩ := hcf p' hp1 hbz
  rw [c1] at k1; rw [c2] at k2
  obtain ⟨hY'L, hR'L⟩ := hshape _ _ k1 k2
  have hL := H.sum_constants_le_depth; have hA := H.one_le_lengthOffset; have hCN := H.tubeErrorConst_nonneg; have hCH := H.heightBound_nonneg; have hs := H.two_le_initialDepth
  have hs0 := H.depthThreshold_le_initialDepth; have hE0 := H.depthChangeBound_nonneg
  have hEL : depthChangeBound c g CH + CN ≤ g.depth / 10 ^ 4 := by unfold depthChangeBound; linarith
  have hth2 : ∀ w : ℂ, c.initialDepth + 1 ≤ endDepth D j w → smoothRamp c.initialDepth (endDepth D 2 w) = if j = 2 then endDepth D j w else 0 := by
    intro w hw
    split_ifs with hj
    · subst hj; exact smoothRamp_eq_self_of_add_one_le hw
    · exact smoothRamp_eq_zero_of_le (by linarith [H.endDepth_le_two_of_depthThreshold_le D w j 2 hj (by linarith)])
  have hlb' : c.neighbourDepth D j p'.2 = endDepth D j p'.2 := smoothRamp_eq_self_of_add_one_le (by linarith)
  have hraw' : tubeLogWeight c.initialDepth D p' = 2 * (-logNorm p'.1) - (if j = 2 then endDepth D j p'.2 else 0) := by
    rw [tubeLogWeight_of_isVertical hV, hth2 _ (by linarith)]
  obtain ⟨n1, n2⟩ := H.abs_depth_tubeChart_sub_max_le D p' hp'
  rw [ht, hraw', max_eq_left (by linarith)] at n1
  have n2j := n2 j; rw [ht, hlb'] at n2j
  have hcl' := H.abs_depth_sub_le_of_abs_log_sub_le hu hS hu' hcl
  have e1 := abs_le.1 (hcl' D); have e2 := abs_le.1 (hcl' (neighborFace D j))
  have a1 := abs_le.1 n1; have a2 := abs_le.1 n2j
  have hlD : 2 * c.initialDepth + 3 ≤ c.depth D u := by linarith
  obtain ⟨p, hpD, hpu⟩ := H.exists_mem_deepLocus_of_le_depth D u hu.1.1 hlD
  obtain ⟨o1, o2⟩ := H.depth_tubeChart_eq_tubeLogWeight_of_mem_deepLocus D p hpD
  rw [hpu] at o1 o2
  have o2j := o2 j
  have hbig : c.initialDepth + 1 < smoothRamp c.initialDepth (endDepth D j p.2) := by
    show c.initialDepth + 1 < c.neighbourDepth D j p.2
    rw [← o2j]; linarith
  obtain ⟨hYb, hYe⟩ := add_one_le_and_smoothRamp_eq_of_lt (by linarith) hbig
  have hraw : tubeLogWeight c.initialDepth D p = 2 * (-logNorm p.1) - (if j = 2 then endDepth D j p.2 else 0) := by
    rw [tubeLogWeight_of_isVertical hV, hth2 _ hYb]
  have hp := H.mem_tubeDomain_of_mem_deepLocus D p hpD
  obtain ⟨hp1', -, -⟩ := ne_zero_and_ne_one_of_mem_tubeDomain hp
  have hbzp : endCoordinate D j p.2 ≠ 0 := by
    intro h0
    have : endDepth D j p.2 = 0 := by rw [endDepth_of_isVertical hV, h0, logNorm_zero, neg_zero]
    linarith
  obtain ⟨d1, d2⟩ := hcf p hp1' hbzp
  have hlbY : c.neighbourDepth D j p.2 = endDepth D j p.2 := hYe
  have hII : ((if j = 2 then endDepth D j p.2 else 0) = endDepth D j p.2 ∧
      (if j = 2 then endDepth D j p'.2 else 0) = endDepth D j p'.2) ∨
      ((if j = 2 then endDepth D j p.2 else 0) = 0 ∧ (if j = 2 then endDepth D j p'.2 else 0) = 0) := by
    by_cases hj : j = 2
    · left; simp [hj]
    · right; simp [hj]
  have hYY : |endDepth D j p.2 - endDepth D j p'.2| ≤ depthChangeBound c g CH + CN := by
    rw [abs_le]; constructor <;> linarith
  have hXX : |-logNorm p.1 - -logNorm p'.1| ≤ depthChangeBound c g CH + CN := by
    rw [abs_le]; rcases hII with ⟨i1, i2⟩ | ⟨i1, i2⟩ <;> constructor <;> linarith
  have hl := hlip _ _ _ _ _ hXX hYY
  rw [← d1, ← d2, ← c1, ← c2] at hl
  rw [← c1] at k1; rw [← c2] at k2
  have hne : c.depth (neighborFace D j) u ≠ 0 := by intro h; linarith
  obtain ⟨p2, hp2, hp2u⟩ := H.exists_mem_tubeDomain_of_depth_ne_zero _ u hu.1.1 hne
  have h35 := hsec p hp hpu ⟨p2, hp2, hp2u⟩
  have : g.scaledLogNormRadius (ch p) < 35 := by
    rw [scaledLogNormRadius_lt_iff, abs_scaledLogNorm_lt_iff g hL0, abs_scaledLogNorm_lt_iff g hL0]
    have m1 := abs_le.1 hl.1; have m2 := abs_le.1 hl.2; have q1 := abs_le.1 k1; have q2 := abs_le.1 k2
    constructor <;> rw [abs_lt] <;> constructor <;> linarith
  linarith

end GluingHypotheses
end MonopoleEquations.GluingDepthEstimates
