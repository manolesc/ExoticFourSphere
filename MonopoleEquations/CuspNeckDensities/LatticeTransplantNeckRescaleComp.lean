import MonopoleEquations.CuspNeckDensities.LatticeTransplantRadialNeckRescale
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.RadialNeckRescaleTransplant
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

variable {G Gi : ℝ → ℝ}

section
variable (hN : NeckRescalingFamilyProperties) (hG : IsNeckCoordinate G Gi) (hA : TwoArtanhHalfProperties) (hD : SmoothDiffeoFamilyClosure) (hL : LatticeTransplantSmoothFamily)
include hN hG hA hD hL

lemma norm_localCoordAtOne_exp_lt_two {u : ℂ} (hu : ‖u‖ < 1) : ‖localCoordAtOne (exp u)‖ < 2 := by
  have := (hA.norm_localCoord_exp_bounds u hu.le).2; linarith

lemma norm_twoArtanhHalf_radialNeckRescale_lt_one {L a b : ℝ} (hL4 : 4 ≤ L) (ha : 10 < a) (hb : 10 < b) {w : ℂ} (hw : ‖w‖ < 1) :
    ‖twoArtanhHalf (radialNeckMap G Gi a b (localCoordAtOne (exp w)))‖ < 1 := by
  have := ((latticeTransplant_radialNeckRescale_spec hN hG hD hL hL4 ha hb w).2.1 0 0 (by rwa [latticePoint_zero, sub_zero])).2
  rw [((latticeTransplant_radialNeckRescale_spec hN hG hD hL hL4 ha hb w).2.1 0 0 (by rwa [latticePoint_zero, sub_zero])).1] at this
  simpa [latticePoint_zero] using this

lemma latticeIndex_latticeTransplant_radialNeckRescale {l a b : ℝ} (hl : 10 < l) (ha : 10 < a) (hb : 10 < b) (z : ℂ) :
    realLatticeIndex l (latticeTransplant l (radialNeckMap G Gi a b) z) = realLatticeIndex l z ∧ imagLatticeIndex (latticeTransplant l (radialNeckMap G Gi a b) z) = imagLatticeIndex z ∧
      latticeReduce l (latticeTransplant l (radialNeckMap G Gi a b) z) = latticeTransplant l (radialNeckMap G Gi a b) (latticeReduce l z) := by
  have hl4 : (4:ℝ) ≤ l := by linarith
  obtain ⟨hdeck, hdisc, -, -⟩ := latticeTransplant_radialNeckRescale_spec hN hG hD hL hl4 ha hb (latticeReduce l z)
  have e := hdeck (realLatticeIndex l z) (imagLatticeIndex z)
  rw [← eq_latticeReduce_add_latticePoint] at e
  have h0 : realLatticeIndex l (latticeTransplant l (radialNeckMap G Gi a b) (latticeReduce l z)) = 0 ∧ imagLatticeIndex (latticeTransplant l (radialNeckMap G Gi a b) (latticeReduce l z)) = 0 := by
    by_cases hw : ‖latticeReduce l z‖ < 1 / 2
    · have := (hdisc 0 0 (by rw [latticePoint_zero, sub_zero]; linarith)).2
      rw [latticePoint_zero, sub_zero] at this
      exact latticeIndex_eq_zero_of_norm_lt_two hA hl4 (by linarith)
    · rw [latticeTransplant_eq_self_of_half_le_norm_latticeReduce (by rwa [latticeReduce_idem hA hl4 z])]; exact latticeIndex_latticeReduce_eq_zero hA hl4 z
  have H := (hA.abs_re_le_abs_im_le_reduce l hl4 (latticeTransplant l (radialNeckMap G Gi a b) (latticeReduce l z))).2.2 (realLatticeIndex l z) (imagLatticeIndex z)
  rw [← e, h0.1, h0.2] at H
  refine ⟨by omega, by omega, ?_⟩
  rw [H.2.2.1, latticeReduce_eq_self_of_latticeIndex_eq_zero h0.1 h0.2]

lemma latticeTransplant_stripNeckRescale_comm {l l' a b : ℝ} (hl : 10 < l) (hl' : 10 < l') (ha : 10 < a) (hb : 10 < b) (z : ℂ) :
    latticeTransplant l' (radialNeckMap G Gi a b) (stripNeckRescale G Gi l l' z) = stripNeckRescale G Gi l l' (latticeTransplant l (radialNeckMap G Gi a b) z) := by
  have l0 : 0 < l := by linarith
  have l0' : 0 < l' := by linarith
  have hm : 10 < min l l' := lt_min hl hl'
  obtain ⟨hj, hk, hr⟩ := latticeReduce_stripNeckRescale hN hG hA hl hl' z
  by_cases hw : ‖latticeReduce l z‖ < 1 / 2
  · have hsw : stripNeckRescale G Gi l l' (latticeReduce l z) = latticeReduce l z :=
      stripNeckRescale_eq_self_of_abs_re_le hN hG l0 l0' (le_trans (Complex.abs_re_le_norm _) (by linarith))
    have hw' : ‖latticeReduce l' (stripNeckRescale G Gi l l' z)‖ < 1 / 2 := by rw [hr, hsw]; exact hw
    rw [latticeTransplant_eq_of_norm_latticeReduce_lt hw', latticeTransplant_eq_of_norm_latticeReduce_lt hw, hr, hsw, hj, hk]
    have h1 := norm_twoArtanhHalf_radialNeckRescale_lt_one hN hG hA hD hL (L := l) (by linarith) ha hb (w := latticeReduce l z) (by linarith)
    rw [add_comm (rectangularLatticePoint l _ _), stripNeckRescale_add_latticePoint hN hG l0 l0', stripNeckRescale_eq_self_of_abs_re_le hN hG l0 l0'
      (le_trans (Complex.abs_re_le_norm _) (by linarith)), add_comm]
  · have hw' : ¬ ‖latticeReduce l' (stripNeckRescale G Gi l l' z)‖ < 1 / 2 := by
      rw [hr]
      rcases stripNeckRescale_eq_self_or_lt_norm hN hG l0 l0' (latticeReduce l z) with h | h
      · rw [h]; exact hw
      · intro h'; linarith [h.2]
    rw [latticeTransplant_eq_self_of_half_le_norm_latticeReduce hw', latticeTransplant_eq_self_of_half_le_norm_latticeReduce hw]

lemma latticeTransplant_radialNeckRescale_comp {L a b c : ℝ} (hL' : 10 < L) (ha : 10 < a) (hb : 10 < b) (hc : 10 < c) (z : ℂ) :
    latticeTransplant L (radialNeckMap G Gi b c) (latticeTransplant L (radialNeckMap G Gi a b) z) = latticeTransplant L (radialNeckMap G Gi a c) z := by
  have hL4 : (4:ℝ) ≤ L := by linarith
  by_cases hw : ‖latticeReduce L z‖ < 1 / 2
  · rw [latticeTransplant_eq_of_norm_latticeReduce_lt hw (f := radialNeckMap G Gi a b), latticeTransplant_eq_of_norm_latticeReduce_lt hw (f := radialNeckMap G Gi a c)]
    have h1 := norm_twoArtanhHalf_radialNeckRescale_lt_one hN hG hA hD hL hL4 ha hb (w := latticeReduce L z) (by linarith)
    have hd := (latticeTransplant_radialNeckRescale_spec hN hG hD hL hL4 hb hc (rectangularLatticePoint L (realLatticeIndex L z) (imagLatticeIndex z) +
      twoArtanhHalf (radialNeckMap G Gi a b (localCoordAtOne (exp (latticeReduce L z)))))).2.1 (realLatticeIndex L z) (imagLatticeIndex z) (by rwa [add_sub_cancel_left])
    rw [hd.1, add_sub_cancel_left]
    have hz2 : ‖radialNeckMap G Gi a b (localCoordAtOne (exp (latticeReduce L z)))‖ < 2 :=
      norm_radialNeckRescale_lt_two hN hG (by linarith) (by linarith) (norm_localCoordAtOne_exp_lt_two hN hG hA hD hL (by linarith))
    rw [(hA.localCoord_exp_twoArtanhHalf _ hz2).1, radialNeckRescale_comp hN hG (by linarith) (by linarith) (by linarith)]
  · rw [latticeTransplant_eq_self_of_half_le_norm_latticeReduce hw, latticeTransplant_eq_self_of_half_le_norm_latticeReduce hw, latticeTransplant_eq_self_of_half_le_norm_latticeReduce hw]

lemma latticeTransplant_radialNeckRescale_self {L a : ℝ} (hL' : 10 < L) (ha : 10 < a) (z : ℂ) : latticeTransplant L (radialNeckMap G Gi a a) z = z := by
  by_cases hw : ‖latticeReduce L z‖ < 1 / 2
  · rw [latticeTransplant_eq_of_norm_latticeReduce_lt hw, radialNeckRescale_self hN hG (by linarith), (hA.twoArtanhHalf_localCoord_exp _ (by linarith)).1, add_comm, ← eq_latticeReduce_add_latticePoint]
  · rw [latticeTransplant_eq_self_of_half_le_norm_latticeReduce hw]

end

end MonopoleEquations.RadialNeckRescaleTransplant
