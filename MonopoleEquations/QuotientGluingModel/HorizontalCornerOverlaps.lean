import MonopoleEquations.QuotientGluingModel.HorizontalTubeCornerEquations

open scoped Manifold ContDiff Topology
open Set Metric Complex FourManifoldQuotient

noncomputable section
namespace MonopoleEquations.HorizontalTubeCorners
open MonopoleEquations.BubbleGluing

lemma add_one_ne_zero_of_norm_sub_one_lt {w : ℂ} {c : ℝ} (hc : c < 1 / 8) (hw : ‖w - 1‖ < c) : w + 1 ≠ 0 := by
  intro h
  have e : w - 1 = -2 := by linear_combination h
  rw [e] at hw
  norm_num at hw
  linarith

lemma horizontalTubeChart_eq_deckInvolution_iff_isNodeCorner (k : Parameters) (hc0 : 0 < k.cutoffRadius) (hc : k.cutoffRadius < 1 / 8) (hL : HorizontalTubeBounds k (1 / 8))
    (p : ComplexTwoSpace) (hp : p ∈ horizontalTubeDomain k) (p' : ComplexTwoSpace) (hp' : p' ∈ horizontalTubeDomain k) :
    horizontalTubeChart k p = deckInvolution (horizontalTubeChart k p') ↔ IsNodeCorner k p p' := by
  obtain ⟨-, -, hz, hnB, -, -⟩ := hL p hp
  obtain ⟨-, -, hz', hnB', -, -⟩ := hL p' hp'
  have hz2' := two_sub_ne_zero_of_norm_lt hc0 hc hz'
  have E := horizontalZCoord_mul_two_sub_eq k p hnB
  have E' := horizontalZCoord_mul_two_sub_eq k p' hnB'
  rw [horizontalTubeChart_eq, horizontalTubeChart_eq, HorizontalTubeCorners.pair_eq_deckInvolution_iff hz2']
  constructor
  · rintro ⟨hx, hy⟩
    have hw := norm_sub_one_lt_cutoffRadius_of_eq k hc0 hc p.2 (horizontalZCoord k p) (horizontalZCoord k p') _ hz hz' rfl hy
    have hw' := norm_sub_one_lt_cutoffRadius_of_eq k hc0 hc p'.2 (horizontalZCoord k p') (horizontalZCoord k p) _ hz' hz rfl (by linear_combination hy - 2 * hx)
    have hch := basicCutoffProperties_holds.cutoffNearOne_eq_one k p.2 hc0 hw.le
    have hch' := basicCutoffProperties_holds.cutoffNearOne_eq_one k p'.2 hc0 hw'.le
    rw [horizontalCoefficient_of_cutoffNearOne_eq_one k _ hch] at E
    rw [horizontalCoefficient_of_cutoffNearOne_eq_one k _ hch'] at E'
    simp only [hch, hch', Complex.ofReal_one, one_mul] at hx hy
    refine ⟨hw, hw', eq_neg_localCoordAtOne_of_corner_equations hz2' (add_one_ne_zero_of_norm_sub_one_lt hc hw') E hx hy, ?_⟩
    have hz2 := two_sub_ne_zero_of_norm_lt hc0 hc hz
    exact eq_neg_localCoordAtOne_of_corner_equations hz2 (add_one_ne_zero_of_norm_sub_one_lt hc hw) E' hx.symm (by linear_combination hy - 2 * hx)
  · rintro ⟨hw, hw', hn, hn'⟩
    have hch := basicCutoffProperties_holds.cutoffNearOne_eq_one k p.2 hc0 hw.le
    have hch' := basicCutoffProperties_holds.cutoffNearOne_eq_one k p'.2 hc0 hw'.le
    rw [horizontalCoefficient_of_cutoffNearOne_eq_one k _ hch] at E
    rw [horizontalCoefficient_of_cutoffNearOne_eq_one k _ hch'] at E'
    simp only [hch, hch', Complex.ofReal_one, one_mul]
    have hD : p.2 + p'.2 - p.2 * p'.2 ≠ 0 := by
      intro h
      have e : (p.2 - 1) * (p'.2 - 1) = 1 := by linear_combination -h
      have e2 := congrArg norm e
      rw [norm_mul, norm_one] at e2
      have := mul_lt_mul'' hw hw' (norm_nonneg _) (norm_nonneg _)
      nlinarith
    obtain ⟨h1, h2⟩ := corner_equations_of_eq_neg_localCoordAtOne (add_one_ne_zero_of_norm_sub_one_lt hc hw) (add_one_ne_zero_of_norm_sub_one_lt hc hw') hD E E' hn hn'
    exact ⟨h1, h2⟩

lemma norm_secondFibration_negInversionSymmetry_lt_one (hS : IsOrderFourSymmetry) {u : ComplexTwoSpace} (hu : u ∈ genericLocus) (h : 1 < ‖secondFibration u‖) :
    ‖secondFibration (negInversionSymmetry u)‖ < 1 ∧ ‖secondFibration (negInversionSymmetry (deckInvolution u))‖ < 1 := by
  have hs : negInversionSymmetry u ∈ genericLocus := hS.mapsTo hu
  have hd : deckInvolution u ∈ genericLocus := by rw [← (hS.sq_eq_deckInvolution u hu).1]; exact hS.mapsTo hs
  have e1 : secondFibration (negInversionSymmetry u) = (secondFibration u)⁻¹ := hS.secondFibration_eq_inv u hu
  have e2 : secondFibration (deckInvolution u) = secondFibration u := by
    rw [← (hS.sq_eq_deckInvolution u hu).1, hS.secondFibration_eq_inv _ hs, e1, inv_inv]
  refine ⟨?_, ?_⟩
  · rw [e1, norm_inv]; exact inv_lt_one_of_one_lt₀ h
  · rw [hS.secondFibration_eq_inv _ hd, e2, norm_inv]; exact inv_lt_one_of_one_lt₀ h

lemma horizontal_tubePairOverlapsAtCorners (k : Parameters) (hS : IsOrderFourSymmetry) (hc0 : 0 < k.cutoffRadius) (hc : k.cutoffRadius < 1 / 8) (hL : HorizontalTubeBounds k (1 / 8)) :
    TubePairOverlapsAtCorners k .horizontal .horizontalDeck ∧ TubePairOverlapsAtCorners k .horizontal .horizontalNegDeck ∧ TubePairOverlapsAtCorners k .horizontal .horizontalNeg := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp p' hp'
    show horizontalTubeChart k p = deckInvolution (horizontalTubeChart k p') ↔ IsNodeCorner k p p' ∨ False
    rw [or_false]
    exact horizontalTubeChart_eq_deckInvolution_iff_isNodeCorner k hc0 hc hL p hp p' hp'
  · intro p hp p' hp'
    show horizontalTubeChart k p = negInversionSymmetry (horizontalTubeChart k p') ↔ False ∨ False
    have h1 := (hL p hp).2.2.2.2.2
    have h2 := (norm_secondFibration_negInversionSymmetry_lt_one hS (hL p' hp').1 (hL p' hp').2.2.2.2.2).1
    constructor
    · intro h; rw [h] at h1; linarith
    · rintro (h | h) <;> exact h.elim
  · intro p hp p' hp'
    show horizontalTubeChart k p = negInversionSymmetry (deckInvolution (horizontalTubeChart k p')) ↔ False ∨ False
    have h1 := (hL p hp).2.2.2.2.2
    have h2 := (norm_secondFibration_negInversionSymmetry_lt_one hS (hL p' hp').1 (hL p' hp').2.2.2.2.2).2
    constructor
    · intro h; rw [h] at h1; linarith
    · rintro (h | h) <;> exact h.elim

end MonopoleEquations.HorizontalTubeCorners

namespace MonopoleEquations.BubbleGluing

theorem horizontalCornerOverlaps_of_estimates [Fact HorizontalTubeEstimates] [Fact IsOrderFourSymmetry] : HorizontalCornerOverlaps := by
  have hS : IsOrderFourSymmetry := Fact.out
  filter_upwards [basicCutoffProperties_holds.eventually_isSmall (1 / 8) (by norm_num), (Fact.out : HorizontalTubeEstimates) (1 / 8) (by norm_num)]
    with k hsm hloc
  obtain ⟨hc0, hc, -, -⟩ := hsm
  exact MonopoleEquations.HorizontalTubeCorners.horizontal_tubePairOverlapsAtCorners k hS hc0 hc hloc

instance instFactHorizontalCornerOverlaps [Fact HorizontalTubeEstimates] [Fact IsOrderFourSymmetry] : Fact HorizontalCornerOverlaps :=
  ⟨horizontalCornerOverlaps_of_estimates⟩

end MonopoleEquations.BubbleGluing
