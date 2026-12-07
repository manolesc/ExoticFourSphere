import MonopoleEquations.CuspNeckDensities.NeckRescalingAndLattice
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.LatticeTransplant
open MonopoleEquations MonopoleEquations.SurfaceDegenerationHypotheses

def FixesOutsideSmallDisc (F : ℂ → ℂ) : Prop := (∀ ζ : ℂ, 1 / 20 ≤ ‖ζ‖ → F ζ = ζ) ∧ ∀ ζ : ℂ, ‖ζ‖ < 1 / 20 → ‖F ζ‖ < 1 / 20

lemma fixesOutsideSmallDisc_of_inverse_of_eq_self {F G : ℂ → ℂ} (hfix : ∀ ζ : ℂ, 1 / 20 ≤ ‖ζ‖ → F ζ = ζ) (hl : ∀ x, G (F x) = x)
    (hr : ∀ x, F (G x) = x) : FixesOutsideSmallDisc F ∧ FixesOutsideSmallDisc G := by
  have gfix : ∀ ζ : ℂ, 1 / 20 ≤ ‖ζ‖ → G ζ = ζ := fun ζ h => by
    have := hl ζ; rw [hfix ζ h] at this; exact this
  refine ⟨⟨hfix, fun ζ h => ?_⟩, ⟨gfix, fun ζ h => ?_⟩⟩
  · by_contra h'
    have e := hl ζ; rw [gfix _ (not_lt.1 h')] at e
    rw [e] at h'; exact h' h
  · by_contra h'
    have e := hr ζ; rw [hfix _ (not_lt.1 h')] at e
    rw [e] at h'; exact h' h

lemma latticePoint_zero_zero (L : ℝ) : rectangularLatticePoint L 0 0 = 0 := by simp [rectangularLatticePoint]

lemma latticePoint_add (L : ℝ) (j k j' k' : ℤ) : rectangularLatticePoint L (j + j') (k + k') = rectangularLatticePoint L j k + rectangularLatticePoint L j' k' := by
  simp only [rectangularLatticePoint]; push_cast; ring

lemma eq_latticePoint_add_latticeReduce (L : ℝ) (z : ℂ) : z = rectangularLatticePoint L (realLatticeIndex L z) (imagLatticeIndex z) + latticeReduce L z := by
  simp only [latticeReduce]; ring

variable (hA : TwoArtanhHalfProperties)
include hA

lemma twoArtanhHalf_apply_localCoordAtOne_exp_bounds {F : ℂ → ℂ} (hF : FixesOutsideSmallDisc F) {w : ℂ} (hw : ‖w‖ < 1) :
    ‖twoArtanhHalf (F (localCoordAtOne (exp w)))‖ < 1 ∧ ‖F (localCoordAtOne (exp w))‖ < 2 ∧ (1 / 10 ≤ ‖w‖ → twoArtanhHalf (F (localCoordAtOne (exp w))) = w) ∧
      (‖w‖ < 1 / 10 → ‖twoArtanhHalf (F (localCoordAtOne (exp w)))‖ < 1 / 10) := by
  obtain ⟨s1, s2⟩ := hA.norm_localCoord_exp_bounds w hw.le
  have hl := (hA.twoArtanhHalf_localCoord_exp w (by linarith)).1
  by_cases h : 1 / 20 ≤ ‖localCoordAtOne (exp w)‖
  · rw [hF.1 _ h, hl]
    exact ⟨hw, by linarith, fun _ => rfl, id⟩
  · rw [not_le] at h
    have h2 := hF.2 _ h
    have := (hA.norm_twoArtanhHalf_bounds _ (by linarith)).2
    refine ⟨by linarith, by linarith, fun h3 => absurd h (by linarith), fun _ => by linarith⟩

lemma latticeIndex_eq_and_latticeReduce_eq_of_near {L : ℝ} (hL : 4 ≤ L) {z : ℂ} {j k : ℤ} (h : ‖z - rectangularLatticePoint L j k‖ < 2) :
    realLatticeIndex L z = j ∧ imagLatticeIndex z = k ∧ latticeReduce L z = z - rectangularLatticePoint L j k := by
  obtain ⟨hj, hk⟩ := ((hA.abs_re_le_abs_im_le_reduce L hL z).2.2 j k).2.2.2 h
  exact ⟨hj, hk, by simp only [latticeReduce, hj, hk]⟩

lemma latticeReduce_eq_self_of_norm_lt_two {L : ℝ} (hL : 4 ≤ L) {w : ℂ} (hw : ‖w‖ < 2) : latticeReduce L w = w := by
  have := (latticeIndex_eq_and_latticeReduce_eq_of_near hA hL (j := 0) (k := 0) (by rwa [latticePoint_zero_zero, sub_zero])).2.2
  rw [this, latticePoint_zero_zero, sub_zero]

lemma latticeTransplant_add_latticePoint {L : ℝ} (hL : 4 ≤ L) (F : ℂ → ℂ) (z : ℂ) (j k : ℤ) :
    latticeTransplant L F (z + rectangularLatticePoint L j k) = latticeTransplant L F z + rectangularLatticePoint L j k := by
  obtain ⟨hj, hk, hr, -⟩ := (hA.abs_re_le_abs_im_le_reduce L hL z).2.2 j k
  unfold latticeTransplant
  rw [hj, hk, hr, latticePoint_add]
  split_ifs <;> ring

lemma latticeTransplant_eq_of_norm_sub_latticePoint_lt {L : ℝ} (hL : 4 ≤ L) {F : ℂ → ℂ} (hF : FixesOutsideSmallDisc F) {z : ℂ} {j k : ℤ}
    (h : ‖z - rectangularLatticePoint L j k‖ < 1) : latticeTransplant L F z = rectangularLatticePoint L j k + twoArtanhHalf (F (localCoordAtOne (exp (z - rectangularLatticePoint L j k)))) ∧
      ‖latticeTransplant L F z - rectangularLatticePoint L j k‖ < 1 := by
  obtain ⟨hj, hk, hr⟩ := latticeIndex_eq_and_latticeReduce_eq_of_near hA hL (h.trans (by norm_num))
  have hp := twoArtanhHalf_apply_localCoordAtOne_exp_bounds hA hF h
  have e : latticeTransplant L F z = rectangularLatticePoint L j k + twoArtanhHalf (F (localCoordAtOne (exp (z - rectangularLatticePoint L j k)))) := by
    unfold latticeTransplant
    rw [hr, hj, hk]
    split_ifs with h2
    · rfl
    · rw [hp.2.2.1 (by rw [not_lt] at h2; linarith)]; ring
  refine ⟨e, ?_⟩
  rw [e, add_sub_cancel_left]; exact hp.1

lemma latticeTransplant_eq_self_of_le_norm_latticeReduce {L : ℝ} (hL : 4 ≤ L) {F : ℂ → ℂ} (hF : FixesOutsideSmallDisc F) {z : ℂ} (h : 1 / 10 ≤ ‖latticeReduce L z‖) :
    latticeTransplant L F z = z := by
  unfold latticeTransplant
  split_ifs with h2
  · rw [(twoArtanhHalf_apply_localCoordAtOne_exp_bounds hA hF (by linarith : ‖latticeReduce L z‖ < 1)).2.2.1 h]
    simp only [latticeReduce]; ring
  · rfl

lemma norm_latticeReduce_latticeTransplant_lt {L : ℝ} (hL : 4 ≤ L) {F : ℂ → ℂ} (hF : FixesOutsideSmallDisc F) {z : ℂ} (h : ‖latticeReduce L z‖ < 1 / 10) :
    ‖latticeReduce L (latticeTransplant L F z)‖ < 1 / 10 := by
  have hp := twoArtanhHalf_apply_localCoordAtOne_exp_bounds hA hF (w := latticeReduce L z) (by linarith)
  unfold latticeTransplant
  rw [if_pos (by linarith), add_comm, ((hA.abs_re_le_abs_im_le_reduce L hL _).2.2 _ _).2.2.1,
    latticeReduce_eq_self_of_norm_lt_two hA hL (by linarith [hp.2.2.2 h])]
  exact hp.2.2.2 h

lemma latticeTransplant_latticeTransplant_of_leftInverse {L : ℝ} (hL : 4 ≤ L) {F G : ℂ → ℂ} (hF : FixesOutsideSmallDisc F) (hG : FixesOutsideSmallDisc G)
    (hGF : ∀ x, G (F x) = x) (z : ℂ) : latticeTransplant L G (latticeTransplant L F z) = z := by
  by_cases h : ‖latticeReduce L z‖ < 1 / 2
  · have hp := twoArtanhHalf_apply_localCoordAtOne_exp_bounds hA hF (w := latticeReduce L z) (by linarith)
    have e1 : latticeTransplant L F z = rectangularLatticePoint L (realLatticeIndex L z) (imagLatticeIndex z) + twoArtanhHalf (F (localCoordAtOne (exp (latticeReduce L z)))) := by
      unfold latticeTransplant; rw [if_pos h]
    have e2 : latticeTransplant L F z - rectangularLatticePoint L (realLatticeIndex L z) (imagLatticeIndex z) = twoArtanhHalf (F (localCoordAtOne (exp (latticeReduce L z)))) := by
      rw [e1, add_sub_cancel_left]
    have hn : ‖latticeTransplant L F z - rectangularLatticePoint L (realLatticeIndex L z) (imagLatticeIndex z)‖ < 1 := by rw [e2]; exact hp.1
    rw [(latticeTransplant_eq_of_norm_sub_latticePoint_lt hA hL hG hn).1, e2, (hA.localCoord_exp_twoArtanhHalf _ hp.2.1).1, hGF,
      (hA.twoArtanhHalf_localCoord_exp _ (by linarith)).1]
    exact (eq_latticePoint_add_latticeReduce L z).symm
  · have e1 : latticeTransplant L F z = z := by unfold latticeTransplant; rw [if_neg h]
    rw [e1, latticeTransplant_eq_self_of_le_norm_latticeReduce hA hL hG (by rw [not_lt] at h; linarith)]

lemma le_norm_latticeReduce_of_near_point_far_from_lattice {L L0 : ℝ} (hL : 4 ≤ L) {z z0 : ℂ} (h1 : ∀ j k : ℤ, 1 ≤ ‖z0 - rectangularLatticePoint L0 j k‖)
    (hz : ‖z - z0‖ < 1 / 4) (hLL : |L - L0| * (|z0.re| / 4 + 1) < 1 / 4) : 1 / 10 ≤ ‖latticeReduce L z‖ := by
  set j' := realLatticeIndex L z
  set k' := imagLatticeIndex z
  have hre : |(latticeReduce L z).re| ≤ L / 2 := (hA.abs_re_le_abs_im_le_reduce L hL z).1
  have hredre : (latticeReduce L z).re = z.re - j' * L := by simp [latticeReduce, rectangularLatticePoint, j']
  have hzre : |z.re| ≤ |z0.re| + 1 / 4 := by
    have := Complex.abs_re_le_norm (z - z0)
    rw [Complex.sub_re] at this
    have := abs_sub_abs_le_abs_sub z.re z0.re
    linarith
  have hj : |(j' : ℝ)| ≤ |z0.re| / 4 + 1 := by
    rw [hredre] at hre
    have h3 : |(j' : ℝ)| * L ≤ |z.re| + L / 2 := by
      have := abs_sub_abs_le_abs_sub ((j' : ℝ) * L) z.re
      rw [abs_sub_comm, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < L)] at this
      linarith
    nlinarith [abs_nonneg (j' : ℝ), abs_nonneg z0.re]
  have hdiff : ‖rectangularLatticePoint L j' k' - rectangularLatticePoint L0 j' k'‖ = |(j' : ℝ)| * |L - L0| := by
    have : rectangularLatticePoint L j' k' - rectangularLatticePoint L0 j' k' = (((j' : ℝ) * (L - L0) : ℝ) : ℂ) := by
      simp only [rectangularLatticePoint]; push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  have htri : ‖z0 - rectangularLatticePoint L0 j' k'‖ ≤ ‖z - rectangularLatticePoint L j' k'‖ + ‖z - z0‖ + ‖rectangularLatticePoint L j' k' - rectangularLatticePoint L0 j' k'‖ := by
    have : z0 - rectangularLatticePoint L0 j' k' = (z - rectangularLatticePoint L j' k') - (z - z0) + (rectangularLatticePoint L j' k' - rectangularLatticePoint L0 j' k') := by ring
    rw [this]
    exact (norm_add_le _ _).trans (by linarith [norm_sub_le (z - rectangularLatticePoint L j' k') (z - z0)])
  have hred : latticeReduce L z = z - rectangularLatticePoint L j' k' := rfl
  have h4 : |(j' : ℝ)| * |L - L0| ≤ |L - L0| * (|z0.re| / 4 + 1) := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left hj (abs_nonneg _)
  rw [hred]
  linarith [h1 j' k']

end MonopoleEquations.LatticeTransplant
