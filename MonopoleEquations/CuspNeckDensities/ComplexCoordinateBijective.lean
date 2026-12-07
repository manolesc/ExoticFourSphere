import MonopoleEquations.CuspNeckDensities.EndRegionHypotheses
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.CuspDensityMaxSubsolution
open MonopoleEquations MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing MonopoleEquations.DensityPositivity

variable {P : LengthIndependentData}

lemma eq_latticeReduce_add_latticePoint (l : ℝ) (z : ℂ) : z = latticeReduce l z + rectangularLatticePoint l (realLatticeIndex l z) (imagLatticeIndex z) := by simp [latticeReduce]

lemma twistedCoordinate_zero (h : EndRegionHypotheses P) (w : ℂ) : P.twistedCoordinate P.baseModulus 0 w = w := h.standardHypotheses.coordinateFamilySpec.twistedCoordinate_baseModulus_zero w

lemma exists_complexCoordinate_six_translation_of_cusp (h : EndRegionHypotheses P) {x : ℂ} (hx : x ∉ offPunctures P.baseModulus ∨ P.cuspDepthOfData x ≠ 0) :
    ∃ (A : ℂ) (m : ℤ), |A.re - m * (P.baseModulus / 2)| ≤ 1 + P.baseModulus / 2 ∧
      ∀ B, P.baseBound - 1 < B → P.complexCoordinate 6 B x - ((B / 2 : ℝ) : ℂ) = A + ((m * B : ℝ) : ℂ) := by
  have hl := baseModulus_ge h
  obtain ⟨hs0, hs0e, hs01⟩ := basePuncture_bounds h
  set w := latticeReduce P.baseModulus x with hw
  set j := realLatticeIndex P.baseModulus x
  set k := imagLatticeIndex x
  have hx' : x = w + rectangularLatticePoint P.baseModulus j k := eq_latticeReduce_add_latticePoint P.baseModulus x
  have hwc : ‖w‖ < 1 ∧ (2 < |logNorm (twistCoordOfLog P.baseModulus w)| ∨ w = P.basePuncture ∨ w = -P.basePuncture) := by
    by_cases hs : x ∈ offPunctures P.baseModulus
    · have hb : P.cuspDepthOfData x ≠ 0 := hx.resolve_left (not_not.2 hs)
      obtain ⟨h1, -, h3⟩ := h.standardHypotheses.cuspDepthProperties.norm_latticeReduce_le_of_cuspDepth_ne_zero x hs hb
      have := exp_neg_two_mul_baseModulus_le h
      have := (constants_bounds h).1
      exact ⟨by linarith, Or.inl (by linarith)⟩
    · simp only [offPunctures, Set.mem_ofPred_eq, not_and_or, not_not] at hs
      have hn : ‖((P.basePuncture : ℝ) : ℂ)‖ < 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]; linarith
      rcases hs with hs | hs
      · exact ⟨by rw [← hw] at hs; rw [hs]; exact hn, Or.inr (Or.inl (by rw [← hw] at hs; exact hs))⟩
      · refine ⟨by rw [← hw] at hs; rw [hs, norm_neg]; exact hn, Or.inr (Or.inr ?_)⟩
        rw [← hw] at hs; exact hs
  have hcusp := fun B (hB : P.baseBound - 1 < B) => h.standardHypotheses.coordinateFamilySpec.eq_translate_near_punctures 6 B hB w hwc.1 hwc.2
  have hdeck := fun B (hB : P.baseBound - 1 < B) => (h.standardHypotheses.coordinateFamilySpec.complexCoordinate_map_add_latticePoint 6 B hB w j k).1
  have e2 : smoothStep (6 - 2 : ℝ) = 1 := smoothStep_eq_one_of_one_le (by norm_num)
  have e4 : smoothStep (6 - 4 : ℝ) = 1 := smoothStep_eq_one_of_one_le (by norm_num)
  have e5 : smoothStep (6 - 5 : ℝ) = 1 := smoothStep_eq_one_of_one_le (by norm_num)
  have hlam : ∀ B, P.periodLatticePoint 6 B j k = (j : ℂ) * P.baseModulus + (k : ℂ) * (P.baseModulus / 2 + 2 * π * I) +
      (2 * j + k : ℂ) * (B - 4 * π / 3 * I) := by
    intro B; simp only [LengthIndependentData.periodLatticePoint, LengthIndependentData.rotationAngle, rampedModulus_six h, e2, e4, e5]; push_cast; ring
  rcases lt_or_ge 0 w.re with hre | hre
  · refine ⟨w + (j : ℂ) * P.baseModulus + (k : ℂ) * (P.baseModulus / 2 + 2 * π * I) - (2 * j + k : ℂ) * (4 * π / 3 * I),
      2 * j + k, ?_, ?_⟩
    · have e : (w + (j : ℂ) * P.baseModulus + (k : ℂ) * (P.baseModulus / 2 + 2 * π * I) - (2 * j + k : ℂ) * (4 * π / 3 * I)).re
          - ((2 * j + k : ℤ) : ℝ) * (P.baseModulus / 2) = w.re := by
        simp; ring
      rw [e]; linarith [abs_re_le_norm w, hwc.1]
    · intro B hB
      rw [hx', hdeck B hB, ((hcusp B hB).1 hre).2, e2, e4, sub_self, rampedModulus_six h, twistedCoordinate_zero h, hlam B]
      push_cast; ring
  · refine ⟨w + 4 * π / 3 * I + (j : ℂ) * P.baseModulus + (k : ℂ) * (P.baseModulus / 2 + 2 * π * I) -
      (2 * j + k : ℂ) * (4 * π / 3 * I), 2 * j + k - 1, ?_, ?_⟩
    · have e : (w + 4 * π / 3 * I + (j : ℂ) * P.baseModulus + (k : ℂ) * (P.baseModulus / 2 + 2 * π * I) -
          (2 * j + k : ℂ) * (4 * π / 3 * I)).re - ((2 * j + k - 1 : ℤ) : ℝ) * (P.baseModulus / 2) = w.re + P.baseModulus / 2 := by
        simp; ring
      rw [e]
      have := abs_re_le_norm w
      rw [abs_le] at this ⊢; constructor <;> linarith [hwc.1]
    · intro B hB
      rw [hx', hdeck B hB, ((hcusp B hB).2 hre).2, e2, e4, sub_self, rampedModulus_six h, twistedCoordinate_zero h, hlam B]
      simp only [LengthIndependentData.rotationAngle, e5]
      push_cast; ring

lemma complexCoordinate_six_sub_half_indep_of_cusp (h : EndRegionHypotheses P) {x : ℂ} (hx : x ∉ offPunctures P.baseModulus ∨ P.cuspDepthOfData x ≠ 0) {B B' : ℝ} (hB : P.baseBound ≤ B)
    (hB' : P.baseBound - 1 < B') (hY : P.complexCoordinate 6 B x - ((B / 2 : ℝ) : ℂ) ∈ P.thickStrip 4) :
    P.complexCoordinate 6 B' x - ((B' / 2 : ℝ) : ℂ) = P.complexCoordinate 6 B x - ((B / 2 : ℝ) : ℂ) := by
  obtain ⟨A, m, hA, hZ⟩ := exists_complexCoordinate_six_translation_of_cusp h hx
  have hl := baseModulus_ge h
  have hbig := h.hundred_mul_sum_le_baseBound
  have hss := (constants_bounds h).2.2.2.2
  have hP0 : P.halfBaseModulus = P.baseModulus / 2 := rfl
  have hR : P.bumpRadius = P.baseModulus + 10 := rfl
  rw [hZ B (by linarith)] at hY
  have hY' := abs_of_mem_thickStrip_four hY (by rw [hP0]; linarith)
  simp only [add_re, ofReal_re] at hY'
  have hm : m = 0 := by
    by_contra hm0
    rcases lt_or_gt_of_ne hm0 with hm1 | hm1
    · have hm2 : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm1
      rw [abs_le] at hA
      rw [abs_lt] at hY'
      nlinarith
    · have hm2 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      rw [abs_le] at hA
      rw [abs_lt] at hY'
      nlinarith
  rw [hZ B (by linarith), hZ B' hB', hm]; simp

lemma complexCoordinate_six_bijective (h : EndRegionHypotheses P) {B : ℝ} (hB : P.baseBound - 1 < B) : Function.Bijective (P.complexCoordinate 6 B) := by
  obtain ⟨g, hg⟩ := h.standardHypotheses.coordinateFamilySpec.isSmoothDiffeoFamily_deformedCoordinate.2.2
  have hp : ((6 : ℝ), B) ∈ P.admissibleParams := hB
  refine ⟨fun a b hab => ?_, fun y => ⟨g (6, B) y, hg.right_inv _ hp y⟩⟩
  have h1 := hg.left_inv _ hp a
  have h2 := hg.left_inv _ hp b
  simp only at h1 h2 hab
  rw [← h1, ← h2, hab]

end MonopoleEquations.CuspDensityMaxSubsolution
