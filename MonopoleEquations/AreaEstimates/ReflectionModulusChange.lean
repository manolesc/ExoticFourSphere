import MonopoleEquations.AreaEstimates.AngularTwistReflection
open scoped ContDiff Topology Real ComplexConjugate
open Set Metric Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.NeckGluingCoordinates
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

variable {P : LengthIndependentData} {g : GluingData}

theorem norm_latticeReduce_reflection_ge [Fact TwoArtanhHalfProperties] (h : P.GluingHypotheses g) (x : ℂ) (hx : 1 / 10 ≤ ‖latticeReduce P.baseModulus x‖) :
    1 / 10 ≤ ‖latticeReduce P.baseModulus (P.reflection x)‖ := by
  have hl : (4 : ℝ) ≤ P.baseModulus := by linarith [(ten_lt_baseModulus_and_depth h).1]
  by_contra hc; rw [not_le] at hc
  have hy : P.reflection x = rectangularLatticePoint P.baseModulus (realLatticeIndex P.baseModulus (P.reflection x)) (imagLatticeIndex (P.reflection x)) + latticeReduce P.baseModulus (P.reflection x) := by simp [latticeReduce]
  have him : |(latticeReduce P.baseModulus (P.reflection x)).im| ≤ 2 := le_trans (Complex.abs_im_le_norm _) (by linarith)
  have e := reflection_latticePoint_add P (realLatticeIndex P.baseModulus (P.reflection x)) (imagLatticeIndex (P.reflection x)) (latticeReduce P.baseModulus (P.reflection x)) him
  rw [← hy, (h.standardHypotheses.coordinateFamilySpec.reflection_involutive x).1] at e
  set J := -realLatticeIndex P.baseModulus (P.reflection x) - imagLatticeIndex (P.reflection x)
  set K := imagLatticeIndex (P.reflection x)
  have hn : ‖x - rectangularLatticePoint P.baseModulus J K‖ < 1 / 10 := by
    rw [e]; simpa [Complex.norm_conj] using hc
  obtain ⟨hj, hk⟩ := (((Fact.out : TwoArtanhHalfProperties).abs_re_le_abs_im_le_reduce P.baseModulus hl x).2.2 J K).2.2.2 (by linarith)
  have : latticeReduce P.baseModulus x = x - rectangularLatticePoint P.baseModulus J K := by simp only [latticeReduce, hj, hk]
  rw [this] at hx; linarith

theorem periodicNeckRescale_periodicNeckRescale [Fact NeckRescalingFamilyProperties] (h : P.GluingHypotheses g) (u : ℝ) : periodicNeckRescale P.profile P.profileInv g.depth P.baseModulus (periodicNeckRescale P.profile P.profileInv P.baseModulus g.depth u) = u := by
  obtain ⟨hl0, hL⟩ := ten_lt_baseModulus_and_depth h
  have K5 := ((Fact.out : NeckRescalingFamilyProperties) P.profile P.profileInv h.standardHypotheses.isAdmissible.isNeckCoordinate).2.2.2.2 P.baseModulus g.depth (by linarith) (by linarith)
  rw [((K5.1 P.baseModulus (by linarith)).1 u).2, (K5.2.1 u).2.1]

theorem isReflection_modulusChange_reflection [Fact TwoArtanhHalfProperties] [Fact NeckRescalingFamilyProperties] (h : P.GluingHypotheses g) (z : ℂ) :
    g.IsReflection z (P.modulusChange P.baseModulus g.depth (P.reflection (P.modulusChange g.depth P.baseModulus z))) := by
  obtain ⟨hl0, hL⟩ := ten_lt_baseModulus_and_depth h
  have nm := h.standardHypotheses.modulusChangeSpec
  rcases lt_or_ge ‖latticeReduce g.depth z‖ 1 with h1 | h1
  · obtain ⟨w, j, k, hz, hw⟩ : ∃ (w : ℂ) (j k : ℤ), z = w + rectangularLatticePoint g.depth j k ∧ ‖w‖ < 1 :=
      ⟨latticeReduce g.depth z, realLatticeIndex g.depth z, imagLatticeIndex z, by simp [latticeReduce], h1⟩
    subst hz
    have hNz : P.modulusChange g.depth P.baseModulus (w + rectangularLatticePoint g.depth j k) = rectangularLatticePoint P.baseModulus j k + P.modulusChange g.depth P.baseModulus w := by
      rw [nm.map_add_latticePoint _ _ hL hl0]; ring
    have hNw : ‖P.modulusChange g.depth P.baseModulus w‖ < 1 := by
      have := ((nm.map_near_latticePoint _ _ hL hl0 w 0 0).1).1 (by simpa [rectangularLatticePoint] using hw); simpa [rectangularLatticePoint] using this
    have e : P.reflection (P.modulusChange g.depth P.baseModulus (w + rectangularLatticePoint g.depth j k)) = P.modulusChange g.depth P.baseModulus (-conj w + rectangularLatticePoint g.depth (-j - k) k) := by
      rw [hNz, reflection_latticePoint_add P j k _ (le_trans (Complex.abs_im_le_norm _) (by linarith)), nm.map_add_latticePoint _ _ hL hl0,
        (nm.map_neg_conj_and_neg _ _ hL hl0 w).1]; ring
    rw [e, (modulusChange_modulusChange_eq h).1]
    have e1 : (-conj w + rectangularLatticePoint g.depth (-j - k) k).re = -w.re + ((-j - k : ℤ) : ℝ) * g.depth := by
      simp [rectangularLatticePoint]
    have e2 : (w + rectangularLatticePoint g.depth j k).re = w.re + (j : ℝ) * g.depth := by simp [rectangularLatticePoint]
    have e3 : (w + rectangularLatticePoint g.depth j k).im = k * (2 * π) + w.im := by simp [rectangularLatticePoint]; ring
    have e4 : (-conj w + rectangularLatticePoint g.depth (-j - k) k).im = k * (2 * π) + w.im := by simp [rectangularLatticePoint]; ring
    refine ⟨by rw [e3, e4], ?_⟩
    rw [e1, e2, e3, areaCoord_add_int_mul_depth, areaCoord_add_int_mul_depth, h.twists_eq, angularTwist_int_mul_two_pi_add_of_abs_le _ _ _ (le_trans (Complex.abs_im_le_norm _) (by linarith)),
      g.areaCoord_neg]
    push_cast; ring
  · have F1 := nm.eq_stripNeckRescale_of_far _ _ hL hl0 z (by linarith)
    have F2 := nm.eq_stripNeckRescale_of_far _ _ hl0 hL (P.reflection (P.modulusChange g.depth P.baseModulus z)) (norm_latticeReduce_reflection_ge h _ F1.2)
    rw [F2.1]
    have i1 : (P.modulusChange g.depth P.baseModulus z).im = z.im := by rw [F1.1]; simp [stripNeckRescale]
    have r1 : (P.modulusChange g.depth P.baseModulus z).re = periodicNeckRescale P.profile P.profileInv g.depth P.baseModulus z.re := by rw [F1.1]; simp [stripNeckRescale]
    refine ⟨by simp [stripNeckRescale, reflection_im, i1], ?_⟩
    have r2 : (stripNeckRescale P.profile P.profileInv P.baseModulus g.depth (P.reflection (P.modulusChange g.depth P.baseModulus z))).re =
        periodicNeckRescale P.profile P.profileInv P.baseModulus g.depth (-(periodicNeckRescale P.profile P.profileInv g.depth P.baseModulus z.re) - P.baseModulus * P.twists.angularTwist z.im) := by
      simp only [stripNeckRescale, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, mul_zero, sub_zero, add_zero]
      rw [reflection_re, r1, i1]; ring
    rw [r2, h.areaCoord_eq, h.twists_eq]
    simp only [LengthIndependentData.normalizedScale]
    rw [periodicNeckRescale_periodicNeckRescale h]
    have : P.baseModulus ≠ 0 := by linarith
    field_simp

theorem isReflection_iff_modulusChange_eq [Fact TwoArtanhHalfProperties] [Fact NeckRescalingFamilyProperties] (h : P.GluingHypotheses g) (z z' : ℂ) :
    g.IsReflection z z' ↔ P.modulusChange g.depth P.baseModulus z' = P.reflection (P.modulusChange g.depth P.baseModulus z) := by
  constructor
  · intro hr; rw [eq_of_isReflection_of_isReflection g hr (isReflection_modulusChange_reflection h z), (modulusChange_modulusChange_eq h).2]
  · intro e
    have : z' = P.modulusChange P.baseModulus g.depth (P.reflection (P.modulusChange g.depth P.baseModulus z)) := by rw [← e, (modulusChange_modulusChange_eq h).1]
    rw [this]; exact isReflection_modulusChange_reflection h z

end MonopoleEquations.NeckGluingCoordinates
