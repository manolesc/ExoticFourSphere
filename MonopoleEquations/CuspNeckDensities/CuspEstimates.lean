import MonopoleEquations.CuspNeckDensities.LatticeReduction
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.DensityPositivity
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

variable {P : LengthIndependentData}

theorem PositivityHypotheses.punctureCoordSpec (H : PositivityHypotheses P) : LengthIndependentData.PunctureCoordSpec P.baseModulus := H.punctureProperties P.baseModulus (by linarith [H.le_baseModulus])

theorem latticeReduce_eq_sub_latticePoint (l : ℝ) (x : ℂ) : latticeReduce l x = x - rectangularLatticePoint l (realLatticeIndex l x) (imagLatticeIndex x) := rfl

theorem PositivityHypotheses.cusp_estimates_of_cuspDepth_ne_zero (H : PositivityHypotheses P) {x : ℂ} (hx : x ∈ offPunctures P.baseModulus) (hbe : P.cuspDepthOfData x ≠ 0) :
    ‖latticeReduce P.baseModulus x‖ ≤ 3 / 1000 ∧ P.constants.initialDepth / 2 < |logNorm (twistCoordOfLog P.baseModulus (latticeReduce P.baseModulus x))| ∧ P.basePuncture / 2 < |(latticeReduce P.baseModulus x).re| := by
  obtain ⟨hn, -, hlg⟩ := H.depthProperties.norm_latticeReduce_le_of_cuspDepth_ne_zero x hx hbe
  have he := H.exp_neg_two_mul_baseModulus_le
  have hn' : ‖latticeReduce P.baseModulus x‖ ≤ 3 / 1000 := by linarith
  refine ⟨hn', hlg, ?_⟩
  by_contra hc
  push Not at hc
  have := H.punctureCoordSpec.abs_logNorm_le_two_of_between (latticeReduce P.baseModulus x) (by linarith) (Or.inl (by unfold LengthIndependentData.basePuncture at hc; linarith))
  have := H.isAdmissible.twenty_le_initialDepth
  linarith

theorem PositivityHypotheses.exists_int_re_shearedCoordinate_mem_strip (H : PositivityHypotheses P) {τ : ℝ} (hτ : 3 ≤ τ) {x : ℂ} (hx : x ∈ offPunctures P.baseModulus) (hbe : P.cuspDepthOfData x ≠ 0) :
    ∃ j : ℤ, j * P.halfBaseModulus + P.basePuncture / 48 < (P.shearedCoordinate (P.rampedModulus τ) (smoothStep (τ - 2)) x).re ∧
      (P.shearedCoordinate (P.rampedModulus τ) (smoothStep (τ - 2)) x).re < (j + 1) * P.halfBaseModulus - P.basePuncture / 48 := by
  obtain ⟨hn, -, hre⟩ := H.cusp_estimates_of_cuspDepth_ne_zero hx hbe
  obtain ⟨h1, h2⟩ := latticeReduce_re_im P.baseModulus x
  have a2 := (Complex.abs_im_le_norm (latticeReduce P.baseModulus x)).trans hn
  have a1 := (Complex.abs_re_le_norm (latticeReduce P.baseModulus x)).trans hn
  have hpi := Real.pi_gt_d2
  have hg0 : P.twists.angularTwist (latticeReduce P.baseModulus x).im = 0 :=
    P.twists.angularTwist_eq_zero _ (by linarith [(abs_le.1 a2).1]) (by linarith [(abs_le.1 a2).2])
  have hxim : x.im = (latticeReduce P.baseModulus x).im + 2 * π * (imagLatticeIndex x : ℝ) := by rw [h2]; ring
  have hgam : P.twists.angularTwist x.im = imagLatticeIndex x := by rw [hxim, angularTwist_add_two_pi_mul_int, hg0, zero_add]
  have hu : (P.shearedCoordinate (P.rampedModulus τ) (smoothStep (τ - 2)) x).re =
      (latticeReduce P.baseModulus x).re + ((2 * realLatticeIndex P.baseModulus x + imagLatticeIndex x : ℤ) : ℝ) * P.halfBaseModulus := by
    rw [H.shearedCoordinate_re_eq hτ, hgam, h1]; unfold LengthIndependentData.halfBaseModulus; push_cast; ring
  rw [hu]
  have hs0 := H.basePuncture_pos_and_le_exp; have hs0l := H.basePuncture_le; have hP0 := H.le_halfBaseModulus
  rcases lt_or_gt_of_ne (show (latticeReduce P.baseModulus x).re ≠ 0 by intro h; rw [h] at hre; simp at hre; linarith) with hn0 | hp0
  · rw [abs_of_neg hn0] at hre
    refine ⟨2 * realLatticeIndex P.baseModulus x + imagLatticeIndex x - 1, ?_, ?_⟩ <;> push_cast <;> linarith [(abs_le.1 a1).1]
  · rw [abs_of_pos hp0] at hre
    refine ⟨2 * realLatticeIndex P.baseModulus x + imagLatticeIndex x, ?_, ?_⟩ <;> push_cast <;> linarith [(abs_le.1 a1).2]

theorem PositivityHypotheses.eventually_latticeReduce_twistedCoordinate_eq (H : PositivityHypotheses P) {τ B : ℝ} (hB : P.baseBound - 1 < B) {x : ℂ} (hx : x ∈ offPunctures P.baseModulus)
    (hbe : P.cuspDepthOfData x ≠ 0) : ∃ D : ℂ, ∀ᶠ y in 𝓝 x,
      latticeReduce P.baseModulus (P.twistedCoordinate P.baseModulus (1 - smoothStep (τ - 2)) y) = P.deformedCoordinateAtBaseModulus τ B y - D := by
  obtain ⟨hn, -, hre⟩ := H.cusp_estimates_of_cuspDepth_ne_zero hx hbe
  set j := realLatticeIndex P.baseModulus x
  set k := imagLatticeIndex x
  set a := rectangularLatticePoint P.baseModulus j k with ha
  have hr : latticeReduce P.baseModulus x = x - a := rfl
  have hs0 := H.basePuncture_pos_and_le_exp
  have hbpos : 0 < P.cuspDepthOfData x := lt_of_le_of_ne (H.depthProperties.cuspDepth_nonneg x) (Ne.symm hbe)
  refine ⟨latticePoint (P.firstPeriod τ B) (P.secondPeriod τ B) (j, k) +
    ((if 0 < (latticeReduce P.baseModulus x).re then smoothStep (τ - 4) * B / 2 else -(smoothStep (τ - 4) * B / 2) : ℝ) : ℂ), ?_⟩
  have hball : ball x (min (1 / 10) (P.basePuncture / 4)) ∈ 𝓝 x := ball_mem_nhds x (lt_min (by norm_num) (by linarith [hs0.1]))
  filter_upwards [hball, H.isOpen_offPunctures.mem_nhds hx, (H.continuousAt_cuspDepth hx).eventually (lt_mem_nhds hbpos)] with y hy hSy hby
  rw [mem_ball, dist_eq_norm] at hy
  have hy1 : ‖y - x‖ < 1 / 10 := lt_of_lt_of_le hy (min_le_left _ _)
  have hy2 : ‖y - x‖ < P.basePuncture / 4 := lt_of_lt_of_le hy (min_le_right _ _)
  obtain ⟨hj, hk⟩ := H.latticeIndex_eq_of_near_reduced (by linarith) hy1
  have hry : latticeReduce P.baseModulus y = y - a := by rw [latticeReduce_eq_sub_latticePoint, hj, hk]
  obtain ⟨hny, hlgy, -⟩ := H.cusp_estimates_of_cuspDepth_ne_zero hSy hby.ne'
  rw [hry] at hny hlgy
  have hs1 := H.isAdmissible.twenty_le_initialDepth
  have hcusp := H.coordinateFamilySpec.eq_translate_near_punctures τ B hB (y - a) (by linarith) (Or.inl (by linarith))
  have hdZ := (H.coordinateFamilySpec.complexCoordinate_map_add_latticePoint τ B hB (y - a) j k).2
  rw [sub_add_cancel] at hdZ
  have hdW := (H.coordinateFamilySpec.twistedCoordinate_map_add_latticePoint P.baseModulus (1 - smoothStep (τ - 2)) (by linarith [H.le_baseModulus]) y 0 0).2.2.2.1
  rw [hdW, hry]
  have hyre : |(y - a).re - (latticeReduce P.baseModulus x).re| < P.basePuncture / 4 := by
    rw [hr, show (y - a).re - (x - a).re = (y - x).re by simp]
    exact lt_of_le_of_lt (Complex.abs_re_le_norm _) hy2
  rcases lt_or_gt_of_ne (show (latticeReduce P.baseModulus x).re ≠ 0 by intro h; rw [h] at hre; simp at hre; linarith) with hn0 | hp0
  · rw [abs_of_neg hn0] at hre
    have hyn : (y - a).re ≤ 0 := by linarith [(abs_lt.1 hyre).2]
    rw [if_neg (not_lt.2 hn0.le)]
    have := (hcusp.2 hyn).1
    rw [hdZ, this]; push_cast; ring
  · rw [abs_of_pos hp0] at hre
    have hyp : 0 < (y - a).re := by linarith [(abs_lt.1 hyre).1]
    rw [if_pos hp0]
    have := (hcusp.1 hyp).1
    rw [hdZ, this]; push_cast; ring

end MonopoleEquations.DensityPositivity
