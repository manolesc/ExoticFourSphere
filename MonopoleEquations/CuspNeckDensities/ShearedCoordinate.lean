import MonopoleEquations.CuspNeckDensities.PositivityHypotheses
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.DensityPositivity
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

variable {P : LengthIndependentData}

theorem PositivityHypotheses.isOpen_offPunctures (H : PositivityHypotheses P) : IsOpen (offPunctures P.baseModulus) := (H.punctureProperties P.baseModulus (by linarith [H.le_baseModulus])).isOpen_offPunctures_and_invariant.1

theorem PositivityHypotheses.continuousAt_cuspDepth (H : PositivityHypotheses P) {x : ℂ} (hx : x ∈ offPunctures P.baseModulus) : ContinuousAt P.cuspDepthOfData x :=
  (H.depthProperties.contDiffOn_cuspDepth.contDiffAt (H.isOpen_offPunctures.mem_nhds hx)).continuousAt

theorem PositivityHypotheses.rampedModulus_eq_baseModulus (H : PositivityHypotheses P) {τ : ℝ} (hτ : 0 ≤ τ) : P.rampedModulus τ = P.baseModulus := (H.coordinateFamilySpec.contDiff_rampedModulus.2 τ).2.1 hτ

theorem PositivityHypotheses.shearedCoordinate_re_eq (H : PositivityHypotheses P) {τ : ℝ} (hτ : 3 ≤ τ) (y : ℂ) :
    (P.shearedCoordinate (P.rampedModulus τ) (smoothStep (τ - 2)) y).re = y.re + P.baseModulus / 2 * P.twists.angularTwist y.im := by
  rw [H.coordinateFamilySpec.shearedCoordinate_eq_add_angularTwist τ hτ y]; simp

theorem PositivityHypotheses.continuous_shearedCoordinate_re (H : PositivityHypotheses P) {τ : ℝ} (hτ : 3 ≤ τ) :
    Continuous fun y : ℂ => (P.shearedCoordinate (P.rampedModulus τ) (smoothStep (τ - 2)) y).re := by
  have : (fun y : ℂ => (P.shearedCoordinate (P.rampedModulus τ) (smoothStep (τ - 2)) y).re) = fun y => y.re + P.baseModulus / 2 * P.twists.angularTwist y.im :=
    funext (H.shearedCoordinate_re_eq hτ)
  rw [this]
  have := P.twists.contDiff_angularTwist.continuous
  fun_prop

theorem PositivityHypotheses.verticalShift_eventually_eq_of_mem_Ioo (H : PositivityHypotheses P) {τ : ℝ} (hτ : 3 ≤ τ) {x : ℂ} (j : ℤ)
    (h1 : j * P.halfBaseModulus + P.basePuncture / 48 < (P.shearedCoordinate (P.rampedModulus τ) (smoothStep (τ - 2)) x).re)
    (h2 : (P.shearedCoordinate (P.rampedModulus τ) (smoothStep (τ - 2)) x).re < (j + 1) * P.halfBaseModulus - P.basePuncture / 48) :
    ∀ᶠ y in 𝓝 x, verticalShift P τ y = verticalShift P τ x := by
  obtain ⟨B₁, -, hX⟩ := H.exists_bodyEstimate_lt_threshold
  have hc := (H.continuous_shearedCoordinate_re hτ).continuousAt (x := x)
  have hI : Ioo (j * P.halfBaseModulus + P.basePuncture / 48) ((j + 1) * P.halfBaseModulus - P.basePuncture / 48) ∈
      𝓝 ((P.shearedCoordinate (P.rampedModulus τ) (smoothStep (τ - 2)) x).re) := Ioo_mem_nhds h1 h2
  filter_upwards [hc.preimage_mem_nhds hI] with y hy
  simp only [verticalShift]
  rw [(hX.2.2.2.1 _).2.2.2 j hy.1.le hy.2.le, (hX.2.2.2.1 _).2.2.2 j h1.le h2.le]

theorem exists_mem_Ioo_or_exists_abs_sub_mul_le {P0 s0 u : ℝ} (hP0 : 0 < P0) (hs0 : 0 ≤ s0) :
    (∃ j : ℤ, j * P0 + s0 / 48 < u ∧ u < (j + 1) * P0 - s0 / 48) ∨ ∃ j : ℤ, |u - j * P0| ≤ s0 / 48 := by
  by_cases h : ∃ j : ℤ, j * P0 + s0 / 48 < u ∧ u < (j + 1) * P0 - s0 / 48
  · exact Or.inl h
  · right
    push Not at h
    set j := ⌊u / P0⌋
    have a1 : (j : ℝ) ≤ u / P0 := Int.floor_le _
    have a2 : u / P0 < j + 1 := Int.lt_floor_add_one _
    have b1 : (j : ℝ) * P0 ≤ u := by rwa [le_div_iff₀ hP0] at a1
    have b2 : u < (j + 1) * P0 := by rwa [div_lt_iff₀ hP0] at a2
    rcases le_or_gt u (j * P0 + s0 / 48) with h3 | h3
    · exact ⟨j, abs_le.2 ⟨by linarith, by linarith⟩⟩
    · have h4 := h j h3
      refine ⟨j + 1, abs_le.2 ⟨by push_cast; linarith, by push_cast; linarith⟩⟩

theorem PositivityHypotheses.re_deformedCoordinateAtBaseModulus_of_abs_sub_le (H : PositivityHypotheses P) {τ B : ℝ} (hτ : 5 ≤ τ) (hD : P.IsOccurringParam τ B) {x : ℂ} (j : ℤ)
    (hj : |(P.shearedCoordinate (P.rampedModulus τ) (smoothStep (τ - 2)) x).re - j * P.halfBaseModulus| ≤ P.basePuncture / 48) :
    |(P.deformedCoordinateAtBaseModulus τ B x).re - j * P.neckPeriod τ B| < B / 2 - P.bumpRadius - 1 := by
  obtain ⟨B₁, hB₁, hX⟩ := H.exists_bodyEstimate_lt_threshold
  have hb : smoothStep (τ - 4) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  have hσ : smoothStep (τ - 2) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  have hl := H.rampedModulus_eq_baseModulus (τ := τ) (by linarith)
  have hB : B₁ < B := lt_of_lt_of_le hB₁ hD.1
  set u := (P.shearedCoordinate (P.rampedModulus τ) (smoothStep (τ - 2)) x).re with hu
  have hre : (P.deformedCoordinateAtBaseModulus τ B x).re = periodicCollarStretch P.basePuncture P.halfBaseModulus P.sliceParam 1 B u := by
    simp only [LengthIndependentData.deformedCoordinateAtBaseModulus, Function.comp, LengthIndependentData.collarStretch, hb, hu, hl]
    simp
  have hs0 := H.basePuncture_pos_and_le_exp
  have hxi := hX.2.2.2.2 1 B zero_le_one le_rfl hB (u - j * P.halfBaseModulus)
  have e1 := hxi.2.2.2.1 j
  rw [sub_add_cancel] at e1
  have e2 := hxi.2.2.2.2.2 (by linarith [abs_le.1 hj])
  have hr : |48 * (u - j * P.halfBaseModulus) / P.basePuncture| ≤ 1 := by
    rw [abs_div, abs_of_pos hs0.1, div_le_one hs0.1, abs_mul]; norm_num; linarith
  have hg := abs_arctanSinh_le_of_abs_le_one hr
  have hper : P.neckPeriod τ B = P.halfBaseModulus + B := by simp [LengthIndependentData.neckPeriod, hb]
  rw [hre, e1, e2, hper]
  have hAB : P.collarLength B = P.halfBaseModulus + B + 2 * P.sliceParam := rfl
  have hmg := mul_collarMargin_le_collarLength P H.isAdmissible hD.1
  have hpi := Real.pi_gt_d2
  have hABp : 0 < P.halfBaseModulus + B + 2 * P.sliceParam := by
    have := H.isAdmissible.one_le_neckShift; have := H.le_halfBaseModulus; have := H.isAdmissible.ten_mul_radius_le_stretchThreshold; have := H.bumpRadius_pos; have := hD.1; linarith
  have hq : (P.halfBaseModulus + B + 2 * P.sliceParam) / π ≤ (P.halfBaseModulus + B + 2 * P.sliceParam) / 3.14 :=
    div_le_div_of_nonneg_left hABp.le (by norm_num) hpi.le
  have hq0 : 0 ≤ (P.halfBaseModulus + B + 2 * P.sliceParam) / π := by positivity
  have habs : |(P.halfBaseModulus + B + 2 * P.sliceParam) / π * TubeModelGeometry.arctanSinh (48 * (u - j * P.halfBaseModulus) / P.basePuncture)| ≤
      (P.halfBaseModulus + B + 2 * P.sliceParam) / π * 1.36 := by
    rw [abs_mul, abs_of_nonneg hq0]; exact mul_le_mul_of_nonneg_left hg hq0
  have h5 : ((P.halfBaseModulus + B + 2 * P.sliceParam) / π * TubeModelGeometry.arctanSinh (48 * (u - ↑j * P.halfBaseModulus) / P.basePuncture) + ↑j * (P.halfBaseModulus + 1 * B) -
      ↑j * (P.halfBaseModulus + B)) = (P.halfBaseModulus + B + 2 * P.sliceParam) / π * TubeModelGeometry.arctanSinh (48 * (u - ↑j * P.halfBaseModulus) / P.basePuncture) := by ring
  rw [h5]
  unfold LengthIndependentData.collarMargin at hmg
  rw [hAB] at hmg
  have := H.isAdmissible.one_le_neckShift; have := H.le_halfBaseModulus; have := H.bumpRadius_pos
  have hl0 : P.baseModulus = 2 * P.halfBaseModulus := by unfold LengthIndependentData.halfBaseModulus; ring
  rw [hl0] at hmg
  have h6 := mul_le_mul_of_nonneg_right hq (show (0:ℝ) ≤ 1.36 by norm_num)
  norm_num at h6 habs ⊢
  linarith

end MonopoleEquations.DensityPositivity
