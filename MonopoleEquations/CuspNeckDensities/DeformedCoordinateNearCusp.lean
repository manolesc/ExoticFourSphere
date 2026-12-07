import MonopoleEquations.CuspNeckDensities.ScaledBubbleTwistInjective
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.DeformedCoordinateInjectivity
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

lemma basePuncture_pos_and_le [Fact PunctureEstimatesHold] (P : LengthIndependentData) (h : P.IsAdmissible) : 0 < P.basePuncture ∧ P.basePuncture ≤ 1 / 121 := by
  have hl : 10 < P.baseModulus := by linarith [le_baseModulus P h]
  have hp := ((Fact.out : PunctureEstimatesHold) P.baseModulus hl).puncturePos_bounds
  have := exp_neg_two_mul_le hl
  have := Real.exp_pos (-(2 * P.baseModulus))
  unfold LengthIndependentData.basePuncture
  constructor <;> linarith

lemma shearedCoordinate_eq_twistedCoordinate_of_angularTwist_eq_zero (P : LengthIndependentData) (l σ : ℝ) (x : ℂ) (hg : P.twists.angularTwist (P.twistedCoordinate l (1 - σ) x).im = 0) :
    P.shearedCoordinate l σ x = P.twistedCoordinate l (1 - σ) x := by
  simp [LengthIndependentData.shearedCoordinate, horizontalShear, hg]

lemma angularTwist_twistedCoordinate_im_eq_zero_of_norm_lt_one (P : LengthIndependentData) (l σ : ℝ) (x : ℂ) (hW : ‖P.twistedCoordinate l (1 - σ) x‖ < 1) :
    P.twists.angularTwist (P.twistedCoordinate l (1 - σ) x).im = 0 :=
  angularTwist_eq_zero_of_abs_le P.twists (by linarith [Complex.abs_im_le_norm (P.twistedCoordinate l (1 - σ) x)])

section
variable [Fact ModulusTransitionPropertiesHold] [Fact TwoArtanhHalfProperties] [Fact BubbleTwistProperties] [Fact PunctureEstimatesHold]

lemma twistedCoordinate_cusp_bounds (P : LengthIndependentData) (h : P.IsAdmissible) (a : ℝ) (x : ℂ) (hx : ‖x‖ < 1)
    (hc : 2 < |logNorm (twistCoordOfLog P.baseModulus x)| ∨ x = P.basePuncture ∨ x = -P.basePuncture) :
    ‖P.twistedCoordinate P.baseModulus a x‖ < 1 ∧ P.basePuncture / 2 ≤ |(P.twistedCoordinate P.baseModulus a x).re| ∧ (0 < (P.twistedCoordinate P.baseModulus a x).re ↔ 0 < x.re) := by
  have hl : 10 < P.baseModulus := by linarith [le_baseModulus P h]
  obtain ⟨hs, hs1⟩ := basePuncture_pos_and_le P h
  rw [twistedCoordinate_baseModulus P h a]
  rcases hc with hc | rfl | rfl
  · obtain ⟨h1, -, h3, h4, -⟩ := latticeTransplant_scaledBubbleTwist_near_puncture hl P.twists a x hx hc
    exact ⟨by linarith, by unfold LengthIndependentData.basePuncture; linarith, h4⟩
  · have e := (latticeTransplant_scaledBubbleTwist_puncture hl P.twists a 0 0).1
    simp only [latticePoint_zero_zero, zero_add] at e
    have e' : latticeTransplant P.baseModulus (scaledBubbleTwist P.twists.radialTwist P.baseModulus a) (P.basePuncture : ℂ) = (P.basePuncture : ℂ) := e
    rw [e']
    simp only [Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    exact ⟨by linarith, by linarith, trivial⟩
  · have e := (latticeTransplant_scaledBubbleTwist_puncture hl P.twists a 0 0).2
    simp only [latticePoint_zero_zero, zero_sub] at e
    have e' : latticeTransplant P.baseModulus (scaledBubbleTwist P.twists.radialTwist P.baseModulus a) (-(P.basePuncture : ℂ)) = -(P.basePuncture : ℂ) := e
    rw [e']
    simp only [Complex.neg_re, Complex.ofReal_re, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_neg, abs_of_pos hs]
    exact ⟨by linarith, by linarith, trivial⟩

lemma deformedCoordinateAtBaseModulus_eq_of_cusp (P : LengthIndependentData) (h : P.IsAdmissible) (τ B : ℝ) (x : ℂ) (hx : ‖x‖ < 1)
    (hc : 2 < |logNorm (twistCoordOfLog P.baseModulus x)| ∨ x = P.basePuncture ∨ x = -P.basePuncture) :
    (0 < x.re → P.deformedCoordinateAtBaseModulus τ B x = P.twistedCoordinate P.baseModulus (1 - smoothStep (τ - 2)) x + (smoothStep (τ - 4) * B / 2 : ℝ) ∧
      quasiPeriodicStep P.basePuncture P.halfBaseModulus (P.shearedCoordinate P.baseModulus (smoothStep (τ - 2)) x).re = 1) ∧
    (x.re ≤ 0 → P.deformedCoordinateAtBaseModulus τ B x = P.twistedCoordinate P.baseModulus (1 - smoothStep (τ - 2)) x - (smoothStep (τ - 4) * B / 2 : ℝ) ∧
      quasiPeriodicStep P.basePuncture P.halfBaseModulus (P.shearedCoordinate P.baseModulus (smoothStep (τ - 2)) x).re = 0) := by
  obtain ⟨hW, hr, hsg⟩ := twistedCoordinate_cusp_bounds P h (1 - smoothStep (τ - 2)) x hx hc
  obtain ⟨hs, hs1⟩ := basePuncture_pos_and_le P h
  have hl := le_baseModulus P h
  have hP : P.halfBaseModulus = P.baseModulus / 2 := rfl
  have hWe := shearedCoordinate_eq_twistedCoordinate_of_angularTwist_eq_zero P P.baseModulus (smoothStep (τ - 2)) x (angularTwist_twistedCoordinate_im_eq_zero_of_norm_lt_one P _ _ x hW)
  set W' := P.twistedCoordinate P.baseModulus (1 - smoothStep (τ - 2)) x with hW'
  have hX : P.deformedCoordinateAtBaseModulus τ B x = ((periodicCollarStretch P.basePuncture P.halfBaseModulus P.sliceParam (smoothStep (τ - 4)) B W'.re : ℝ) : ℂ) + (W'.im : ℂ) * I := by
    simp only [LengthIndependentData.deformedCoordinateAtBaseModulus, Function.comp_apply, hWe, LengthIndependentData.collarStretch]
  have hre := Complex.abs_re_le_norm W'
  rw [abs_le] at hre
  constructor
  · intro hx0
    have hpos := hsg.2 hx0
    rw [abs_of_pos hpos] at hr
    have e := periodicCollarStretch_mul_add_of_half_le (P := P.halfBaseModulus) (s := P.sliceParam) (b := smoothStep (τ - 4)) (B := B) hs (by linarith) (by linarith) 0
      (r := W'.re) hr (by linarith)
    simp only [Int.cast_zero, zero_mul, zero_add] at e
    refine ⟨?_, ?_⟩
    · rw [hX, e]; apply Complex.ext <;> simp; ring
    · rw [hWe]; exact quasiPeriodicStep_eq_one (P := P.halfBaseModulus) hs (by linarith) hr (by linarith)
  · intro hx0
    have hneg : W'.re ≤ 0 := by
      by_contra hc'; push Not at hc'; linarith [hsg.1 hc']
    rw [abs_of_nonpos hneg] at hr
    have e := periodicCollarStretch_mul_add_of_le_neg_half (P := P.halfBaseModulus) (s := P.sliceParam) (b := smoothStep (τ - 4)) (B := B) hs (by linarith) (by linarith) 0
      (r := W'.re) (by linarith) (by linarith)
    simp only [Int.cast_zero, zero_mul, zero_add, zero_sub] at e
    refine ⟨?_, ?_⟩
    · rw [hX, e]; apply Complex.ext <;> simp <;> ring
    · rw [hWe]; exact quasiPeriodicStep_eq_zero (P := P.halfBaseModulus) hs (by linarith) (by linarith) (by linarith)

lemma rampedModulus_eq_baseModulus_of_nonneg (P : LengthIndependentData) (h : P.IsAdmissible) {τ : ℝ} (hτ : 0 ≤ τ) : P.rampedModulus τ = P.baseModulus := by
  unfold LengthIndependentData.rampedModulus; rw [h.isSmoothPositivePart.eq_zero_of_le_neg_one _ (by linarith)]; simp

theorem deformedCoordinate_and_complexCoordinate_eq_of_cusp (P : LengthIndependentData) (h : P.IsAdmissible) : ∀ τ B, P.baseBound - 1 < B → ∀ x, ‖x‖ < 1 →
    2 < |logNorm (twistCoordOfLog P.baseModulus x)| ∨ x = P.basePuncture ∨ x = -P.basePuncture →
    (0 < x.re → P.deformedCoordinateAtBaseModulus τ B x = P.twistedCoordinate P.baseModulus (1 - smoothStep (τ - 2)) x + (smoothStep (τ - 4) * B / 2 : ℝ) ∧
      P.complexCoordinate τ B x = P.twistedCoordinate (P.rampedModulus τ) (1 - smoothStep (τ - 2)) x + (smoothStep (τ - 4) * B / 2 : ℝ)) ∧
    (x.re ≤ 0 → P.deformedCoordinateAtBaseModulus τ B x = P.twistedCoordinate P.baseModulus (1 - smoothStep (τ - 2)) x - (smoothStep (τ - 4) * B / 2 : ℝ) ∧
      P.complexCoordinate τ B x = P.twistedCoordinate (P.rampedModulus τ) (1 - smoothStep (τ - 2)) x - (smoothStep (τ - 4) * B / 2 : ℝ) + LengthIndependentData.rotationAngle τ * I) := by
  intro τ B _ x hx hc
  obtain ⟨hpos, hneg⟩ := deformedCoordinateAtBaseModulus_eq_of_cusp P h τ B x hx hc
  rcases lt_or_ge τ 0 with hτ | hτ
  · have s2 : smoothStep (τ - 2) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    have s4 : smoothStep (τ - 4) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    have s5 : smoothStep (τ - 5) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    have hZ : P.complexCoordinate τ B x = P.twistedCoordinate (P.rampedModulus τ) 1 x := by
      simp [LengthIndependentData.complexCoordinate, LengthIndependentData.deformedCoordinate, LengthIndependentData.collarStretch, LengthIndependentData.shearedCoordinate, LengthIndependentData.rotationAngle, horizontalShear, s2, s4, s5, periodicCollarStretch_zero]
    refine ⟨fun hx0 => ⟨(hpos hx0).1, ?_⟩, fun hx0 => ⟨(hneg hx0).1, ?_⟩⟩
    · rw [hZ, s2, s4]; simp
    · rw [hZ, s2, s4, LengthIndependentData.rotationAngle, s5]; simp
  · have hlτ := rampedModulus_eq_baseModulus_of_nonneg P h hτ
    have hZ : P.complexCoordinate τ B x = P.deformedCoordinateAtBaseModulus τ B x +
        ((LengthIndependentData.rotationAngle τ * (1 - quasiPeriodicStep P.basePuncture P.halfBaseModulus (P.shearedCoordinate P.baseModulus (smoothStep (τ - 2)) x).re) : ℝ) : ℂ) * I := by
      simp only [LengthIndependentData.complexCoordinate, LengthIndependentData.deformedCoordinate, LengthIndependentData.deformedCoordinateAtBaseModulus, hlτ]
    refine ⟨fun hx0 => ⟨(hpos hx0).1, ?_⟩, fun hx0 => ⟨(hneg hx0).1, ?_⟩⟩
    · rw [hZ, hlτ, (hpos hx0).2, (hpos hx0).1]; simp
    · rw [hZ, hlτ, (hneg hx0).2, (hneg hx0).1]; simp
end

end MonopoleEquations.DeformedCoordinateInjectivity
