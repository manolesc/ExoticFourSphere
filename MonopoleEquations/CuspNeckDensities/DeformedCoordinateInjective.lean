import MonopoleEquations.CuspNeckDensities.DeformedCoordinateNearCusp
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.DeformedCoordinateInjectivity
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

lemma collarStretch_injective (P : LengthIndependentData) (h : P.IsAdmissible) (τ B : ℝ) (hB : P.baseBound - 1 < B) :
    Function.Injective (P.collarStretch (smoothStep (τ - 4)) B) := by
  have hm : StrictMono (periodicCollarStretch P.basePuncture P.halfBaseModulus P.sliceParam (smoothStep (τ - 4)) B) :=
    strictMono_of_deriv_pos (h.isSmoothDiffeoFamily_collarStretch.2 _ B (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _) hB)
  intro z w hzw
  simp only [LengthIndependentData.collarStretch] at hzw
  have hre := congrArg Complex.re hzw
  have him := congrArg Complex.im hzw
  simp at hre him
  apply Complex.ext
  · exact hm.injective hre
  · exact him

lemma horizontalShear_injective (g : ℝ → ℝ) (a : ℝ) : Function.Injective (horizontalShear g a) := by
  intro z w hzw
  simp only [horizontalShear] at hzw
  have him := congrArg Complex.im hzw
  simp at him
  rw [him] at hzw
  exact add_right_cancel hzw

section
variable [Fact ModulusTransitionPropertiesHold] [Fact TwoArtanhHalfProperties] [Fact BubbleTwistProperties] [Fact PunctureEstimatesHold]

lemma deformedCoordinateAtBaseModulus_injective [Fact LatticeTransplantSmoothFamily] [Fact SmoothDiffeoFamilyClosure] (P : LengthIndependentData) (h : P.IsAdmissible) (τ B : ℝ) (hB : P.baseBound - 1 < B) :
    Function.Injective (P.deformedCoordinateAtBaseModulus τ B) := by
  have hl : 10 < P.baseModulus := by linarith [le_baseModulus P h]
  have e : P.deformedCoordinateAtBaseModulus τ B = P.collarStretch (smoothStep (τ - 4)) B ∘ horizontalShear P.twists.angularTwist (smoothStep (τ - 2) * P.baseModulus / 2) ∘
      latticeTransplant P.baseModulus (scaledBubbleTwist P.twists.radialTwist P.baseModulus (1 - smoothStep (τ - 2))) := by
    simp only [LengthIndependentData.deformedCoordinateAtBaseModulus, LengthIndependentData.shearedCoordinate, twistedCoordinate_baseModulus P h]
  rw [e]
  exact (collarStretch_injective P h τ B hB).comp ((horizontalShear_injective _ _).comp (latticeTransplant_scaledBubbleTwist_injective hl P.twists _))

lemma deformedCoordinateAtBaseModulus_puncture (P : LengthIndependentData) (h : P.IsAdmissible) (τ B : ℝ) (j k : ℤ) :
    P.deformedCoordinateAtBaseModulus τ B (rectangularLatticePoint P.baseModulus j k + P.basePuncture) = latticePoint (P.firstPeriod τ B) (P.secondPeriod τ B) (j, k) + P.polePosition τ B ∧
    P.deformedCoordinateAtBaseModulus τ B (rectangularLatticePoint P.baseModulus j k - P.basePuncture) = latticePoint (P.firstPeriod τ B) (P.secondPeriod τ B) (j, k) - P.polePosition τ B := by
  have hl := le_baseModulus P h
  have hl' : 10 < P.baseModulus := by linarith
  obtain ⟨hs, hs1⟩ := basePuncture_pos_and_le P h
  have hg : P.twists.angularTwist (2 * π * k) = k := by simpa using angularTwist_add_int_mul_two_pi_of_abs_le P.twists (θ := 0) (by simp) k
  have hP : P.halfBaseModulus = P.baseModulus / 2 := rfl
  constructor
  · have hW0 : P.twistedCoordinate P.baseModulus (1 - smoothStep (τ - 2)) (rectangularLatticePoint P.baseModulus j k + P.basePuncture) = rectangularLatticePoint P.baseModulus j k + P.basePuncture := by
      rw [twistedCoordinate_baseModulus P h]; exact (latticeTransplant_scaledBubbleTwist_puncture hl' P.twists _ j k).1
    have hX : P.deformedCoordinateAtBaseModulus τ B (rectangularLatticePoint P.baseModulus j k + P.basePuncture) =
        ((periodicCollarStretch P.basePuncture P.halfBaseModulus P.sliceParam (smoothStep (τ - 4)) B (j * P.baseModulus + P.basePuncture + smoothStep (τ - 2) * P.baseModulus / 2 * k) : ℝ) : ℂ) +
          ((2 * π * k : ℝ) : ℂ) * I := by
      simp only [LengthIndependentData.deformedCoordinateAtBaseModulus, LengthIndependentData.shearedCoordinate, Function.comp_apply, hW0, horizontalShear, LengthIndependentData.collarStretch]
      have him : (rectangularLatticePoint P.baseModulus j k + (P.basePuncture : ℂ)).im = 2 * π * k := by simp [rectangularLatticePoint]; ring
      rw [him, hg]
      congr 3 <;> (simp [rectangularLatticePoint]; try ring)
    rw [hX]
    by_cases hτ : τ ≤ 4
    · have s4 : smoothStep (τ - 4) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      rw [s4, periodicCollarStretch_zero]
      apply Complex.ext <;> simp [latticePoint, LengthIndependentData.firstPeriod, LengthIndependentData.secondPeriod, LengthIndependentData.polePosition, s4] <;> ring
    · have s2 : smoothStep (τ - 2) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
      have er : (j : ℝ) * P.baseModulus + P.basePuncture + smoothStep (τ - 2) * P.baseModulus / 2 * k = ((2 * j + k : ℤ) : ℝ) * P.halfBaseModulus + P.basePuncture := by
        rw [s2, hP]; push_cast; ring
      rw [er, periodicCollarStretch_mul_add_of_half_le hs (by linarith) (by linarith) _ (by linarith) (by linarith)]
      apply Complex.ext <;> simp [latticePoint, LengthIndependentData.firstPeriod, LengthIndependentData.secondPeriod, LengthIndependentData.polePosition, s2, hP] <;> ring
  · have hW0 : P.twistedCoordinate P.baseModulus (1 - smoothStep (τ - 2)) (rectangularLatticePoint P.baseModulus j k - P.basePuncture) = rectangularLatticePoint P.baseModulus j k - P.basePuncture := by
      rw [twistedCoordinate_baseModulus P h]; exact (latticeTransplant_scaledBubbleTwist_puncture hl' P.twists _ j k).2
    have hX : P.deformedCoordinateAtBaseModulus τ B (rectangularLatticePoint P.baseModulus j k - P.basePuncture) =
        ((periodicCollarStretch P.basePuncture P.halfBaseModulus P.sliceParam (smoothStep (τ - 4)) B (j * P.baseModulus - P.basePuncture + smoothStep (τ - 2) * P.baseModulus / 2 * k) : ℝ) : ℂ) +
          ((2 * π * k : ℝ) : ℂ) * I := by
      simp only [LengthIndependentData.deformedCoordinateAtBaseModulus, LengthIndependentData.shearedCoordinate, Function.comp_apply, hW0, horizontalShear, LengthIndependentData.collarStretch]
      have him : (rectangularLatticePoint P.baseModulus j k - (P.basePuncture : ℂ)).im = 2 * π * k := by simp [rectangularLatticePoint]; ring
      rw [him, hg]
      congr 3 <;> (simp [rectangularLatticePoint]; try ring)
    rw [hX]
    by_cases hτ : τ ≤ 4
    · have s4 : smoothStep (τ - 4) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      rw [s4, periodicCollarStretch_zero]
      apply Complex.ext <;> simp [latticePoint, LengthIndependentData.firstPeriod, LengthIndependentData.secondPeriod, LengthIndependentData.polePosition, s4] <;> ring
    · have s2 : smoothStep (τ - 2) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
      have er : (j : ℝ) * P.baseModulus - P.basePuncture + smoothStep (τ - 2) * P.baseModulus / 2 * k = ((2 * j + k : ℤ) : ℝ) * P.halfBaseModulus + -P.basePuncture := by
        rw [s2, hP]; push_cast; ring
      rw [er, periodicCollarStretch_mul_add_of_le_neg_half hs (by linarith) (by linarith) _ (by linarith) (by linarith)]
      apply Complex.ext <;> simp [latticePoint, LengthIndependentData.firstPeriod, LengthIndependentData.secondPeriod, LengthIndependentData.polePosition, s2, hP] <;> ring

lemma mem_offPunctures_iff (P : LengthIndependentData) (h : P.IsAdmissible) (x : ℂ) :
    x ∈ offPunctures P.baseModulus ↔ ∀ j k : ℤ, x ≠ rectangularLatticePoint P.baseModulus j k + P.basePuncture ∧ x ≠ rectangularLatticePoint P.baseModulus j k - P.basePuncture := by
  have hl' : 10 < P.baseModulus := by linarith [le_baseModulus P h]
  exact (((Fact.out : PunctureEstimatesHold) P.baseModulus hl').isOpen_offPunctures_and_invariant.2 x 0 0).2.2

theorem mem_offPunctures_iff_mem_latticeBumpSumDomain [Fact LatticeTransplantSmoothFamily] [Fact SmoothDiffeoFamilyClosure] (P : LengthIndependentData) (h : P.IsAdmissible) :
    ∀ τ B, P.baseBound - 1 < B → ∀ x, x ∈ offPunctures P.baseModulus ↔ (P.firstPeriod τ B, P.secondPeriod τ B, P.polePosition τ B, P.deformedCoordinateAtBaseModulus τ B x) ∈ latticeBumpSumDomain := by
  intro τ B hB x
  have hl := le_baseModulus P h
  have hR : P.bumpRadius = P.baseModulus + 10 := rfl
  have hB0 := h.ten_mul_radius_le_stretchThreshold
  have hdet : (P.secondPeriod τ B * conj (P.firstPeriod τ B)).im ≠ 0 := by
    have hb := Real.smoothTransition.nonneg (τ - 4)
    have : 0 < P.baseModulus + 2 * smoothStep (τ - 4) * B := by nlinarith
    simp [LengthIndependentData.firstPeriod, LengthIndependentData.secondPeriod]
    exact this.ne'
  have inj := deformedCoordinateAtBaseModulus_injective P h τ B hB
  rw [mem_offPunctures_iff P h]
  simp only [latticeBumpSumDomain, mem_ofPred_eq]
  constructor
  · intro hx
    refine ⟨hdet, fun m => ⟨fun heq => ?_, fun heq => ?_⟩⟩
    · obtain ⟨j, k⟩ := m
      apply (hx j k).1
      apply inj
      rw [(deformedCoordinateAtBaseModulus_puncture P h τ B j k).1]; linear_combination heq
    · obtain ⟨j, k⟩ := m
      apply (hx j k).2
      apply inj
      rw [(deformedCoordinateAtBaseModulus_puncture P h τ B j k).2]; linear_combination heq
  · rintro ⟨-, hm⟩ j k
    constructor
    · intro hxe; apply (hm (j, k)).1; rw [hxe, (deformedCoordinateAtBaseModulus_puncture P h τ B j k).1]; ring
    · intro hxe; apply (hm (j, k)).2; rw [hxe, (deformedCoordinateAtBaseModulus_puncture P h τ B j k).2]; ring
end

end MonopoleEquations.DeformedCoordinateInjectivity
