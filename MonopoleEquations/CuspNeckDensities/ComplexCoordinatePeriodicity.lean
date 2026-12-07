import MonopoleEquations.CuspNeckDensities.CoordinatePeriodicity
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.LatticeTransplantCoordinates
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

section
variable [Fact ModulusTransitionPropertiesHold] [Fact BubbleTwistProperties] [Fact LatticeTransplantSmoothFamily] [Fact TwoArtanhHalfProperties] [Fact CollarStretchFamilyProperties] [Fact PunctureEstimatesHold] [Fact SmoothDiffeoFamilyClosure] [Fact SmoothDiffeoFamilyOfRealCoord]

theorem complexCoordinate_add_latticePoint (P : LengthIndependentData) (h : P.IsAdmissible) : ∀ τ B, P.baseBound - 1 < B → ∀ x j k,
    P.complexCoordinate τ B (x + rectangularLatticePoint P.baseModulus j k) = P.complexCoordinate τ B x + P.periodLatticePoint τ B j k ∧
    P.deformedCoordinateAtBaseModulus τ B (x + rectangularLatticePoint P.baseModulus j k) = P.deformedCoordinateAtBaseModulus τ B x + latticePoint (P.firstPeriod τ B) (P.secondPeriod τ B) (j, k) := by
  intro τ B _ x j k
  have h0 := ten_lt_baseModulus h
  have hL : 10 < P.rampedModulus τ := by linarith [((rampedModulus_spec P h).2 τ).1]
  rcases le_or_gt τ 4 with hτ | hτ
  · have hb : smoothStep (τ - 4) = 0 := smoothStep_eq_zero_of_nonpos (by linarith)
    have hφ := rotationAngle_eq_zero_of_le_five (by linarith : τ ≤ 5)
    constructor
    · rw [complexCoordinate_eq_deformedCoordinate_of_le_five P (by linarith), complexCoordinate_eq_deformedCoordinate_of_le_five P (by linarith)]
      simp only [LengthIndependentData.deformedCoordinate, Function.comp, hb, collarStretch_zero_apply]
      rw [shearedCoordinate_add_latticePoint P h hL x j k]
      simp only [LengthIndependentData.periodLatticePoint, hb, hφ, rectangularLatticePoint]; push_cast; ring
    · simp only [LengthIndependentData.deformedCoordinateAtBaseModulus, Function.comp, hb, collarStretch_zero_apply]
      rw [shearedCoordinate_add_latticePoint P h h0 x j k]
      simp only [LengthIndependentData.firstPeriod, LengthIndependentData.secondPeriod, latticePoint, hb, rectangularLatticePoint]; push_cast; ring
  · have hσ : smoothStep (τ - 2) = 1 := smoothStep_eq_one_of_one_le (by linarith)
    have hl : P.rampedModulus τ = P.baseModulus := rampedModulus_eq_baseModulus_of_nonneg h (by linarith)
    have hP0 : P.halfBaseModulus ≠ 0 := by simp only [LengthIndependentData.halfBaseModulus]; linarith
    have hw := shearedCoordinate_add_latticePoint P h h0 (σ := 1) x j k
    obtain ⟨m, hm⟩ : ∃ m : ℤ, m = 2 * j + k := ⟨_, rfl⟩
    have hmr : (m : ℝ) = 2 * j + k := by rw [hm]; push_cast; ring
    have hre : (P.shearedCoordinate P.baseModulus 1 (x + rectangularLatticePoint P.baseModulus j k)).re = (P.shearedCoordinate P.baseModulus 1 x).re + m * P.halfBaseModulus := by
      rw [hw, hmr]; simp [rectangularLatticePoint, LengthIndependentData.halfBaseModulus]; ring
    have him : (P.shearedCoordinate P.baseModulus 1 (x + rectangularLatticePoint P.baseModulus j k)).im = (P.shearedCoordinate P.baseModulus 1 x).im + 2 * π * k := by
      rw [hw]; simp [rectangularLatticePoint, mul_comm]
    have hstt := (contDiff_quasiPeriodicStep_and_add_int_mul P h).2 (P.shearedCoordinate P.baseModulus 1 x).re m
    have hxi := periodicCollarStretch_add_int_mul (s0 := P.basePuncture) (s := P.sliceParam) (b := smoothStep (τ - 4)) (B := B) (u := (P.shearedCoordinate P.baseModulus 1 x).re) hP0 m
    constructor
    · simp only [LengthIndependentData.complexCoordinate, LengthIndependentData.deformedCoordinate, Function.comp, LengthIndependentData.collarStretch, hσ, hl]
      rw [hre, him, hxi, hstt]
      apply Complex.ext <;> simp [LengthIndependentData.periodLatticePoint, hσ, hl, hmr, LengthIndependentData.halfBaseModulus] <;> ring
    · simp only [LengthIndependentData.deformedCoordinateAtBaseModulus, Function.comp, LengthIndependentData.collarStretch, hσ]
      rw [hre, him, hxi]
      apply Complex.ext <;> simp [LengthIndependentData.firstPeriod, LengthIndependentData.secondPeriod, latticePoint, hmr, LengthIndependentData.halfBaseModulus, hσ] <;> ring

end
end MonopoleEquations.LatticeTransplantCoordinates
