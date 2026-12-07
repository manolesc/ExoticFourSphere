import MonopoleEquations.CuspNeckDensities.ReflectionSymmetry
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.SurfaceDegenerationHypotheses.TwistedPunctureCoordinates
open MonopoleEquations.BubbleGluing

theorem coordinates_eq_twistedCoordinate_near_puncture [Fact ModulusTransitionPropertiesHold] [Fact TwoArtanhHalfProperties] [Fact BubbleTwistProperties] [Fact PunctureEstimatesHold] (P : LengthIndependentData) (h : P.IsAdmissible) :
    ∀ τ B, P.baseBound - 1 < B → ∀ x, ‖x‖ < 1 → 2 < |logNorm (twistCoordOfLog P.baseModulus x)| ∨ x = P.basePuncture ∨ x = -P.basePuncture →
    (0 < x.re → P.deformedCoordinateAtBaseModulus τ B x = P.twistedCoordinate P.baseModulus (1 - smoothStep (τ - 2)) x + (smoothStep (τ - 4) * B / 2 : ℝ) ∧
      P.complexCoordinate τ B x = P.twistedCoordinate (P.rampedModulus τ) (1 - smoothStep (τ - 2)) x + (smoothStep (τ - 4) * B / 2 : ℝ)) ∧
    (x.re ≤ 0 → P.deformedCoordinateAtBaseModulus τ B x = P.twistedCoordinate P.baseModulus (1 - smoothStep (τ - 2)) x - (smoothStep (τ - 4) * B / 2 : ℝ) ∧
      P.complexCoordinate τ B x = P.twistedCoordinate (P.rampedModulus τ) (1 - smoothStep (τ - 2)) x - (smoothStep (τ - 4) * B / 2 : ℝ) + LengthIndependentData.rotationAngle τ * I) :=
  MonopoleEquations.DeformedCoordinateInjectivity.deformedCoordinate_and_complexCoordinate_eq_of_cusp P h

theorem mem_offPunctures_iff_mem_latticeBumpSumDomain [Fact ModulusTransitionPropertiesHold] [Fact TwoArtanhHalfProperties] [Fact BubbleTwistProperties] [Fact PunctureEstimatesHold] [Fact LatticeTransplantSmoothFamily] [Fact SmoothDiffeoFamilyClosure]
    (P : LengthIndependentData) (h : P.IsAdmissible) :
    ∀ τ B, P.baseBound - 1 < B → ∀ x, x ∈ offPunctures P.baseModulus ↔ (P.firstPeriod τ B, P.secondPeriod τ B, P.polePosition τ B, P.deformedCoordinateAtBaseModulus τ B x) ∈ latticeBumpSumDomain :=
  MonopoleEquations.DeformedCoordinateInjectivity.mem_offPunctures_iff_mem_latticeBumpSumDomain P h

theorem deformedCoordinate_reflection_eq_neg_conj [Fact ModulusTransitionPropertiesHold] [Fact TwoArtanhHalfProperties] [Fact BubbleTwistProperties] [Fact PunctureEstimatesHold] (P : LengthIndependentData) (h : P.IsAdmissible) :
    ∀ x, P.reflection (P.reflection x) = x ∧ (P.reflection x ∈ offPunctures P.baseModulus ↔ x ∈ offPunctures P.baseModulus) ∧ P.cuspDepthOfData (P.reflection x) = P.cuspDepthOfData x ∧
    ∀ τ B, 3 ≤ τ → P.baseBound - 1 < B → P.deformedCoordinateAtBaseModulus τ B (P.reflection x) = -conj (P.deformedCoordinateAtBaseModulus τ B x) :=
  MonopoleEquations.DeformedCoordinateInjectivity.reflection_symmetry_properties P h

end MonopoleEquations.SurfaceDegenerationHypotheses.TwistedPunctureCoordinates
