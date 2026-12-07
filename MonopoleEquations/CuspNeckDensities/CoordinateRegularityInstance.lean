import MonopoleEquations.CuspNeckDensities.ComplexCoordinatePeriodicity
import MonopoleEquations.CuspNeckDensities.TwistedPunctureCoordinates
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.SurfaceDegenerationHypotheses

theorem coordinateRegularityHolds_holds [Fact ModulusTransitionPropertiesHold] [Fact BubbleTwistProperties] [Fact LatticeTransplantSmoothFamily] [Fact TwoArtanhHalfProperties] [Fact PunctureEstimatesHold] [Fact NeckRescalingFamilyProperties]
    [Fact SmoothDiffeoFamilyClosure] [Fact SmoothDiffeoFamilyOfRealCoord] [Fact CollarStretchFamilyProperties] : CoordinateRegularityHolds := fun P h =>
  { isSmoothDiffeoFamily_twistedCoordinate := MonopoleEquations.LatticeTransplantCoordinates.isSmoothDiffeoFamily_twistedCoordinate P h
    isSmoothDiffeoFamily_shearedCoordinate := MonopoleEquations.LatticeTransplantCoordinates.isSmoothDiffeoFamily_shearedCoordinate P h
    isSmoothDiffeoFamily_deformedCoordinate := MonopoleEquations.LatticeTransplantCoordinates.isSmoothDiffeoFamily_coordinates P h
    contDiff_rampedModulus := MonopoleEquations.LatticeTransplantCoordinates.rampedModulus_spec P h
    twistedCoordinate_map_add_latticePoint := MonopoleEquations.LatticeTransplantCoordinates.twistedCoordinate_lattice_equivariant P h
    twistCoordOfLog_twistedCoordinate := fun _ a hl x => ⟨fun hx => MonopoleEquations.LatticeTransplantCoordinates.twistCoordOfLog_twistedCoordinate P h hl a hx, MonopoleEquations.LatticeTransplantCoordinates.twistedCoordinate_eq_modulusChange P hl a x,
      MonopoleEquations.LatticeTransplantCoordinates.cuspDepth_twistedCoordinate P h hl a x⟩
    twistedCoordinate_baseModulus_zero := MonopoleEquations.LatticeTransplantCoordinates.twistedCoordinate_baseModulus_zero_apply P h
    complexCoordinate_eq_of_small_time := MonopoleEquations.LatticeTransplantCoordinates.complexCoordinate_eq_of_baseBound_sub_one_lt P h
    shearedCoordinate_eq_add_angularTwist := MonopoleEquations.LatticeTransplantCoordinates.shearedCoordinate_eq_add_angularTwist_of_three_le P h
    complexCoordinate_map_add_latticePoint := MonopoleEquations.LatticeTransplantCoordinates.complexCoordinate_add_latticePoint P h
    eq_translate_near_punctures := MonopoleEquations.SurfaceDegenerationHypotheses.TwistedPunctureCoordinates.coordinates_eq_twistedCoordinate_near_puncture P h
    mem_offPunctures_iff_mem_latticeBumpSumDomain := MonopoleEquations.SurfaceDegenerationHypotheses.TwistedPunctureCoordinates.mem_offPunctures_iff_mem_latticeBumpSumDomain P h
    reflection_involutive := MonopoleEquations.SurfaceDegenerationHypotheses.TwistedPunctureCoordinates.deformedCoordinate_reflection_eq_neg_conj P h }

instance instFactCoordinateRegularityHolds
    [Fact ModulusTransitionPropertiesHold] [Fact BubbleTwistProperties] [Fact LatticeTransplantSmoothFamily] [Fact TwoArtanhHalfProperties] [Fact PunctureEstimatesHold] [Fact NeckRescalingFamilyProperties]
    [Fact SmoothDiffeoFamilyClosure] [Fact SmoothDiffeoFamilyOfRealCoord] [Fact CollarStretchFamilyProperties] : Fact CoordinateRegularityHolds := ⟨coordinateRegularityHolds_holds⟩

end MonopoleEquations.SurfaceDegenerationHypotheses
