import MonopoleEquations.RadialAndCylinderGauges.HyperbolicProductSeedEquations
import MonopoleEquations.RadialAndCylinderGauges.ReferenceConfigurationSymmetry
import MonopoleEquations.RadialAndCylinderGauges.FieldEquationsLocality
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations HyperbolicProductSeedField

theorem seedReferenceProperties_holds [Fact FieldEquationsCoordFormulas] [Fact FrameChangeActionProperties] [Fact InterpolatedMetricFamilyProperties] : SeedReferenceProperties :=
  ⟨contDiff_hyperbolicProductSeed, exists_bound_iteratedFDerivNorm_hyperbolicProductSeed, sq_norm_basePointSpinor, fun z => ⟨hyperbolicProductSeed_eq_negationLift_neg z, hyperbolicProductSeed_eq_reflectionLift_negConj z⟩,
    fun t₀ t' z => ⟨fieldEquations_hyperbolicProductSeed t₀ t' z, defectDensity_hyperbolicProductSeed t₀ t' z, spinorCovariantDeriv_hyperbolicProductSeed z, antiSelfDualFieldStrength_hyperbolicProductSeed z, sumOfSquaresCurrentRe_hyperbolicProductSeed t₀ t' z, sumOfSquaresCurrentIm_hyperbolicProductSeed t₀ t' z⟩,
    fun τ hτ y => ⟨contDiffOn_referenceConfiguration τ hτ y, referenceConfiguration_of_one_le_norm τ y, fun z hz => ⟨referenceConfiguration_eq_negationLift_neg τ y z, referenceConfiguration_eq_reflectionLift_negConj τ y z, referenceConfiguration_components τ y z hz⟩⟩,
    fun _ _ _ _ _ h => ⟨fun t => ⟨fieldEquations_eq_of_eventuallyEq h t, sumOfSquaresCurrent_eq_of_eventuallyEq h t⟩, fun t₀ t' => defectDensity_eq_of_eventuallyEq h t₀ t', warpedMetric_scalarCurvature_eq_of_eventuallyEq h,
      fun t v v' hv => linearizedEquations_gaugeFixing_eq_of_eventuallyEq h t v v' hv⟩⟩

instance instFactSeedReferenceProperties [Fact FieldEquationsCoordFormulas] [Fact FrameChangeActionProperties] [Fact InterpolatedMetricFamilyProperties] :
    Fact SeedReferenceProperties := ⟨seedReferenceProperties_holds⟩

end MonopoleEquations
