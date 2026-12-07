import MonopoleEquations.WeightedAnalysis.ConjugatedZerothOrderBounds
import MonopoleEquations.WeightedAnalysis.NegationEquivariance
open scoped Quaternion Topology RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath
open ModelOperatorWeights

theorem coefficientsScaledBoundedEquivariant_holds [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] [Fact WeightClassProperties] [Fact ScaledDerivBoundedCalculus] [Fact WeightProperties] [Fact FieldComponentProperties] [Fact SymbolComplexStructureProperties]
    [Fact MassTermProperties] [Fact SeedReferenceProperties] [Fact FrameChangeActionProperties] : CoefficientsScaledBoundedEquivariant := fun D hD =>
  ⟨isScaledDerivBoundedFamily_symmetricModelPart hD, isScaledDerivBoundedFamily_fiberDirectionPart hD, isScaledDerivBoundedFamily_remainderPart hD, isScaledDerivBoundedFamily_modelCoefficient hD, fun s => isScaledDerivBounded_conjugatedZerothOrderPart hD s, fun s => isRapidlyDecaying_cutoff_smul_fiberDirectionPart hD s,
    fun j => isScaledDerivBoundedFamily_smul_basePotential hD j, isScaledDerivBoundedFamily_firstFiberPotential hD, isScaledDerivBoundedFamily_secondFiberPotential hD, deformationParts_intertwine_negationSymmetries D hD⟩

instance instFactMetricTameness
    [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] [Fact WeightClassProperties] [Fact ScaledDerivBoundedCalculus] [Fact WeightProperties] [Fact FieldComponentProperties] [Fact SymbolComplexStructureProperties]
    [Fact MassTermProperties] [Fact SeedReferenceProperties] [Fact FrameChangeActionProperties] : Fact CoefficientsScaledBoundedEquivariant := ⟨coefficientsScaledBoundedEquivariant_holds⟩
end MonopoleEquations
