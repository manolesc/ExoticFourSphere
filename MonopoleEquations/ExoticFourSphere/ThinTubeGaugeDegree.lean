import MonopoleEquations.GeometricFamilyAssembly.BubbleGluingConditions
import MonopoleEquations.ThinTubeGluing.TubeCoveringCharts
import MonopoleEquations.APrioriEstimates.GeometryAndDegreeReduction

namespace MonopoleEquations

def ThinTubeGaugeDegreeNonzero : Prop := GaugeDegreeNonzero HasThinTubeEnd

theorem existsExoticFourSphere_of_degree_and_geometry [Fact SphereEquationDegreeEqZero] [Fact ReductionToGeometryAndDegree] [Fact BubbleGluing.ThinTubeGeometricFamilyExists] [Fact ThinTubeGaugeDegreeNonzero] : ExistsExoticFourSphere :=
  exoticSmoothStructure_of Fact.out ((Fact.out : ReductionToGeometryAndDegree) HasThinTubeEnd (Fact.out : BubbleGluing.ThinTubeGeometricFamilyExists) (Fact.out : ThinTubeGaugeDegreeNonzero))

instance instFactExistsExoticFourSphere
    [Fact SphereEquationDegreeEqZero] [Fact ReductionToGeometryAndDegree] [Fact BubbleGluing.ThinTubeGeometricFamilyExists] [Fact ThinTubeGaugeDegreeNonzero] : Fact ExistsExoticFourSphere :=
  ⟨existsExoticFourSphere_of_degree_and_geometry⟩

end MonopoleEquations
