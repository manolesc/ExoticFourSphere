import MonopoleEquations.RadialAndCylinderGauges.BranchedFrameSmoothness

open scoped Quaternion RealInnerProductSpace ContDiff Topology

noncomputable section

namespace MonopoleEquations

open PlanarFieldEquations BranchedFramePolynomialLift

theorem admissiblePerturbationOperations [Fact FrameChangeActionProperties] [Fact BranchedCoverMetricProperties] : AdmissiblePerturbationOperations :=
  ⟨fun _ _ _ _ e l h => admissiblePerturbation_linearCombination e l h,
    fun _ _ _ hR he => ⟨admissiblePerturbation_polynomialToBranchedFrame (by linarith) he, admissiblePerturbation_reflectPolynomialMap he⟩,
    fun _ e l => ⟨polynomialToBranchedFrame_linearCombination e l, reflectPolynomialMap_linearCombination e l⟩⟩

instance instFactAdmissiblePerturbationOperations [Fact FrameChangeActionProperties] [Fact BranchedCoverMetricProperties] : Fact AdmissiblePerturbationOperations :=
  ⟨admissiblePerturbationOperations⟩

end MonopoleEquations
