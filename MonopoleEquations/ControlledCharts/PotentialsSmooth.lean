import MonopoleEquations.ControlledCharts.TubeModelPotentialSmoothness
open scoped ContDiff Topology Real
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing

theorem potentialsSmooth [Fact DepthFunctionProperties] [Fact TubeDepthProperties] [Fact ProfileFunctionProperties] [Fact FaceSymmetryProperties] : PotentialsSmooth := by
  filter_upwards [PotentialSmoothness.eventually_constantChoiceProperties] with c G
  exact ⟨PotentialSmoothness.isSmoothNear_overlapCorrection_and_eventually_eq_zero G, fun t ht => PotentialSmoothness.isOpen_potentialDomain_and_isSmoothNear_potential G t ht, PotentialSmoothness.isSmoothNear_basePotential_prod G,
    fun t D ht p hp hR => PotentialSmoothness.isSmoothNear_tubeModelPotential G ht hp hR⟩

instance instFactPotentialsSmooth [Fact DepthFunctionProperties] [Fact TubeDepthProperties]
    [Fact ProfileFunctionProperties] [Fact FaceSymmetryProperties] : Fact PotentialsSmooth := ⟨potentialsSmooth⟩

end MonopoleEquations.BubbleGluing
