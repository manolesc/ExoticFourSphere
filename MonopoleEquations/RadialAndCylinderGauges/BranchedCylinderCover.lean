import MonopoleEquations.RadialAndCylinderGauges.BranchedCylinderPeriodicity
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations BranchedCylinderDescent

theorem branchedCylinderCoverProperties_holds [Fact FrameChangeActionProperties] [Fact ActionKernelProperties] [Fact ConformalCoordChangeCovariance] [Fact BranchedCoverMetricProperties] [Fact CylinderChartProperties] : BranchedCylinderCoverProperties := by
  have hA : FrameChangeActionProperties := Fact.out
  have hG : ActionKernelProperties := Fact.out
  have hcov : ConformalCoordChangeCovariance := Fact.out
  have hM : BranchedCoverMetricProperties := Fact.out
  have hCyl : CylinderChartProperties := Fact.out
  refine ⟨conformalCoordChange_expTwoThirds_univ hCyl hM, fun c => ⟨branchedOfCylinderFrame_toCylinderFrameOfBranched hA c, fun w => ?_, toCylinderFrameOfBranched_add_three_piMulI hA hG c, contDiff_toCylinderFrameOfBranched hA hCyl hM hcov c,
    fun h hh => ⟨isGaugePeriodic_of_isThreefoldEquivariant hA hh c, fun hc => isThreefoldEquivariant_of_isGaugePeriodic hA hh c hc⟩⟩,
    fun f h hf hh h3 hP => contDiffOn_branchedOfCylinderFrame_and_rightInverse hA hG f h hf hh h3 hP, isSmoothUnitaryGauge_comp_log_of_periodic,
    fun g c hg hc => toCylinderFrameOfBranched_gaugeAction hA hCyl hM hcov g c hg hc⟩
  obtain ⟨e1, e3⟩ := fiberPotentials_toCylinderFrameOfBranched hA c w
  obtain ⟨e4, e5⟩ := potentialRe_potentialIm_toCylinderFrameOfBranched hA c w
  exact ⟨norm_toCylinderFrameOfBranched hA c w, spinorField_expTwoThirds_eq_quaternionMul hA c w, e1, e3, e4, e5⟩

instance instFactBranchedCylinderCoverProperties
    [Fact FrameChangeActionProperties] [Fact ActionKernelProperties] [Fact ConformalCoordChangeCovariance] [Fact BranchedCoverMetricProperties] [Fact CylinderChartProperties] : Fact BranchedCylinderCoverProperties :=
  ⟨branchedCylinderCoverProperties_holds⟩

end MonopoleEquations
