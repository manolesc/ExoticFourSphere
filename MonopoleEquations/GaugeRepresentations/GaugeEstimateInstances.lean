import MonopoleEquations.GaugeRepresentations.CurvatureEquationDefect
import MonopoleEquations.GaugeRepresentations.PointwiseUnitaryGaugeEstimate
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations

theorem pointwiseUnitaryGauge_holds : ExistsPointwiseUnitaryGauge := PointwiseGaugeDefect.pointwiseUnitaryGauge

theorem defectZeroSetEstimates_holds : DefectZeroSetEstimates := fun _ _ h₀ h' =>
  ⟨PointwiseGaugeDefect.exists_norm_le_norm_gaugeAction_of_defect_le h₀ h', PointwiseGaugeDefect.exists_nearBasePointOrbit_of_defect_le h₀ h', PointwiseGaugeDefect.exists_norm_add_le_norm_add_gaugeAction_of_inSlice⟩

instance instFactPointwiseUnitaryGauge : Fact ExistsPointwiseUnitaryGauge := ⟨pointwiseUnitaryGauge_holds⟩
instance instFactDefectZeroSetEstimates : Fact DefectZeroSetEstimates := ⟨defectZeroSetEstimates_holds⟩

end MonopoleEquations
