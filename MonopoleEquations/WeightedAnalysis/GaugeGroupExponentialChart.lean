import MonopoleEquations.WeightedAnalysis.ExponentialImageInGaugeGroup
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentations
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

set_option maxHeartbeats 1600000 in
open PlanarGaugeGroupExponential in
theorem gaugeGroupExponentialChart_holds [Fact ExistsCompletedEvaluation] [Fact RealizationAlgebraicIdentities] [Fact AlgebraOperationsBounded] [Fact FibreAlgebraGaugeGroupProperties] [Fact FibreAlgebraOperationsContinuousLinear] [Fact InclusionProperties]
    [Fact ContinuousExtensionProperties] : GaugeGroupExponentialChart := by
  intro D hD 𝒮 hM m hm
  have hE : ContinuousExtensionProperties := Fact.out
  have hI : InclusionProperties := Fact.out
  have hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
  have hWL := (Fact.out : FibreAlgebraOperationsContinuousLinear) 2 2 MatterSpace bifundamentalDoubletFirstRep hV
  obtain ⟨L, hL⟩ := hWL.1
  have hmkg : ∀ g a p q, (FibreAlgebra.mk g a p q : ModelFibreAlgebra).gaugePart = g := fun g a p q => (hWL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g a p q).1
  have hWG := (Fact.out : FibreAlgebraGaugeGroupProperties) 2 2 MatterSpace bifundamentalDoubletFirstRep hV L hL
  have hcpt := hWG.2.2.2.2.1
  have hexp := hWG.2.2.2.2.2.1
  have hε := hWG.2.2.2.2.2.2.1
  have hX := (Fact.out : ExistsCompletedEvaluation) D hD 𝒮 hM m (by omega)
  have hEv := hX.choose_spec.choose_spec.choose_spec
  have hAl := ((Fact.out : RealizationAlgebraicIdentities) D hD 𝒮 hM).2.1
  have hB := (Fact.out : AlgebraOperationsBounded) D hD 𝒮 hM
  exact ⟨mem_gaugeGroup_of_mem_closure_image hM m hX.choose hX.choose_spec.choose hEv.1 hmkg hcpt,
    expCompletedLevel_ofInfinitesimalGauge_mem_image_gaugeGroup hM hE hI hB.1 hB.2.2.1 m (by omega) hX.choose hX.choose_spec.choose hEv.1 hEv.2.2.2.1 (fun z hz => (hAl z hz).1)
      (fun z hz => (hAl z hz).2.2.1) L hL hexp hmkg,
    exists_mem_range_of_expCompletedLevel_mem_gaugeGroup hM m hX.choose hX.choose_spec.choose hX.choose_spec.choose_spec.choose hEv.1 hEv.2.1 hEv.2.2.1 (fun x y => (hEv.2.2.2.1 x y).2) hEv.2.2.2.2
      (fun z hz => (hAl z hz).1) L hL hε.choose hε.choose_spec.1 hε.choose_spec.2⟩

instance instFactGaugeGroupExponentialChart
    [Fact ExistsCompletedEvaluation] [Fact RealizationAlgebraicIdentities] [Fact AlgebraOperationsBounded] [Fact FibreAlgebraGaugeGroupProperties] [Fact FibreAlgebraOperationsContinuousLinear] [Fact InclusionProperties]
    [Fact ContinuousExtensionProperties] : Fact GaugeGroupExponentialChart := ⟨gaugeGroupExponentialChart_holds⟩
end MonopoleEquations
