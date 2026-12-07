import MonopoleEquations.ThickenedFiniteIndexSystems.DeformationOperatorDeterminantSign

noncomputable section
namespace MonopoleEquations
open LinearizationSign

theorem thickenedModelDerivDetSign_holds [Fact ThickeningIsAdmissible] [Fact OrthonormalFrameProperties] [Fact ConstantReferenceSignProperties] [Fact ThickenedReferenceOperatorProperties] [Fact KernelSectionCalculus]
    [Fact OperationsPreserveAdmissibility] [Fact RelativeSignCalculus] [Fact SignIsLocallyConstantHom] [Fact SignFiniteRankEqDetSign] [Fact IndexCalculus] [Fact IndexStability]
    [Fact ApproximableIsClosedIdeal] : ThickenedModelDerivDetSign := by
  intro X Y L L' G _ _ _ _ _ _ _ _ _ _ _ _ _ 𝒢 h𝒢 Λ H _ _ _ _ _ _ Θ r hΘ R hR D W K cen ψ fr hK
    O τ hτ i v hv hO h0
  obtain ⟨hZ, -, hfr, -, -⟩ := SignedZeroCount.mem_zeroSet_and_isFrame_of_mem_chart_target hK i hv
  have hb := (hK.framedChart i).isLiftedChart.isBasis_fibreDeriv v hv
  have hpos := hK.framedChart_pos i v hv
  have hx : ψ i v = ((ψ i v).1, τ v.1 (ψ i v).1) := Prod.ext rfl h0
  exact sign_det_eq_relativeSign_deformationOperator h𝒢 hΘ hR hτ hO (hx ▸ hZ) hfr (hx ▸ hb) (hx ▸ hpos) (fderiv_localSection_sub_frameCoordinates h𝒢 hΘ hK hτ i hv hO h0)

instance instFactThickenedModelDerivDetSign
    [Fact ThickeningIsAdmissible] [Fact OrthonormalFrameProperties] [Fact ConstantReferenceSignProperties] [Fact ThickenedReferenceOperatorProperties] [Fact KernelSectionCalculus]
    [Fact OperationsPreserveAdmissibility] [Fact RelativeSignCalculus] [Fact SignIsLocallyConstantHom] [Fact SignFiniteRankEqDetSign] [Fact IndexCalculus] [Fact IndexStability]
    [Fact ApproximableIsClosedIdeal] : Fact ThickenedModelDerivDetSign := ⟨thickenedModelDerivDetSign_holds⟩

end MonopoleEquations
