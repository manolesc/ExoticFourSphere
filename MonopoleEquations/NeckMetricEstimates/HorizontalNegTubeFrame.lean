import MonopoleEquations.NeckMetricEstimates.LatticeDiskTubeCoordinate

open scoped ContDiff Topology Real RealInnerProductSpace ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.LatticeDiskPotentialFrame

theorem frameCarriedToHorizontalNegTube_of_specs [Fact CoframeComplexSecondDerivCalculus] [Fact CoframeSpec] [Fact ProfileJetBounds] [Fact CovariantUnderBaseDataChange] [Fact FibreDataCarrySpec] [Fact FrameSmoothAndDeckInvariant] :
    FrameCarriedToHorizontalNegTube := by
  intro K D CB c hK hc p σ j k x hx hz hσ hreg
  obtain ⟨h1, h2⟩ := isSmoothNear_and_carries_tubeCoordHorizontalNeg K D CB c hK hc p j k x hx hz hreg
  refine ⟨h1, ?_⟩
  rcases hσ with rfl | hcb
  · exact h2
  · have hG := (Fact.out : FrameSmoothAndDeckInvariant) K D CB c hK hc
    exact carriesFrameFunctionAtPoint_id_trans (hG.2.2.2 p σ 0 x hx hcb) (hG.2.1 p 0 x hx).2.2 h2

instance instFactFrameCarriedToHorizontalNegTube
    [Fact CoframeComplexSecondDerivCalculus] [Fact CoframeSpec] [Fact ProfileJetBounds] [Fact CovariantUnderBaseDataChange] [Fact FibreDataCarrySpec] [Fact FrameSmoothAndDeckInvariant] :
    Fact FrameCarriedToHorizontalNegTube := ⟨frameCarriedToHorizontalNegTube_of_specs⟩

end MonopoleEquations.BubbleGluing
