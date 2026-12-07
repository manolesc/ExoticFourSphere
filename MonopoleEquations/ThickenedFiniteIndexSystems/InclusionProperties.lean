import MonopoleEquations.ThickenedFiniteIndexSystems.InclusionFiniteRankLimit
import MonopoleEquations.ThickenedFiniteIndexSystems.InclusionClosedBallImage
noncomputable section
namespace MonopoleEquations

theorem inclusionProperties [Fact ContinuousExtensionProperties] [Fact CompactIsFiniteRankLimitOfComplete] : InclusionProperties := by
  intro S _ _ σ
  exact ⟨fun hI _ _ h => NormScaleInclusion.injective_inclusion σ hI h, fun hR _ _ h => NormScaleInclusion.isFiniteRankLimit_inclusion σ hR h,
    fun hI hC k x hx => NormScaleInclusion.exists_toCompletedLevel_eq_of_forall_inclusion_eq σ hI hC k x hx,
    fun j k C _ => NormScaleInclusion.isClosed_image_closedBall (σ.inclusion j k) C⟩

instance instFactInclusionProperties [Fact ContinuousExtensionProperties] [Fact CompactIsFiniteRankLimitOfComplete] : Fact InclusionProperties :=
  ⟨inclusionProperties⟩

end MonopoleEquations
