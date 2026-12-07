import MonopoleEquations.BubbleTreeModels.RescaledRootEnergyConvergence
import MonopoleEquations.BubbleTreeModels.RescaledBubbleEnergyConvergence
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations

theorem tendstoEnergyMoments_holds [Fact HasSmoothOperations] [Fact IntegralPropertiesHold] [Fact AtlasPropertiesHold] [Fact LeftRightMulIsDoubleCover] : TendstoEnergyMoments := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ _ P 𝒜 B hB 𝒟 hSet p ε₀ k C ι l z χ T S g m lam ch zv gv H
    a o ξ ξ₀ φ hφ hρ ho
  cases o with
  | none => exact EnergyMeasureConvergence.tendsto_energyFunctional_rescaled_root hSet.isAdmissible H a ξ ξ₀ φ hφ hρ ho.1 ho.2
  | some v =>
    obtain ⟨hpt, h0, Y, hY, hYc⟩ := ho
    exact EnergyMeasureConvergence.tendsto_energyFunctional_rescaled_bubble hSet.isAdmissible H a v ξ ξ₀ φ hφ hρ hpt h0 Y hY hYc

instance instFactEnergyConvergence
    [Fact HasSmoothOperations] [Fact IntegralPropertiesHold] [Fact AtlasPropertiesHold] [Fact LeftRightMulIsDoubleCover] : Fact TendstoEnergyMoments := ⟨tendstoEnergyMoments_holds⟩

end MonopoleEquations
