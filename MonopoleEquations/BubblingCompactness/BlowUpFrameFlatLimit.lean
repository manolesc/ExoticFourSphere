import MonopoleEquations.BubblingCompactness.RescaledFrameJetDensity
import MonopoleEquations.BubblingCompactness.RescaledFrameLimit
open scoped ContDiff Topology
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations

theorem blowUpFrameTendstoFlat_of_uniformContDiffBound [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp] : BlowUpFrameTendstoFlat :=
  ⟨fun _ _ _ _ _ _ _ _ _ he' hz' hc hz hlam hO => RescaledFrameLimit.tendstoSmoothLocally_rescaledFrame_and_mem_ball he' hz' hc hz hlam hO,
    fun _ _ _ _ _ _ z lam L O hlam hL hO hB => RescaledFrameLimit.jetDensityInequalities_rescale z lam L O hlam hL hO hB⟩

instance instFactBlowUpFrameTendstoFlat [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure]
    [Fact UniformContDiffBoundComp] : Fact BlowUpFrameTendstoFlat := ⟨blowUpFrameTendstoFlat_of_uniformContDiffBound⟩

end MonopoleEquations
