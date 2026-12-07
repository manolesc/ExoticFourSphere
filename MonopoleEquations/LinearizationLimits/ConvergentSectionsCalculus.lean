import MonopoleEquations.LinearizationLimits.SectionConvergenceOperations
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
open SectionConvergenceModGauge

theorem convergentSectionsCalculus [Fact StandardRepresentationsCompatible] [Fact IntegralTendstoOfBoundedConvergence] [Fact AtlasPropertiesHold] [Fact HasSmoothSectionCalculus] : ConvergentSectionsCalculus := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ P 𝒜 B M hP hM ι l Bn tn cn B' t' cf' S g hR _ W _ _ _ ρ hρ u u' hu hu'
    hc
  have hU := hR.eventuallyUnitary
  refine ⟨fun C hC => isNormBoundedBy_of_tendsto hρ hU hu'.1 hc hC, fun O hO hSO hv =>
    ⟨vanishesOn_of_tendsto hρ hU hu'.1 hc hO hv, exists_isNormBoundedBy_of_vanishesOn hρ hU (hu.mono fun n h => h.2) hu'.1 hc hO hSO hv⟩,
    fun c c' h => tendstoSectionsModGauge_smul hc h, fun v v' hv hv' hcv =>
    ⟨tendstoSectionsModGauge_add hc hcv, tendstoSectionsModGauge_sub hc hcv, fun C hC => ⟨?_, ?_⟩⟩⟩
  · exact tendsto_l2Inner (M := M) hP hM hρ hR.tendsto_time hU (fun n => (Bn n).metric M 0) (B'.metric M 0) (hu.and hv) hu' hv'
      hc hcv hC
  · exact tendsto_l2NormSq_sub (M := M) hP hM hρ hR.tendsto_time hU (fun n => (Bn n).metric M 0) (B'.metric M 0) (hu.and hv) hu' hv'
      hc hcv hC

instance instFactSectionPairing [Fact StandardRepresentationsCompatible] [Fact IntegralTendstoOfBoundedConvergence]
    [Fact AtlasPropertiesHold] [Fact HasSmoothSectionCalculus] : Fact ConvergentSectionsCalculus := ⟨convergentSectionsCalculus⟩

end MonopoleEquations
