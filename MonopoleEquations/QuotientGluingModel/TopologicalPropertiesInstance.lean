import MonopoleEquations.QuotientGluingModel.OpenGluingDomains
open scoped Manifold ContDiff Topology
open Set Metric Filter FourManifoldQuotient

noncomputable section
namespace MonopoleEquations.BubbleGluing

theorem topologicalPropertiesHold [Fact ParameterBoundsHold] [Fact NormalizationPropertiesHold] [Fact TubeStripPropertiesHold] [Fact NeighborPropertiesHold] [Fact MiddleDomainPropertiesHold] [Fact TruncatedHeightProperties]
    [Fact AdmissiblePushMonotone] : TopologicalPropertiesHold := by
  intro g hg
  have P := (Fact.out : ParameterBoundsHold) g hg
  have N := (Fact.out : NormalizationPropertiesHold) g hg
  have S := (Fact.out : TubeStripPropertiesHold) g hg
  have Nb := (Fact.out : NeighborPropertiesHold) g hg
  have M := (Fact.out : MiddleDomainPropertiesHold) g hg
  have PM := (Fact.out : AdmissiblePushMonotone) g hg
  have H : ∀ D, ContinuousOn (g.cappedTubeHeight D) genericLocus := fun D => ((Fact.out : TruncatedHeightProperties) g hg D).2.2.2.2
  have B := FourManifoldQuotient.basicCutoffProperties_holds
  have hc0 := P.tubeRadius_bounds.2.1
  have hc4 := P.tubeRadius_bounds.2.2.1
  refine ⟨fun i => ?_, fun D m hm => MonopoleEquations.TubeChartOpenDomains.continuousOn_truncLogRadius_setOfLogRadiusGe P S M hg.1.smallTubesAreClosed N D m hm,
    fun t ht _ => MonopoleEquations.TubeChartOpenDomains.isCompact_setOfLogRadiusGe P N Nb S B hc0 hc4 hg.1.complementOfTubesIsCompact ht⟩
  rcases i with ⟨c, b⟩
  cases c
  · exact MonopoleEquations.TubeChartOpenDomains.isOpen_middleDomain P N Nb S M hg.1.smallTubesAreClosed H PM
  · exact MonopoleEquations.TubeChartOpenDomains.isOpen_endDomain
  · exact MonopoleEquations.TubeChartOpenDomains.isOpen_endDomain

instance instFactTopologicalPropertiesHold
    [Fact ParameterBoundsHold] [Fact NormalizationPropertiesHold] [Fact TubeStripPropertiesHold] [Fact NeighborPropertiesHold] [Fact MiddleDomainPropertiesHold] [Fact TruncatedHeightProperties]
    [Fact AdmissiblePushMonotone] : Fact TopologicalPropertiesHold := ⟨topologicalPropertiesHold⟩

end MonopoleEquations.BubbleGluing
