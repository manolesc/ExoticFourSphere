import MonopoleEquations.GeometricFamilyAssembly.ModelFrameRegionOpenDepthContinuous
open scoped ContDiff Topology Real ComplexConjugate Manifold
open Set Metric Filter FourManifoldQuotient Complex
noncomputable section
namespace MonopoleEquations.GluedDepthEstimates
open MonopoleEquations.BubbleGluing

theorem eventually_constantGluingHypotheses [Fact DepthFunctionProperties] [Fact TubeDepthProperties] [Fact ParameterBoundsHold] [Fact NormalizationPropertiesHold] [Fact BubbleGluing.TubeStripPropertiesHold] [Fact NeighborPropertiesHold]
    [Fact MiddleDomainPropertiesHold] [Fact MemMiddleDomainIffTubeCoords] [Fact TopologicalPropertiesHold] :
    ∀ᶠ c in constantChoiceFilter, ∀ᶠ L in atTop, ∀ g : GluingData, g.params = c.parameters → g.depth = L → g.IsAdmissible → ConstantGluingHypotheses c g := by
  filter_upwards [(Fact.out : DepthFunctionProperties), (Fact.out : TubeDepthProperties)] with c hd hl
  obtain ⟨pk, hs1, hA, -, -, hS2, -, -, hs3, hD⟩ := hd
  have t1 := (tendsto_rpow_atTop (show (0:ℝ) < 1 / 16 by norm_num)).eventually_ge_atTop
    (1000 * (c.lengthOffset + c.initialDepth + c.terminalDepth + 10))
  have t2 := (tendsto_rpow_atTop (show (0:ℝ) < 15 / 16 by norm_num)).eventually_ge_atTop 1000
  filter_upwards [t1, t2, eventually_gt_atTop 0] with L h1 h2 h3
  intro g hk hgL hok
  have ppa := (Fact.out : ParameterBoundsHold) g hok
  have e : sixteenthRoot L * L ^ (15 / 16 : ℝ) = L := by
    rw [sixteenthRoot, ← Real.rpow_add h3]; norm_num
  have ha0 : 0 ≤ sixteenthRoot L := Real.rpow_nonneg h3.le _
  subst hgL
  exact {
    params_eq := hk, tubeAtlas := pk, two_mul_depthThreshold_add_two_le := hs1, one_le_lengthOffset := hA, two_mul_initialDepth_add_four_le := hS2, four_mul_depthBound_le := hs3
    mem_tubeDomain_of_tubeLogWeight_ge := fun D => (hD D).2.1
    tubeLogWeight_le := fun D => (hD D).2.2.1
    endDepth_le_two_of_depthThreshold_le := fun D => (hD D).2.2.2.2.1
    extendByZero_tubeChart := fun D => (hD D).2.2.2.2.2
    depth_of_mem_genericLocus := fun D => (hl D).1
    depth_tubeChart_of_mem_deepLocus := fun D => (hl D).2.1
    cutoffProfileProperties := ppa
    fromNormalizedProperties := (Fact.out : NormalizationPropertiesHold) g hok
    normalizedTubeChartProperties := (Fact.out : BubbleGluing.TubeStripPropertiesHold) g hok
    tubeNeighborProperties := (Fact.out : NeighborPropertiesHold) g hok
    middleDomainProperties := (Fact.out : MiddleDomainPropertiesHold) g hok
    topologicalProperties := (Fact.out : TopologicalPropertiesHold) g hok
    normalizedTubeChart_mem_middleDomain_iff := (Fact.out : MemMiddleDomainIffTubeCoords) g hok
    hundredThousand_le_depth := ppa.depth_ge
    constants_le_sixteenthRoot := h1
    sixteenthRoot_le_depth := by nlinarith }

end MonopoleEquations.GluedDepthEstimates

namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.GluedDepthEstimates

theorem eventuallyModelFrameRegionProperties [Fact DepthFunctionProperties] [Fact TubeDepthProperties] [Fact ParameterBoundsHold] [Fact NormalizationPropertiesHold] [Fact BubbleGluing.TubeStripPropertiesHold] [Fact NeighborPropertiesHold]
    [Fact MiddleDomainPropertiesHold] [Fact MemMiddleDomainIffTubeCoords] [Fact TopologicalPropertiesHold] : EventuallyModelFrameRegionProperties := by
  filter_upwards [GluedDepthEstimates.eventually_constantGluingHypotheses] with c hc
  filter_upwards [hc] with L hL g hk hgL hok
  have h := hL g hk hgL hok
  exact ⟨isOpen_modelFrameRegion h, modelFrameRegion_centre_subset h, mem_modelFrameRegion_of_pairGluing_or_foldGluing h, ModelFrameRegionBounds.mem_modelFrameRegion_of_sectorGluing h, notMem_modelFrameRegion_of_horizontalDeckFold h, mem_tubeStrip_and_le_logNorm_of_mem_modelFrameRegion h,
    ModelFrameRegionBounds.mem_modelFrameRegion_of_abs_log_sub_le h, ModelFrameRegionBounds.prod_add_depth_le h⟩

instance instFactEventuallyModelFrameRegionProperties
    [Fact DepthFunctionProperties] [Fact TubeDepthProperties] [Fact ParameterBoundsHold] [Fact NormalizationPropertiesHold] [Fact BubbleGluing.TubeStripPropertiesHold] [Fact NeighborPropertiesHold]
    [Fact MiddleDomainPropertiesHold] [Fact MemMiddleDomainIffTubeCoords] [Fact TopologicalPropertiesHold] : Fact EventuallyModelFrameRegionProperties := ⟨eventuallyModelFrameRegionProperties⟩

end MonopoleEquations.BubbleGluing
