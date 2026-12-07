import MonopoleEquations.ControlledCharts.SectorChartCompatibility
open scoped ContDiff Topology Real RealInnerProductSpace ComplexConjugate
open Set Metric Filter FourManifoldQuotient MonopoleEquations MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.SectorCellGluing

variable [Fact ProfileFunctionProperties] [Fact HolomorphicMapCalculus] [Fact LogAbsDetFDerivPullbackProperties]

theorem sectorChartCompatibleAt_zero (c : ConstantChoice) (g : GluingData) (hc : AdmissibleDepthBound c g.depth) (ho : OtherEndDepthLeTwo c) (p : ComplexTwoSpace) (hK : (g.sectors 0).chart p ∈ g.endDomain) :
    SectorChartCompatibleAt c g 0 p := by
  have hch : (g.sectors 0).chart = skewProdMap (fun ν => (g.expNegTwoThirdsDepth : ℂ)⁻¹ * ν) (fun _ => (g.expNegTwoThirdsDepth : ℂ)⁻¹) localCoordAtOne := by
    funext p; refine Prod.ext ?_ ?_ <;> simp [GluingData.sectors, skewProdMap] <;> ring
  rw [hch] at hK
  exact sectorChartCompatibleAt_of_holomorphic c g 0 _ hch rfl p
    (sectorChart_compatible_at_end_one c g .verticalInv localCoordAtOne _ (inv_ne_zero (expNegTwoThirdsDepth_ne_zero g)) (logNorm_inv_expNegTwoThirdsDepth g) (triangularEndHypotheses_localCoordAtOne c .verticalInv rfl rfl ho) hc p hK)

theorem sectorChartCompatibleAt_three (c : ConstantChoice) (g : GluingData) (hc : AdmissibleDepthBound c g.depth) (ho : OtherEndDepthLeTwo c) (p : ComplexTwoSpace) (hK : (g.sectors 3).chart p ∈ g.endDomain) :
    SectorChartCompatibleAt c g 3 p := by
  have hch : (g.sectors 3).chart = skewProdMap (fun ν => (g.expNegTwoThirdsDepth : ℂ)⁻¹ * ν) (fun _ => (g.expNegTwoThirdsDepth : ℂ)⁻¹) localCoordAtOne := by
    funext p; refine Prod.ext ?_ ?_ <;> simp [GluingData.sectors, skewProdMap] <;> ring
  rw [hch] at hK
  exact sectorChartCompatibleAt_of_holomorphic c g 3 _ hch rfl p
    (sectorChart_compatible_at_end_one c g .vertical localCoordAtOne _ (inv_ne_zero (expNegTwoThirdsDepth_ne_zero g)) (logNorm_inv_expNegTwoThirdsDepth g) (triangularEndHypotheses_localCoordAtOne c .vertical rfl rfl ho) hc p hK)

theorem sectorChartCompatibleAt_one (c : ConstantChoice) (g : GluingData) (hc : AdmissibleDepthBound c g.depth) (ho : OtherEndDepthLeTwo c) (p : ComplexTwoSpace) (hK : (g.sectors 1).chart p ∈ g.endDomain) :
    SectorChartCompatibleAt c g 1 p := by
  have hch : (g.sectors 1).chart = skewProdMap (fun ν => (-(g.expNegDepth : ℂ) / g.expNegTwoThirdsDepth) * ν⁻¹) (fun ν => ((g.expNegDepth : ℂ) ^ 2 / g.expNegTwoThirdsDepth) * (ν ^ 2)⁻¹)
      (fun w => (transitionAtZero w)⁻¹) := by
    funext p; refine Prod.ext ?_ ?_ <;> simp [GluingData.sectors, skewProdMap] <;> ring
  rw [hch] at hK
  exact sectorChartCompatibleAt_of_holomorphic c g 1 _ hch rfl p
    (sectorChart_compatible_through_corner c g .vertical 0 transitionAtZero _ _ (neg_expNegDepth_div_expNegTwoThirdsDepth_ne_zero g) (logNorm_neg_expNegDepth_div_expNegTwoThirdsDepth g) (expNegDepth_sq_div_expNegTwoThirdsDepth_ne_zero g) (logNorm_expNegDepth_sq_div_expNegTwoThirdsDepth g) (triangularEndHypotheses_transitionAtZero c .vertical rfl rfl ho) (by decide) hc p hK)

theorem sectorChartCompatibleAt_five (c : ConstantChoice) (g : GluingData) (hc : AdmissibleDepthBound c g.depth) (ho : OtherEndDepthLeTwo c) (p : ComplexTwoSpace) (hK : (g.sectors 5).chart p ∈ g.endDomain) :
    SectorChartCompatibleAt c g 5 p := by
  have hch : (g.sectors 5).chart = skewProdMap (fun ν => (-(g.expNegDepth : ℂ) / g.expNegTwoThirdsDepth) * ν⁻¹) (fun _ => -(g.expNegTwoThirdsDepth : ℂ)⁻¹) transitionAtInfinity := by
    funext p; refine Prod.ext ?_ ?_ <;> simp [GluingData.sectors, skewProdMap] <;> ring
  rw [hch] at hK
  exact sectorChartCompatibleAt_of_holomorphic c g 5 _ hch rfl p
    (sectorChart_compatible_at_end_zero_infty c g .verticalInvDeck 1 transitionAtInfinity _ _ (neg_expNegDepth_div_expNegTwoThirdsDepth_ne_zero g) (logNorm_neg_expNegDepth_div_expNegTwoThirdsDepth g) (neg_ne_zero.2 (inv_ne_zero (expNegTwoThirdsDepth_ne_zero g))) (logNorm_neg_inv_expNegTwoThirdsDepth g)
      (triangularEndHypotheses_transitionAtInfinity c .verticalInvDeck rfl rfl ho) (by decide) hc p hK)

theorem sectorChartCompatibleAt_two (c : ConstantChoice) (g : GluingData) (hc : AdmissibleDepthBound c g.depth) (ho : OtherEndDepthLeTwo c) (p : ComplexTwoSpace) (hK : (g.sectors 2).chart p ∈ g.endDomain) :
    SectorChartCompatibleAt c g 2 p := by
  have hch : (g.sectors 2).chart = conjComplexPair ∘ skewProdMap (fun ν => (-(g.expNegDepth : ℂ) / g.expNegTwoThirdsDepth) * ν⁻¹) (fun _ => -(g.expNegTwoThirdsDepth : ℂ)⁻¹) transitionAtZero := by
    funext p; refine Prod.ext ?_ ?_ <;> simp [GluingData.sectors, skewProdMap, conjComplexPair] <;> ring
  rw [hch] at hK
  exact sectorChartCompatibleAt_of_antiholomorphic c g 2 _ hch rfl p
    (sectorChart_compatible_at_end_zero_infty c g .verticalInv 0 transitionAtZero _ _ (neg_expNegDepth_div_expNegTwoThirdsDepth_ne_zero g) (logNorm_neg_expNegDepth_div_expNegTwoThirdsDepth g) (neg_ne_zero.2 (inv_ne_zero (expNegTwoThirdsDepth_ne_zero g))) (logNorm_neg_inv_expNegTwoThirdsDepth g)
      (triangularEndHypotheses_transitionAtZero c .verticalInv rfl rfl ho) (by decide) hc p (mem_endDomain_of_conjComplexPair_mem g _ hK))

theorem sectorChartCompatibleAt_four (c : ConstantChoice) (g : GluingData) (hc : AdmissibleDepthBound c g.depth) (ho : OtherEndDepthLeTwo c) (p : ComplexTwoSpace) (hK : (g.sectors 4).chart p ∈ g.endDomain) :
    SectorChartCompatibleAt c g 4 p := by
  have hch : (g.sectors 4).chart = conjComplexPair ∘ skewProdMap (fun ν => (-(g.expNegDepth : ℂ) / g.expNegTwoThirdsDepth) * ν⁻¹)
      (fun ν => (-(g.expNegDepth : ℂ) ^ 2 / g.expNegTwoThirdsDepth) * (ν ^ 2)⁻¹) (fun w => (transitionAtZero w)⁻¹) := by
    funext p; refine Prod.ext ?_ ?_ <;> simp [GluingData.sectors, skewProdMap, conjComplexPair] <;> ring
  rw [hch] at hK
  exact sectorChartCompatibleAt_of_antiholomorphic c g 4 _ hch rfl p
    (sectorChart_compatible_through_corner c g .verticalDeck 0 transitionAtZero _ _ (neg_expNegDepth_div_expNegTwoThirdsDepth_ne_zero g) (logNorm_neg_expNegDepth_div_expNegTwoThirdsDepth g) (neg_expNegDepth_sq_div_expNegTwoThirdsDepth_ne_zero g) (logNorm_neg_expNegDepth_sq_div_expNegTwoThirdsDepth g) (triangularEndHypotheses_transitionAtZero c .verticalDeck rfl rfl ho) (by decide) hc p
      (mem_endDomain_of_conjComplexPair_mem g _ hK))

theorem sectorChartCompatibleAt_of_mem_endDomain (c : ConstantChoice) (g : GluingData) (hc : AdmissibleDepthBound c g.depth) (ho : OtherEndDepthLeTwo c) (i : Fin 6) (p : ComplexTwoSpace)
    (hK : (g.sectors i).chart p ∈ g.endDomain) : SectorChartCompatibleAt c g i p := by
  fin_cases i
  exacts [sectorChartCompatibleAt_zero c g hc ho p hK, sectorChartCompatibleAt_one c g hc ho p hK, sectorChartCompatibleAt_two c g hc ho p hK, sectorChartCompatibleAt_three c g hc ho p hK,
    sectorChartCompatibleAt_four c g hc ho p hK, sectorChartCompatibleAt_five c g hc ho p hK]

end MonopoleEquations.SectorCellGluing
