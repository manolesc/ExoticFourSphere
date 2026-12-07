import MonopoleEquations.ControlledCharts.SectorChartCompatibilityByEnd
open scoped ContDiff Topology Real RealInnerProductSpace ComplexConjugate
open Set Metric Filter FourManifoldQuotient MonopoleEquations MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.SectorCellGluing

theorem ne_zero_and_ne_one_of_mem_tubeDomain {k : Parameters} {D : TubeFace} {p : ComplexTwoSpace} (h : p ∈ tubeDomain k D) : p.2 ≠ 0 ∧ p.2 ≠ 1 := by
  cases D <;> simp only [tubeDomain, verticalTubeDomain, horizontalTubeDomain, Set.mem_ofPred_eq] at h <;> exact ⟨h.2.2.1, h.2.2.2⟩

theorem three_mul_errorZoneDepth_lt_half (L : ℝ) (hL : 100 ≤ L) : 3 * errorZoneDepth L < L / 2 := by
  have h1 : errorZoneDepth L ≤ √L := by
    rw [errorZoneDepth, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h2 : 10 ≤ √L := Real.le_sqrt_of_sq_le (by linarith)
  have h3 : √L * √L = L := Real.mul_self_sqrt (by linarith)
  nlinarith

theorem two_le_depthThreshold (k : Parameters) (h0 : 0 < k.cutoffRadius) (h1 : k.cutoffRadius < 1 / 1000) : 2 ≤ depthThreshold k := by
  have : 1 ≤ Real.log (10 / k.cutoffRadius) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have e := Real.exp_one_lt_d9
    have : (1000 : ℝ) * 10 ≤ 10 / k.cutoffRadius := by rw [le_div_iff₀ h0]; nlinarith
    linarith
  unfold depthThreshold; linarith

theorem isSmoothNear_realMapOfComplexPairMap [Fact OrthogonalComplexStructureFacts] {ψ : ComplexTwoSpace → ComplexTwoSpace} {z : ComplexTwoSpace} (h : ∀ᶠ u in 𝓝 z, ContDiffAt ℝ ∞ ψ u) :
    IsSmoothNear (realMapOfComplexPairMap ψ) (complexPairToRealFourSpace z) := by
  unfold IsSmoothNear
  filter_upwards [(tendsto_realFourSpaceToComplexPair z).eventually h] with y hy
  exact contDiff_complexPairToRealFourSpace.contDiffAt.comp y (hy.comp y contDiff_realFourSpaceToComplexPair.contDiffAt)

theorem realMapOfComplexPairMap_comp (Φ ψ : ComplexTwoSpace → ComplexTwoSpace) : realMapOfComplexPairMap (Φ ∘ ψ) = realMapOfComplexPairMap Φ ∘ realMapOfComplexPairMap ψ := by
  funext y; simp [realMapOfComplexPairMap, realFourSpaceToComplexPair_complexPairToRealFourSpace]

theorem pieceDomain_eq_middleDomain_of_middle (g : GluingData) (a : LabeledPiece) (h : a.1 = .middle) : g.pieceDomain a = g.middleDomain := by
  obtain ⟨x, y⟩ := a; simp only at h; subst h; rfl

theorem boolSign_xor_xor_self (a f : Bool) : boolSign (xor a (xor a f)) = boolSign f := by cases a <;> cases f <;> rfl

theorem exists_sectorGluing_carriesFrameFunctionAt [Fact ProfileFunctionProperties] [Fact HolomorphicMapCalculus] [Fact LogAbsDetFDerivPullbackProperties] [Fact OrthogonalComplexStructureFacts] [Fact CarriesFrameFunctionProperties] [Fact InverseSqrtProperties]
    [Fact FrameOfMetricCalculus] (c : ConstantChoice) (g : GluingData) (hBig : AdmissibleDepthBound c g.depth) (hOth : OtherEndDepthLeTwo c) (hL100 : 100 ≤ g.depth)
    (hk : g.params = c.parameters) (hT : TubesAreOpenCharts c.parameters) (hMt : IsOpen g.middleDomain)
    (hMtReg : ∀ u ∈ g.middleDomain, IsShallow c (3 / 2 * g.depth) u → u ∈ c.potentialDomain (scaleParameter c g.depth))
    (hLA : ∀ D, ∀ p ∈ c.deepLocus D, c.depth D (tubeChart c.parameters D p) = tubeLogWeight c.initialDepth D p ∧
      (∀ j, c.depth (neighborFace D j) (tubeChart c.parameters D p) = c.neighbourDepth D j p.2) ∧
      ∀ E, E ≠ D → (∀ j, E ≠ neighborFace D j) → c.depth E (tubeChart c.parameters D p) = 0)
    (hRegO : IsOpen (c.potentialDomain (scaleParameter c g.depth))) (hRR : c.potentialDomain (scaleParameter c g.depth) ⊆ c.enlargedRegion (scaleParameter c g.depth))
    (hsmooth : ∀ D, ∀ p ∈ c.deepLocus D, tubeChart c.parameters D p ∈ c.enlargedRegion (scaleParameter c g.depth) → IsSmoothNear (c.tubeModelPotential (scaleParameter c g.depth) D) p)
    (hGS : ∀ u ∈ c.potentialDomain (scaleParameter c g.depth), c.gluedMetricOperator g.depth (complexPairToRealFourSpace u) ∈ posDefComplexLinearOperators ∧ (c.gluedStructureMap g.depth (complexPairToRealFourSpace u)).IsInvertible)
    (hMdl : ∀ D, ∀ p ∈ c.deepLocus D, tubeChart c.parameters D p ∈ c.potentialDomain (scaleParameter c g.depth) → 3 * errorZoneDepth g.depth < tubeLogWeight c.initialDepth D p →
      complexSecondDeriv (c.tubeModelPotentialOnRealFourSpace g.depth D) (complexPairToRealFourSpace p) ∈ posDefComplexLinearOperators ∧ CarriesFrameFunctionAt (potentialFrame (c.tubeModelPotentialOnRealFourSpace g.depth D)) (c.gluedFrame g.depth) (potentialLogVolume (c.tubeModelPotentialOnRealFourSpace g.depth D))
        (c.gluedLogVolume g.depth) (realMapOfComplexPairMap (tubeChart c.parameters D)) 1 (complexPairToRealFourSpace p))
    (hCP : ∀ κ ∈ g.endDomain, IsSmoothNear (cellPotential c g) κ ∧ complexSecondDeriv (cellPotential c g ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace κ) ∈ posDefComplexLinearOperators)
    (a b : LabeledPiece × ComplexTwoSpace) (hab : g.SectorGluing a b) : ∃ Φ : ComplexTwoSpace → ComplexTwoSpace, Φ a.2 = b.2 ∧
      (∀ᶠ u in 𝓝 a.2, g.SectorGluing (a.1, u) (b.1, Φ u)) ∧
      CarriesFrameFunctionAt (c.gluedFrame g.depth) (potentialFrame (cellPotential c g ∘ realFourSpaceToComplexPair)) (c.gluedLogVolume g.depth) (potentialLogVolume (cellPotential c g ∘ realFourSpaceToComplexPair)) (realMapOfComplexPairMap Φ)
        (boolSign (xor a.1.2 b.1.2)) (complexPairToRealFourSpace a.2) := by
  obtain ⟨i, ha1, hb1, hb2, haM, hbK, hTu', p, hp, hpu, hκ⟩ := hab
  rw [hk] at hp hpu hTu'
  have hK : (g.sectors i).chart p ∈ g.endDomain := hκ ▸ hbK
  obtain ⟨hHol, hcont, -, hGood⟩ := sectorChartCompatibleAt_of_mem_endDomain c g hBig hOth i p hK
  have heq : c.tubeModelPotential (scaleParameter c g.depth) (g.sectors i).chartFace =ᶠ[𝓝 p] volumeFormPullback (cellPotential c g) (g.sectors i).chart := by
    filter_upwards [hcont.preimage_mem_nhds (endDomain_mem_nhds g hK)] with p' hp'
    exact (sectorChartCompatibleAt_of_mem_endDomain c g hBig hOth i p' hp').2.2.1
  obtain ⟨hν, hr0, hr01, hr1, hlb⟩ := hGood
  obtain ⟨hBA, hs02, hs01, hs3, hLbig⟩ := hBig
  have hDeep : p ∈ c.deepLocus (g.sectors i).chartFace := ⟨hν, (ne_zero_and_ne_one_of_mem_tubeDomain hp).1, (ne_zero_and_ne_one_of_mem_tubeDomain hp).2, by linarith⟩
  have hlam : ∀ E, c.depth E (tubeChart c.parameters (g.sectors i).chartFace p) ≤ g.depth := by
    intro E
    obtain ⟨e1, e2, e3⟩ := hLA _ p hDeep
    by_cases hE : E = (g.sectors i).chartFace
    · rw [hE, e1]; linarith
    by_cases hj : ∃ j, E = neighborFace (g.sectors i).chartFace j
    · obtain ⟨j, rfl⟩ := hj; rw [e2 j]; exact hlb j
    · push Not at hj; rw [e3 E hE hj]; linarith
  have hReg : tubeChart c.parameters (g.sectors i).chartFace p ∈ c.potentialDomain (scaleParameter c g.depth) :=
    hMtReg _ (hpu ▸ haM) ⟨by linarith [hlam .horizontalNeg], by linarith [hlam .horizontalDeck]⟩
  obtain ⟨hHP, hC1⟩ := hMdl _ p hDeep hReg (by linarith [three_mul_errorZoneDepth_lt_half g.depth hL100])
  obtain ⟨ψ, hψp, hψc, hψev⟩ := exists_contDiff_localInverse_tubeChart c.parameters _ (hT _).1 p hp ((hT _).2.2.2 p hp)
  obtain ⟨p'', hp'', hpu''⟩ := hTu'
  obtain ⟨ψ', -, -, hψev'⟩ := exists_contDiff_localInverse_tubeChart c.parameters (g.sectors i).adjacentFace (hT _).1 p'' hp'' ((hT _).2.2.2 p'' hp'')
  rw [hpu''] at hψev'
  have hx : realMapOfComplexPairMap (tubeChart c.parameters (g.sectors i).chartFace) (complexPairToRealFourSpace p) = complexPairToRealFourSpace a.2 := by simp [realMapOfComplexPairMap, realFourSpaceToComplexPair_complexPairToRealFourSpace, hpu]
  rw [hpu] at hψev hψp hψc hReg
  refine ⟨(g.sectors i).chart ∘ ψ, by simp [hψp, hκ], ?_, ?_⟩
  · have hΦc : ContinuousAt ((g.sectors i).chart ∘ ψ) a.2 := by
      apply ContinuousAt.comp _ hψc; rw [hψp]; exact hcont
    have hΦK : ∀ᶠ u in 𝓝 a.2, ((g.sectors i).chart ∘ ψ) u ∈ g.endDomain :=
      hΦc.preimage_mem_nhds (by rw [Function.comp_apply, hψp]; exact endDomain_mem_nhds g hK)
    filter_upwards [hMt.mem_nhds haM, hΦK, hψev, hψev'] with u hu1 hu2 hu3 hu4
    refine ⟨i, ha1, hb1, hb2, hu1, hu2, ?_, ψ u, ?_, ?_, rfl⟩
    · rw [hk]; exact ⟨ψ' u, hu4.1, hu4.2.1⟩
    · rw [hk]; exact hu3.1
    · rw [hk]; exact hu3.2.1
  · have hinv1 : ∀ᶠ y in 𝓝 (complexPairToRealFourSpace p), (potentialFrame (c.tubeModelPotentialOnRealFourSpace g.depth (g.sectors i).chartFace) y).IsInvertible := by
      have hsm : IsSmoothNear (c.tubeModelPotentialOnRealFourSpace g.depth (g.sectors i).chartFace) (complexPairToRealFourSpace p) :=
        isSmoothNear_comp_realFourSpaceToComplexPair (hsmooth _ p hDeep (hRR (hpu ▸ hReg)))
      filter_upwards [(((Fact.out : LogAbsDetFDerivPullbackProperties).mem_posDefComplexLinearOperators_iff _ _ hsm).2 hHP).1] with y hy
      exact ((Fact.out : InverseSqrtProperties).isInvertible_invSqrt_of_mem _ hy.1).1
    have hinv2 : ∀ᶠ y in 𝓝 (complexPairToRealFourSpace a.2), (c.gluedFrame g.depth y).IsInvertible := by
      filter_upwards [(tendsto_realFourSpaceToComplexPair a.2).eventually (hRegO.mem_nhds hReg)] with y hy
      obtain ⟨h1, h2⟩ := hGS _ hy
      rw [complexPairToRealFourSpace_realFourSpaceToComplexPair] at h1 h2
      exact ((Fact.out : FrameOfMetricCalculus).isInvertible_frameOfMetric h2 h1.1).1
    have hC1' := (Fact.out : CarriesFrameFunctionProperties).symm (ψ := realMapOfComplexPairMap ψ) hC1
      (by rw [hx]; exact isSmoothNear_realMapOfComplexPairMap (hψev.mono fun u hu => hu.2.2))
      (by simp [realMapOfComplexPairMap, realFourSpaceToComplexPair_complexPairToRealFourSpace, hpu, hψp])
      (by rw [hx]; filter_upwards [(tendsto_realFourSpaceToComplexPair a.2).eventually hψev] with y hy
          simp [realMapOfComplexPairMap, realFourSpaceToComplexPair_complexPairToRealFourSpace, hy.2.1, complexPairToRealFourSpace_realFourSpaceToComplexPair]) hinv1 (by rw [hx]; exact hinv2)
    rw [hx] at hC1'
    have hC2 := (Fact.out : CarriesFrameFunctionProperties).potentialFrame_of_holomorphic_pullback (c.tubeModelPotential (scaleParameter c g.depth) (g.sectors i).chartFace) (cellPotential c g) (g.sectors i).chart _ p hHol
      (hCP _ hK).1 heq (hCP _ hK).2
    have hψx : realMapOfComplexPairMap ψ (complexPairToRealFourSpace a.2) = complexPairToRealFourSpace p := by simp [realMapOfComplexPairMap, realFourSpaceToComplexPair_complexPairToRealFourSpace, hψp]
    rw [← hψx] at hC2
    have hC := (Fact.out : CarriesFrameFunctionProperties).trans hC1' hC2 (by rw [hψx]; exact hinv1)
    rw [realMapOfComplexPairMap_comp, hb2, boolSign_xor_xor_self, ← one_mul (boolSign _)]
    exact hC

end MonopoleEquations.SectorCellGluing

namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.SectorCellGluing

theorem sectorGluing_carriesFrameFunctionAt [Fact DeepTubeCarriesModelFrame] [Fact CellPotentialRegularity] [Fact MiddleDomainDepthStable] [Fact PotentialsSmooth] [Fact GluedFrameSmoothOnPotentialDomain] [Fact DepthFunctionProperties]
    [Fact TubeDepthProperties] [Fact ProfileFunctionProperties] [Fact HolomorphicMapCalculus] [Fact LogAbsDetFDerivPullbackProperties] [Fact OrthogonalComplexStructureFacts] [Fact CarriesFrameFunctionProperties] [Fact InverseSqrtProperties]
    [Fact FrameOfMetricCalculus] [Fact ParameterBoundsHold] [Fact TopologicalPropertiesHold] : CellFrameCarriedBySectorGluing := by
  unfold CellFrameCarriedBySectorGluing
  filter_upwards [(Fact.out : DeepTubeCarriesModelFrame), (Fact.out : CellPotentialRegularity), (Fact.out : MiddleDomainDepthStable), (Fact.out : PotentialsSmooth),
    (Fact.out : GluedFrameSmoothOnPotentialDomain), (Fact.out : DepthFunctionProperties), (Fact.out : TubeDepthProperties)] with c hMdl hCP hMt hPS hGS hDB hLA
  obtain ⟨C, -, hCP⟩ := hCP
  obtain ⟨C', -, hGS⟩ := hGS
  obtain ⟨hPO, h1, hA, -, -, h2, -, -, h3, hDB⟩ := hDB
  filter_upwards [hMdl, hCP, hMt, hGS, eventually_ge_atTop (4 * (c.initialDepth + c.terminalDepth + 2) + 100)]
    with L hMdl hCP hMt hGS hLN
  intro g hk hL a b hab
  subst hL
  obtain ⟨hadm, hMtReg, -⟩ := hMt g hk rfl
  have hPP := (Fact.out : ParameterBoundsHold) g hadm
  have hs02 : 2 ≤ depthThreshold c.parameters := hk ▸ two_le_depthThreshold g.params hPP.tubeRadius_bounds.2.1 hPP.tubeRadius_bounds.2.2.1
  have hs3 : 0 ≤ c.terminalDepth := by linarith
  have ht : 0 ≤ scaleParameter c g.depth := inv_nonneg.2 (by linarith)
  have hMtO : IsOpen g.middleDomain := by
    have := ((Fact.out : TopologicalPropertiesHold) g hadm).isOpen_pieceDomain (.middle, false); rwa [pieceDomain_eq_middleDomain_of_middle g _ rfl] at this
  exact exists_sectorGluing_carriesFrameFunctionAt c g ⟨by linarith, hs02, by linarith, hs3, by linarith⟩ (fun D => (hDB D).2.2.2.2.1)
    (by linarith) hk hPO.tubesAreOpenCharts hMtO hMtReg (fun D => (hLA D).2.1) (hPS.2.1 _ ht).1 (hPS.2.1 _ ht).2.2.1
    (fun D => hPS.2.2.2 _ D ht) (fun u hu => ⟨(hGS.2.2 u hu).2.1, (hGS.2.2 u hu).2.2.1⟩)
    (fun D p hp hr h => hMdl D p hp hr (Or.inl h)) (hCP g hk rfl).2.1 a b hab

instance instFactCellGeometry
    [Fact DeepTubeCarriesModelFrame] [Fact CellPotentialRegularity] [Fact MiddleDomainDepthStable] [Fact PotentialsSmooth] [Fact GluedFrameSmoothOnPotentialDomain] [Fact DepthFunctionProperties]
    [Fact TubeDepthProperties] [Fact ProfileFunctionProperties] [Fact HolomorphicMapCalculus] [Fact LogAbsDetFDerivPullbackProperties] [Fact OrthogonalComplexStructureFacts] [Fact CarriesFrameFunctionProperties] [Fact InverseSqrtProperties]
    [Fact FrameOfMetricCalculus] [Fact ParameterBoundsHold] [Fact TopologicalPropertiesHold] : Fact CellFrameCarriedBySectorGluing := ⟨sectorGluing_carriesFrameFunctionAt⟩

end MonopoleEquations.BubbleGluing
