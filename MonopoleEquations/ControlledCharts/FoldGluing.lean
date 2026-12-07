import MonopoleEquations.ControlledCharts.FoldFrameLargeEnd
import MonopoleEquations.ControlledCharts.FoldFrameSmallEnd
open scoped ContDiff Topology Real RealInnerProductSpace ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.FoldChartGluing

theorem gluedFrameCarriedByFold [Fact DeepTubeCarriesModelFrame] [Fact GluedFrameSmoothOnPotentialDomain] [Fact NormalizedPointDepthEstimate] [Fact MiddleDomainDepthStable] [Fact PotentialsSmooth] [Fact TubeDepthProperties]
    [Fact DepthFunctionProperties] [Fact ProfileFunctionProperties] [Fact BubbleGluing.NormalizationPropertiesHold] [Fact BubbleGluing.TubeStripPropertiesHold] [Fact BubbleGluing.MiddleDomainPropertiesHold] [Fact FoldingMapsAreInvolutions]
    [Fact ParameterBoundsHold] [Fact CarriesFrameFunctionProperties] [Fact OrthogonalComplexStructureFacts] [Fact HolomorphicMapCalculus] [Fact LogAbsDetFDerivPullbackProperties] [Fact FrameOfMetricCalculus] : GluedFrameCarriedByFold := by
  unfold GluedFrameCarriedByFold
  filter_upwards [(Fact.out : DeepTubeCarriesModelFrame), (Fact.out : GluedFrameSmoothOnPotentialDomain), (Fact.out : NormalizedPointDepthEstimate), (Fact.out : MiddleDomainDepthStable),
    (Fact.out : PotentialsSmooth), (Fact.out : TubeDepthProperties), (Fact.out : DepthFunctionProperties)] with c hMdl hsmooth hDep hNear hPot hLam hDB
  obtain ⟨C, hDepC⟩ := hDep
  obtain ⟨C', -, hsmoothEv⟩ := hsmooth
  filter_upwards [hMdl, hsmoothEv, hDepC, hNear, eventually_ge_atTop (4 * C), eventually_ge_atTop ((2 : ℝ) ^ 24)]
    with L hMdlL hsmoothL hDepL hNearL hLC hL24
  intro g hgk hgL p hp hlg
  subst hgL
  obtain ⟨hg, hDepg⟩ := hDepL g hgk rfl
  obtain ⟨-, hNearg, -⟩ := hNearL g hgk rfl
  obtain ⟨hPO, hs01, hA1, -, -, hS2, -, -, hs3, hD⟩ := hDB
  have hPP := (Fact.out : ParameterBoundsHold) g hg
  have hs0 : 0 < depthThreshold c.parameters := by
    obtain ⟨-, hc0, hc1, -⟩ := hPP.tubeRadius_bounds
    unfold depthThreshold
    rw [← hgk]
    have h10 : 1 < 10 / g.params.cutoffRadius := by rw [lt_div_iff₀ hc0]; linarith
    have := Real.log_pos h10
    linarith
  have hc : ConstantInequalities c := ⟨hA1, hs0, hs01, by linarith, (hD .horizontalNeg).2.2.2.2.1⟩
  have hs3' : 16 ≤ c.terminalDepth := by linarith
  have hL : 0 < g.depth := by linarith [show (0 : ℝ) < 2 ^ 24 by positivity]
  have hTube : TubesAreOpenCharts c.parameters := hPO.tubesAreOpenCharts
  have ht0 : 0 ≤ scaleParameter c g.depth := by unfold scaleParameter; exact inv_nonneg.mpr (by linarith)
  obtain ⟨hRegO, -, hRegSub, -⟩ := hPot.2.1 (scaleParameter c g.depth) ht0
  have hpot_smooth := hPot.2.2.2 (scaleParameter c g.depth) .horizontalNeg ht0
  have hLam13 : ∀ p ∈ c.deepLocus .horizontalNeg, c.depth .horizontalNeg (tubeChart c.parameters .horizontalNeg p) = tubeLogWeight c.initialDepth .horizontalNeg p ∧
      ∀ E, E ≠ .horizontalNeg → (∀ j, E ≠ neighborFace .horizontalNeg j) → c.depth E (tubeChart c.parameters .horizontalNeg p) = 0 :=
    fun p hp => ⟨((hLam .horizontalNeg).2.1 p hp).1, ((hLam .horizontalNeg).2.1 p hp).2.2⟩
  have hCle : C ≤ g.depth / 4 := by linarith
  have hb1 : 3 * errorZoneDepth g.depth < g.depth / 100 := three_mul_errorZoneDepth_lt hL24
  have heC : ∀ u ∈ c.potentialDomain (scaleParameter c g.depth), ∀ᶠ y in 𝓝 (complexPairToRealFourSpace u), (c.gluedFrame g.depth y).IsInvertible := by
    intro u hu
    have hev : ∀ᶠ y in 𝓝 (complexPairToRealFourSpace u), realFourSpaceToComplexPair y ∈ c.potentialDomain (scaleParameter c g.depth) :=
      (tendsto_realFourSpaceToComplexPair u).eventually (hRegO.mem_nhds hu)
    filter_upwards [hev] with y hy
    obtain ⟨-, hH, hth, -⟩ := hsmoothL.2.2 (realFourSpaceToComplexPair y) hy
    rw [complexPairToRealFourSpace_realFourSpaceToComplexPair] at hH hth
    exact ((Fact.out : FrameOfMetricCalculus).isInvertible_frameOfMetric hth hH.1).1
  have hMF := (Fact.out : FoldingMapsAreInvolutions) g hg
  have hq : horizontalNegFoldingMap p ∈ g.tubeStrip .horizontalNeg 1 := hMF.2.2.1.1.mapsTo hp
  have hinv : ∀ p, horizontalNegFoldingMap (horizontalNegFoldingMap p) = p := hMF.2.2.2.2.1
  have hlg' : c.terminalDepth + 2 ≤ |logNorm (horizontalNegFoldingMap p).2| := by rw [logNorm_horizontalNegFoldingMap_snd, abs_neg]; exact hlg
  obtain ⟨hpD, hPdom, hPDeep, hPraw, hPReg⟩ := mem_deepLocus_of_mem_tubeStrip hc hgk hg hCle hL hDepg hNearg hLam13 hp hlg
  obtain ⟨-, -, hQDeep, hQraw, hQReg⟩ := mem_deepLocus_of_mem_tubeStrip hc hgk hg hCle hL hDepg hNearg hLam13 hq hlg'
  obtain ⟨-, hM1⟩ := hMdlL .horizontalNeg _ hPDeep hPReg (Or.inl (by linarith))
  obtain ⟨hlevQ, hcarryQ⟩ := hMdlL .horizontalNeg _ hQDeep hQReg (Or.inl (by linarith))
  have hsmoothQ := hpot_smooth _ hQDeep (hRegSub hQReg)
  have he := heC _ hPReg
  rcases le_abs'.mp hlg with h | h
  · exact exists_fold_carriesFrameFunctionAt_of_logNorm_le_neg hc hs3' hgk hg hL hTube hinv hp h hpD hPdom hPDeep hPraw hQDeep hQraw hM1 hcarryQ hsmoothQ
      hlevQ he
  · exact exists_fold_carriesFrameFunctionAt_of_le_logNorm hc hs3' hgk hg hL hTube hp h hpD hPdom hPDeep hPraw hQDeep hQraw hM1 hcarryQ hsmoothQ hlevQ he

instance instFactGluedFrameCarriedByFold
    [Fact DeepTubeCarriesModelFrame] [Fact GluedFrameSmoothOnPotentialDomain] [Fact NormalizedPointDepthEstimate] [Fact MiddleDomainDepthStable] [Fact PotentialsSmooth] [Fact TubeDepthProperties]
    [Fact DepthFunctionProperties] [Fact ProfileFunctionProperties] [Fact BubbleGluing.NormalizationPropertiesHold] [Fact BubbleGluing.TubeStripPropertiesHold] [Fact BubbleGluing.MiddleDomainPropertiesHold] [Fact FoldingMapsAreInvolutions]
    [Fact ParameterBoundsHold] [Fact CarriesFrameFunctionProperties] [Fact OrthogonalComplexStructureFacts] [Fact HolomorphicMapCalculus] [Fact LogAbsDetFDerivPullbackProperties] [Fact FrameOfMetricCalculus] :
    Fact GluedFrameCarriedByFold := ⟨gluedFrameCarriedByFold⟩

end MonopoleEquations.BubbleGluing
