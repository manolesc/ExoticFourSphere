import MonopoleEquations.ControlledCharts.DeepTubeLocusControlledCharts
open scoped ContDiff Topology Real RealInnerProductSpace Nat
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.TubeChartEstimates

theorem existsControlledChartDeepFace [Fact TubeModelPotentialBound] [Fact ExistsInverseNearId] [Fact ExpChartDerivBound] [Fact PotentialPullbackPerturbation] [Fact TubeChartProperties] [Fact PullbackPotentialEqTubeModel]
    [Fact PotentialsSmooth] [Fact DepthFunctionProperties] [Fact TubeDepthProperties] [Fact OrthogonalComplexStructureFacts] [Fact HolomorphicMapCalculus] [Fact LogAbsDetFDerivPullbackProperties] [Fact ComplexSecondDerivCalculus]
    [Fact MultiplicityCalculus] : ExistsControlledChartDeepFace := by
  obtain ⟨ε₀I, CI, hIN⟩ := exists_inverseNearIdentityConstants_of_invNear (Fact.out : ExistsInverseNearId)
  filter_upwards [(Fact.out : DepthFunctionProperties), (Fact.out : TubeDepthProperties), (Fact.out : TubeModelPotentialBound), (Fact.out : PullbackPotentialEqTubeModel),
    (Fact.out : PotentialsSmooth), eventually_parameters_of_eventually (eventually_tubeCoordChangeRegularOnDivisor Fact.out), eventually_parameters_of_eventually eventually_mem_Ioo_zero_one] with c hDB hLA hMB hMI hPS hTA hc01
  intro S
  obtain ⟨hPOK, hs1, hA1, hr0, hr1, hS2, -, -, hs3, hDf⟩ := hDB
  have hs0 : 1 ≤ depthThreshold c.parameters := by
    unfold depthThreshold
    have : 0 < Real.log (10 / c.parameters.cutoffRadius) := Real.log_pos (by rw [lt_div_iff₀ hc01.1]; linarith)
    linarith
  have hs1nn : 0 ≤ c.initialDepth := by linarith
  have hs30 : 0 ≤ c.terminalDepth := by linarith
  have hK : IsCompact (boundedNeighbourDepthBase c S) :=
    isCompact_boundedNeighbourDepthBase c S hs1nn (fun D w h0 h1 j => ((hDf D).1 c.initialDepth (by linarith) w h0 h1).2 j)
  obtain ⟨β₀, hβ0, hβ1, hth4, hMBβ⟩ := hMB (boundedNeighbourDepthBase c S) hK (ne_zero_and_ne_one_of_mem_boundedNeighbourDepthBase c S)
  obtain ⟨S₁, CM, t₀, hCM1, ht₀, hMBi⟩ := hMBβ β₀ hβ0 le_rfl
  have hK' : IsCompact (cthickening (2 * β₀) (boundedNeighbourDepthBase c S)) := hK.cthickening
  have hK'0 : ∀ w ∈ cthickening (2 * β₀) (boundedNeighbourDepthBase c S), w ≠ 0 ∧ w ≠ 1 :=
    fun w hw => hth4 w (cthickening_mono (by linarith) _ hw)
  obtain ⟨δT, hδT, hfactor⟩ := exists_uniform_tubeChartFactorsAt c.parameters hTA _ hK' hK'0
  obtain ⟨δE, CE, hδE, hCE, hEB⟩ := (Fact.out : ExpChartDerivBound) (TubeFace → ℂ × ℂ) (boundedNeighbourDepthBase c S) (2 * β₀) (tubeCoordChangeDeviation c.parameters) hK
    (by positivity) (fun w hw => isSmoothNear_tubeCoordChangeDeviation_zero c.parameters hTA w (hK'0 w hw).1 (hK'0 w hw).2)
  have hPsi0 : ∀ w ∈ cthickening (2 * β₀) (boundedNeighbourDepthBase c S), tubeCoordChangeDeviation c.parameters (0, w) = 0 :=
    fun w hw => tubeCoordChangeDeviation_zero_of_ne_zero_of_ne_one c.parameters hTA w (hK'0 w hw).1 (hK'0 w hw).2
  obtain ⟨ε₀N, CN, hNM⟩ := exists_nearIdentityPullbackBounds (Fact.out : PotentialPullbackPerturbation) CM hCM1
  have hCN1 : 1 ≤ CN := hNM.2.1
  have hZt : Tendsto (fun a : ℝ => Real.exp (c.lengthOffset / 2) * polyExpBoundConstant * Real.exp (-(a / 4))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun a : ℝ => -(a / 4)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const (by norm_num))
    have := (Real.tendsto_exp_atBot.comp h1).const_mul (Real.exp (c.lengthOffset / 2) * polyExpBoundConstant)
    simpa using this
  have hgood : ∀ᶠ a in atTop,
      Real.exp (c.lengthOffset / 2) * polyExpBoundConstant * Real.exp (-(a / 4)) ≤ δE ∧
      3 * (Real.exp (c.lengthOffset / 2) * polyExpBoundConstant * Real.exp (-(a / 4))) < δT ∧
      CE * (Real.exp (c.lengthOffset / 2) * polyExpBoundConstant * Real.exp (-(a / 4))) ≤ β₀ / 2 ∧
      CE * (Real.exp (c.lengthOffset / 2) * polyExpBoundConstant * Real.exp (-(a / 4))) ≤ 1 ∧
      4 * ((c.radius * c.lengthOffset)⁻¹ + β₀⁻¹) * (CE * (Real.exp (c.lengthOffset / 2) * polyExpBoundConstant * Real.exp (-(a / 4)))) ≤ ε₀I ∧
      CI * (4 * ((c.radius * c.lengthOffset)⁻¹ + β₀⁻¹) * (CE * (Real.exp (c.lengthOffset / 2) * polyExpBoundConstant * Real.exp (-(a / 4))))) ≤ ε₀N ∧
      CI * (4 * ((c.radius * c.lengthOffset)⁻¹ + β₀⁻¹) * (CE * (Real.exp (c.lengthOffset / 2) * polyExpBoundConstant * Real.exp (-(a / 4))))) ≤ 1 := by
    have e1 := hZt.eventually (Iic_mem_nhds hδE)
    have e2 := (hZt.const_mul 3).eventually (Iio_mem_nhds (show 3 * 0 < δT by simpa using hδT))
    have e3 := (hZt.const_mul CE).eventually (Iic_mem_nhds (show CE * 0 < β₀ / 2 by simp; positivity))
    have e4 := (hZt.const_mul CE).eventually (Iic_mem_nhds (show CE * 0 < 1 by simp))
    have e5 := ((hZt.const_mul CE).const_mul (4 * ((c.radius * c.lengthOffset)⁻¹ + β₀⁻¹))).eventually
      (Iic_mem_nhds (show 4 * ((c.radius * c.lengthOffset)⁻¹ + β₀⁻¹) * (CE * 0) < ε₀I by simpa using hIN.1))
    have e6 := (((hZt.const_mul CE).const_mul (4 * ((c.radius * c.lengthOffset)⁻¹ + β₀⁻¹))).const_mul CI).eventually
      (Iic_mem_nhds (show CI * (4 * ((c.radius * c.lengthOffset)⁻¹ + β₀⁻¹) * (CE * 0)) < ε₀N by simpa using hNM.1))
    have e7 := (((hZt.const_mul CE).const_mul (4 * ((c.radius * c.lengthOffset)⁻¹ + β₀⁻¹))).const_mul CI).eventually
      (Iic_mem_nhds (show CI * (4 * ((c.radius * c.lengthOffset)⁻¹ + β₀⁻¹) * (CE * 0)) < 1 by simp))
    filter_upwards [e1, e2, e3, e4, e5, e6, e7] with a h1 h2 h3 h4 h5 h6 h7
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  obtain ⟨a₀, ha₀⟩ := eventually_atTop.1 hgood
  refine ⟨max (max S₁ (2 * c.initialDepth + 3)) (max a₀ 0),
    max (max CN (12 ! * 2 ^ 12 * CM + 2 * CM + 3))
      (CN * CI * (4 * ((c.radius * c.lengthOffset)⁻¹ + β₀⁻¹)) * CE * 12 ! * smoothStepDerivBound * (compositionDerivBound CM + 1) ^ 12 * Real.exp (c.lengthOffset / 2) * polyExpBoundConstant),
    hCN1.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  have hb1 : Tendsto errorZoneDepth atTop atTop := tendsto_rpow_atTop (by norm_num)
  have htL : Tendsto (scaleParameter c) atTop (𝓝 0) := by
    have : Tendsto (fun L : ℝ => 2 * L + 2 * c.lengthOffset) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop (by norm_num))
    exact tendsto_inv_atTop_zero.comp this
  filter_upwards [hb1.eventually_ge_atTop (max 1 (Real.exp CM)), htL.eventually (Iic_mem_nhds ht₀),
    eventually_ge_atTop 0] with L hL1 hL2 hL3
  intro D u hu hlam hnb
  have ht0 : 0 ≤ scaleParameter c L := by unfold scaleParameter; apply inv_nonneg.2; linarith
  have hbL : 1 ≤ errorZoneDepth L := (le_max_left _ _).trans hL1
  have hbCM : Real.exp CM ≤ 2 * errorZoneDepth L := by linarith [le_max_right 1 (Real.exp CM), hL1]
  obtain ⟨hLA1, hLA2, -⟩ := hLA D
  obtain ⟨-, -, hdeep, -⟩ := hLA1 u hu.1
  have hS'1 : max S₁ (2 * c.initialDepth + 3) ≤ max (max S₁ (2 * c.initialDepth + 3)) (max a₀ 0) := le_max_left _ _
  have hS'2 : max a₀ 0 ≤ max (max S₁ (2 * c.initialDepth + 3)) (max a₀ 0) := le_max_right _ _
  have hS₁ : S₁ ≤ max S₁ (2 * c.initialDepth + 3) := le_max_left _ _
  have hs13 : 2 * c.initialDepth + 3 ≤ max S₁ (2 * c.initialDepth + 3) := le_max_right _ _
  have ha0 : a₀ ≤ max a₀ 0 := le_max_left _ _
  have h00 : 0 ≤ max a₀ 0 := le_max_right _ _
  obtain ⟨p, hp, rfl⟩ := hdeep (by linarith)
  obtain ⟨hlD, hlN, hlO⟩ := hLA2 p hp
  rw [hlD] at hlam
  have hpK : p.2 ∈ boundedNeighbourDepthBase c S := by
    simp only [boundedNeighbourDepthBase, mem_iUnion, mem_setOf_eq]
    exact ⟨D, hp.2.1, hp.2.2.1, fun j => (hlN j) ▸ hnb j⟩
  have hraw0 : 0 ≤ tubeLogWeight c.initialDepth D p := by linarith
  have hblk := hMBi D (scaleParameter c L) p ht0 hL2 hp hpK (by linarith) hu
  obtain ⟨mbU, mbR, mbN, mbP⟩ := hblk
  obtain ⟨g1, g2, g3, hbd, g5, g6, g7⟩ := ha₀ (c.lengthOffset + tubeLogWeight c.initialDepth D p) (by linarith)
  have hP0 : 0 ≤ ∏ E, (c.lengthOffset + c.depth E (tubeChart c.parameters D p)) := by
    apply Finset.prod_nonneg
    intro E _
    have := (hLA E).1 _ hu.1
    linarith [this.2.1]
  exact isControlledHolomorphicChart_of_mem_deepLocus c L D p (boundedNeighbourDepthBase c S) hp hpK hu hraw0 hA1 hr0 hr1 hs1nn hs30 hβ0 hβ1 hCM1 hCE hfactor hEB hPsi0 hIN hNM
    mbU mbR mbN mbP
    (fun q hq hraw => by
      have h1 : smoothStep (tubeLogWeight c.initialDepth D q - c.terminalDepth) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
      rw [hMI (scaleParameter c L) D q hq (Or.inl hraw), h1, sub_self, zero_mul, add_zero])
    hLA2 (fun q hq => ((hDf D).2.1 q hq.1 hq.2.1 hq.2.2.1 (by linarith [hq.2.2.2])).1)
    (hPOK.tubesAreOpenCharts D).2.2.1 (hPOK.tubesAreOpenCharts D).2.2.2
    (fun z hz => isSmoothNear_of_isSmoothNear_uncurry ((hPS.2.1 (scaleParameter c L) ht0).2.2.2 z hz))
    (fun q hq hreg => hPS.2.2.2 (scaleParameter c L) D ht0 q hq hreg)
    g1 g2 g3 hbd g5 g6 g7 hbL hbCM (le_max_left _ _) (le_max_right _ _) hP0

instance instFactExistsControlledChartDeepFace
    [Fact TubeModelPotentialBound] [Fact ExistsInverseNearId] [Fact ExpChartDerivBound] [Fact PotentialPullbackPerturbation] [Fact TubeChartProperties] [Fact PullbackPotentialEqTubeModel]
    [Fact PotentialsSmooth] [Fact DepthFunctionProperties] [Fact TubeDepthProperties] [Fact OrthogonalComplexStructureFacts] [Fact HolomorphicMapCalculus] [Fact LogAbsDetFDerivPullbackProperties] [Fact ComplexSecondDerivCalculus]
    [Fact MultiplicityCalculus] : Fact ExistsControlledChartDeepFace := ⟨existsControlledChartDeepFace⟩

end MonopoleEquations.BubbleGluing
