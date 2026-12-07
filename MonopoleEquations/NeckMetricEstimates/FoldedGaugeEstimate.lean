import MonopoleEquations.NeckMetricEstimates.FoldMapFrameFunction
open scoped ContDiff Topology Real RealInnerProductSpace ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.FoldReflection
open MonopoleEquations.BubbleGluing

variable {K : BubblingData}

theorem carriesFrameFunctionAtPoint_trans_of_id_left {e1 e2 e3 : Frame} {f1 f2 f3 : RealFourSpace → ℝ} {φ : RealFourSpace → RealFourSpace} {s : ℝ} {y : RealFourSpace}
    (h1 : CarriesFrameFunctionAtPoint e1 e2 f1 f2 id 1 y) (h2 : CarriesFrameFunctionAtPoint e2 e3 f2 f3 φ s y) (hi : (e2 y).IsInvertible) :
    CarriesFrameFunctionAtPoint e1 e3 f1 f3 φ s y := by
  have hc : frameChangeDerivative e1 e3 φ y = frameChangeDerivative e2 e3 φ y ∘L frameChangeDerivative e1 e2 id y := by
    ext1 v
    simp only [frameChangeDerivative, fderiv_id, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, id, Frame.coframe]
    rw [FrameChangeInverseSqrt.apply_inverse_of_isInvertible hi]
  refine ⟨?_, ?_, ?_⟩
  · rw [hc]; exact orthogonalComplexStructureFacts_holds.isOrientedOrthogonalNormalizingIf_comp h2.1 h1.1
  · rw [hc, orthogonalComplexStructureFacts_holds.complexStructureSign_comp h2.1 h1.1, h2.2.1, h1.2.1, mul_one]
  · rw [h1.2.2]; exact h2.2.2

theorem carriesFrameFunctionAtPoint_trans_of_id_right {e1 e2 e3 : Frame} {f1 f2 f3 : RealFourSpace → ℝ} {φ : RealFourSpace → RealFourSpace} {s : ℝ} {y : RealFourSpace}
    (h1 : CarriesFrameFunctionAtPoint e1 e2 f1 f2 φ s y) (h2 : CarriesFrameFunctionAtPoint e2 e3 f2 f3 id 1 (φ y)) (hi : (e2 (φ y)).IsInvertible) :
    CarriesFrameFunctionAtPoint e1 e3 f1 f3 φ s y := by
  have hc : frameChangeDerivative e1 e3 φ y = frameChangeDerivative e2 e3 id (φ y) ∘L frameChangeDerivative e1 e2 φ y := by
    ext1 v
    simp only [frameChangeDerivative, fderiv_id, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, id, Frame.coframe]
    rw [FrameChangeInverseSqrt.apply_inverse_of_isInvertible hi]
  refine ⟨?_, ?_, ?_⟩
  · rw [hc]; exact orthogonalComplexStructureFacts_holds.isOrientedOrthogonalNormalizingIf_comp h2.1 h1.1
  · rw [hc, orthogonalComplexStructureFacts_holds.complexStructureSign_comp h2.1 h1.1, h2.2.1, h1.2.1, one_mul]
  · rw [h1.2.2]; exact h2.2.2

theorem abs_arctanSinh_le {n : ℝ} (hn : |n| ≤ 12) : |TubeModelGeometry.arctanSinh n| ≤ TubeModelGeometry.arctanSinh 12 := by
  have hm : Monotone TubeModelGeometry.arctanSinh := Real.arctan_strictMono.monotone.comp Real.sinh_strictMono.monotone
  have hodd : TubeModelGeometry.arctanSinh (-12) = -TubeModelGeometry.arctanSinh 12 := by
    show Real.arctan (Real.sinh (-12)) = -Real.arctan (Real.sinh 12)
    rw [Real.sinh_neg, Real.arctan_neg]
  obtain ⟨h1, h2⟩ := abs_le.mp hn
  rw [abs_le]
  exact ⟨by rw [← hodd]; exact hm h1, hm h2⟩

theorem ne_add_torusLattice_of_depth_pos {D : ℝ × ℝ → ℂ} {CB : ℝ} (hB : BaseGeometry K.constants K.gluing D K.baseData CB) {z : ℂ} (hb : 0 < K.baseData.depth z) :
    ∀ θ n j k, |n| ≤ 1 → z ≠ D (θ, n) + K.gluing.torusLattice j k := by
  intro θ n j k hn he
  have hn12 : |n| < 12 := by linarith
  have hmem : D (θ, n) ∈ K.gluing.cuspComplement := (hB.collar.mem_cuspComplementBoundedLog θ n hn12).1
  have hdk := hB.lattice_translate_coord_add K.baseData.deformationTime j k _ hmem
  have hcol := hB.coord_collar_eq K.baseData.deformationTime le_rfl
  have hl := (hB.length_bounds_and_period K.baseData.deformationTime le_rfl).1
  have hre : ((K.baseData.baseData K.baseData.deformationTime).coord (D (θ, n))).re = 2 * (TubeModelGeometry.arctanSinh n / K.baseData.periodScale K.baseData.deformationTime) := by
    rw [hcol.1 θ n hn12]; simp
  have hg := abs_arctanSinh_le (n := n) (by linarith)
  have hbd : |((K.baseData.baseData K.baseData.deformationTime).coord (D (θ, n))).re| ≤ π / K.baseData.periodScale K.baseData.deformationTime - K.baseData.stripMargin := by
    rw [hre, abs_mul, abs_div, abs_of_pos hl, abs_two]
    refine le_trans ?_ hcol.2
    rw [mul_div_assoc', mul_comm]
    exact div_le_div_of_nonneg_right (by linarith) hl.le
  have h0 := ((hB.coord_surjOn_strip K.baseData.deformationTime le_rfl).2 _ hmem hbd).1
  rw [he, hdk.2.2.2.1, h0] at hb
  exact lt_irrefl _ hb

theorem depth_rpow_lt_of_fullWidth_le (h : K.NumericalHypotheses) {M : ℝ} (hM : K.fullWidth ≤ M) : K.gluing.depth ^ (1 / 20 : ℝ) < 13 / 40 * M := by
  obtain ⟨hA, hk, hk1, hL1, hML⟩ := bounds_of_numericalHypotheses h
  have hs : 2 ≤ √K.gluing.depth := by
    by_contra hs; push Not at hs
    have : K.kappa * √K.gluing.depth ≤ 1 / 10 ^ 6 * 2 := mul_le_mul hk1 hs.le (Real.sqrt_nonneg _) (by norm_num)
    linarith [h.2.2.2.2]
  have h1 : K.gluing.depth ^ (1 / 20 : ℝ) ≤ K.gluing.depth ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  rw [← Real.sqrt_eq_rpow] at h1
  have h2 : √K.gluing.depth * √K.gluing.depth = K.gluing.depth := Real.mul_self_sqrt (by linarith)
  nlinarith

end MonopoleEquations.FoldReflection

namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.FoldReflection

theorem reflectionsReverseFrame [Fact CoframeComplexSecondDerivCalculus] [Fact CoframeSpec] [Fact StandingHypothesesConsequences] [Fact ProfileJetBounds] [Fact FrameSmoothAndDeckInvariant] : ReflectionsReverseFrame := by
  intro K D CB c hH hL p σ σ' x hx hX z' hR hcase
  have hN : K.NumericalHypotheses := hH.1
  have hB : BaseGeometry K.constants K.gluing D K.baseData CB := hH.2.2.2.2.2.2.2
  have hCB : 1 ≤ CB := hH.2.2.2.1
  have hz : (realFourSpaceToComplexPair x).2 ∈ K.gluing.cuspComplement := hx.1
  have hG := (Fact.out : FrameSmoothAndDeckInvariant) K D CB c hH hL
  obtain ⟨σ0, hd0, hoff, hall⟩ : ∃ σ0, K.baseData.deformationTime ≤ σ0 ∧ (∀ θ n j k, |n| ≤ 1 → (realFourSpaceToComplexPair x).2 ≠ D (θ, n) + K.gluing.torusLattice j k) ∧
      ∀ τ τ', (τ = σ ∧ τ' = σ' ∨ CB + 1 ≤ K.baseDepth x) → (τ = σ0 ∧ τ' = σ0) ∨ CB + 1 ≤ K.baseDepth x := by
    by_cases hc : CB + 1 ≤ K.baseDepth x
    · exact ⟨K.baseData.deformationTime, le_rfl, ne_add_torusLattice_of_depth_pos hB (by simp only [BubblingData.baseDepth] at hc; linarith), fun τ τ' _ => Or.inr hc⟩
    · rcases hcase with h | ⟨hd, hs, hoff⟩
      · exact absurd h hc
      · refine ⟨σ, hd, hoff, fun τ τ' h => ?_⟩
        rcases h with ⟨h1, h2⟩ | h
        · exact Or.inl ⟨h1, h2.trans hs⟩
        · exact absurd h hc
  obtain ⟨r, a, hrz, hrs, hrev⟩ := (hB.potential_eq_of_isReflection σ0 hd0 _ hz z' hR).2 hoff
  have hUGo : IsOpen (K.gluingRegion p) := hG.1.preimage (continuous_const.prodMk continuous_id)
  have hpt : K.IsRegularPoint p σ0 x := (Fact.out : StandingHypothesesConsequences) K D CB hH |>.2 p σ0 x hx
  have hbz : IsSmoothNear K.baseData.depth (secondComplexCoord x) := by rw [secondComplexCoord_apply]; exact hpt.2.1
  have hfs : IsSmoothNear (K.foldMap p r) x := isSmoothNear_foldMap (isSmoothNear_widthAt_of_isRegularPoint hN hpt) (isSmoothNear_baseDepth hbz) (by rw [secondComplexCoord_apply]; exact hrs)
  have hfc : ContinuousAt (K.foldMap p r) x := (differentiableAt_of_isSmoothNear hfs).continuousAt
  have hbR := hB.depth_eq_of_isReflection _ hz z' hR
  have hbx : K.baseData.depth (r (realFourSpaceToComplexPair x).2) = K.baseDepth x := by rw [hrz]; exact hbR.2
  have hfox : K.foldMap p r x ∈ K.gluingRegion p := by
    obtain ⟨-, hb0, hbL, -⟩ := hpt.2.2.2
    have hML : K.fullWidth ≤ K.widthAt p x := ((Fact.out : ProfileJetBounds).1 K hN p _ _ hpt.2.2.2).2.2.1
    have hX2 : K.shiftedHeight x < 11 / 20 * K.widthAt p x := hx.2.2
    simp only [BubblingData.shiftedHeight] at hX hX2
    obtain ⟨hM0, h1, h2, h3, -, -⟩ := foldZone_bounds_of_numericalHypotheses hN (M := K.widthAt p x) (ah := BubblingData.height x) hML hb0 hbL hX hX2
    have h4 := depth_rpow_lt_of_fullWidth_le hN (M := K.widthAt p x) hML
    refine ⟨?_, ?_, ?_⟩
    · simp only [realFourSpaceToComplexPair_foldMap, hrz]; exact hbR.1
    · rw [height_foldMap]; simp only [BubblingData.oppositeHeight]; linarith
    · rw [shiftedHeight_foldMap hbx, widthAt_foldMap hbx]; simp only [BubblingData.shiftedHeight]; linarith
  have hev : ∀ᶠ w in 𝓝 x, IsFoldZonePoint K p σ0 r a w := by
    filter_upwards [hUGo.mem_nhds hx, hfc.preimage_mem_nhds (hUGo.mem_nhds hfox), eventually_nhds_comp_secondComplexCoord hrev,
      eventually_nhds_comp_secondComplexCoord hrs.eventually_nhds] with w h1 h2 h3 h4
    exact ⟨h1, h2, h3.1, h3.2, h4⟩
  have hbc : ContinuousAt K.baseDepth x := (differentiableAt_of_isSmoothNear (isSmoothNear_baseDepth hbz)).continuousAt
  have hbe : ∀ᶠ w in 𝓝 x, CB + 1 ≤ K.baseDepth x → CB ≤ K.baseDepth w := by
    by_cases hc : CB + 1 ≤ K.baseDepth x
    · filter_upwards [hbc.eventually (lt_mem_nhds (a := CB) (by linarith))] with w hw _ using hw.le
    · exact Filter.Eventually.of_forall fun w h => absurd h hc
  refine ⟨r, hrz, hrs, hrev.mono fun _ h => h.1, hfs, ?_⟩
  filter_upwards [hev.eventually_nhds, hev, hbe] with y hy hgy hby
  have hc := carriesFrameFunctionAtPoint_foldMap hH hL hd0 hy
  refine ⟨hgy.foldMap_mem_gluingRegion, fun τ τ' hττ => ?_⟩
  rcases hall τ τ' hττ with ⟨rfl, rfl⟩ | hcb
  · exact hc.2
  · have hb1 : CB ≤ K.baseDepth y := hby hcb
    have hF := foldZonePointProperties_of_isFoldZonePoint hH hd0 hgy
    have hb2 : CB ≤ K.baseDepth (K.foldMap p r y) := by rw [baseDepth_foldMap, hF.depth_reflection_eq]; exact hb1
    have h1 := hG.2.2.2 p τ σ0 y hgy.mem_gluingRegion hb1
    have h3 := hG.2.2.2 p σ0 τ' _ hgy.foldMap_mem_gluingRegion hb2
    exact carriesFrameFunctionAtPoint_trans_of_id_right (carriesFrameFunctionAtPoint_trans_of_id_left h1 hc.2 (hG.2.1 p σ0 y hgy.mem_gluingRegion).2.2) h3 (hG.2.1 p σ0 _ hgy.foldMap_mem_gluingRegion).2.2

instance instFactFoldedGaugeEstimate [Fact CoframeComplexSecondDerivCalculus] [Fact CoframeSpec] [Fact StandingHypothesesConsequences]
    [Fact ProfileJetBounds] [Fact FrameSmoothAndDeckInvariant] : Fact ReflectionsReverseFrame := ⟨reflectionsReverseFrame⟩

end MonopoleEquations.BubbleGluing
