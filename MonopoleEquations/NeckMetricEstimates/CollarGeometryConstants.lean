import MonopoleEquations.NeckMetricEstimates.ScaledChart
open scoped ContDiff Topology Real RealInnerProductSpace ENNReal ComplexConjugate
open Set Metric Filter MeasureTheory FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing
namespace GeometricConstants

theorem frameBoundedOn_of_le {e : Frame} {S : Set RealFourSpace} {k : ℕ} {C C' : ℝ} (h : FrameBoundedOn e S k C) (hC : C ≤ C') :
    FrameBoundedOn e S k C' := fun x hx => ⟨(h x hx).1.trans hC, fun j hj => ((h x hx).2 j hj).trans hC⟩

theorem iteratedFDerivBoundedOn_of_le {u : RealFourSpace → ℝ} {S : Set RealFourSpace} {k : ℕ} {C C' : ℝ} (h : IteratedFDerivBoundedOn u S k C) (hC : C ≤ C') :
    IteratedFDerivBoundedOn u S k C' := fun x hx j hj => (h x hx j hj).trans hC

theorem hasQuasiChart_of_le {K : BubblingData} {p : ℝ} {sg : ℝ → ℝ} {x₀ : RealFourSpace} {C C' CB : ℝ} {kv : Prop}
    (h : K.HasQuasiChart p sg x₀ C CB kv) (hC : C ≤ C') : K.HasQuasiChart p sg x₀ C' CB kv := by
  obtain ⟨φ, e', h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  exact ⟨φ, e', h0, h1, h2, h3, h4, frameBoundedOn_of_le h5 hC, iteratedFDerivBoundedOn_of_le h6 hC, h7, h8,
    fun a => ⟨(h9 a).1, iteratedFDerivBoundedOn_of_le (h9 a).2.1 hC, (h9 a).2.2⟩, h10⟩

theorem eventually_initialDepth_nonneg_and_le_lengthOffset : ∀ᶠ c in constantChoiceFilter, 0 ≤ c.initialDepth ∧ c.initialDepth + 10 ≤ c.lengthOffset ∧ 1 ≤ c.lengthOffset := by
  rw [eventually_constantChoiceFilter_iff]
  refine Eventually.of_forall fun k => ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with s1 hs1
  filter_upwards [eventually_ge_atTop (s1 + 10)] with A hA
  exact Eventually.of_forall fun r => Eventually.of_forall fun S2 => Eventually.of_forall fun r1 =>
    Eventually.of_forall fun s3 => ⟨hs1, hA, by show (1 : ℝ) ≤ A; linarith⟩

theorem eventually_pos_and_le_one_millionth : ∀ᶠ κ : ℝ in 𝓝[>] 0, 0 < κ ∧ κ ≤ 1 / 10 ^ 6 := by
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 10 ^ 6 by norm_num)] with κ h using h

theorem eventually_le_mul_sqrt {κ : ℝ} (hκ : 0 < κ) (T : ℝ) : ∀ᶠ L : ℝ in atTop, T ≤ κ * √L :=
  (Real.tendsto_sqrt_atTop.const_mul_atTop hκ).eventually_ge_atTop T

end GeometricConstants
open GeometricConstants

theorem eventually_collarGeometry [Fact PositivityEverywhere] [Fact FrameSmoothAndDeckInvariant] [Fact ReflectionsReverseFrame] [Fact FrameCarriedToHorizontalPosTube] [Fact FrameCarriedToHorizontalNegTube] [Fact FrameCarriedToProductModel]
    [Fact ExistsQuasiCharts] [Fact VolumeDensityBound] : EventuallyCollarGeometry := by
  have hPos : PositivityEverywhere := Fact.out
  have hsmooth : FrameSmoothAndDeckInvariant := Fact.out
  have hFold : ReflectionsReverseFrame := Fact.out
  have h23 : FrameCarriedToHorizontalPosTube := Fact.out
  have h13 : FrameCarriedToHorizontalNegTube := Fact.out
  have hPr : FrameCarriedToProductModel := Fact.out
  have hQc : ExistsQuasiCharts := Fact.out
  have hVol : VolumeDensityBound := Fact.out
  unfold EventuallyCollarGeometry
  filter_upwards [eventually_initialDepth_nonneg_and_le_lengthOffset] with c hc
  filter_upwards [hPos, eventually_pos_and_le_one_millionth] with κ hκP hκ CB Ks hCB hKs
  obtain ⟨hs0, hsA, hA1⟩ := hc
  obtain ⟨c₀, hc₀, L₁, hL₁⟩ := hκP c.lengthOffset CB
  obtain ⟨C1, L₂, hC1, hQ⟩ := hQc κ c.lengthOffset CB Ks c₀ hKs
  obtain ⟨C2, L₃, hC2, hV⟩ := hVol κ c.lengthOffset CB c₀
  obtain ⟨C3, hP⟩ := hPr.2 c.lengthOffset CB
  refine ⟨max (max C1 C2) (max C3 1), ?_, ?_⟩
  · exact le_max_of_le_right (le_max_right _ _)
  have l1 : C1 ≤ max (max C1 C2) (max C3 1) := le_max_of_le_left (le_max_left _ _)
  have l2 : C2 ≤ max (max C1 C2) (max C3 1) := le_max_of_le_left (le_max_right _ _)
  have l3 : C3 ≤ max (max C1 C2) (max C3 1) := le_max_of_le_right (le_max_left _ _)
  filter_upwards [eventually_ge_atTop L₁, eventually_ge_atTop L₂, eventually_ge_atTop L₃,
    eventually_le_mul_sqrt hκ.1 (1000 * (c.lengthOffset + CB)), eventually_le_mul_sqrt hκ.1 100] with L e1 e2 e3 e4 e5 g D B hk hL hadm hB
  subst hL
  set K : BubblingData := ⟨c, g, B, κ⟩ with hK
  have hNum : K.NumericalHypotheses := ⟨hA1, hκ.1, hκ.2, by
    have : 100 * c.lengthOffset ≤ 1000 * (c.lengthOffset + CB) := by linarith
    exact this.trans e4, e5⟩
  have hHyp : K.StandingHypotheses D CB := ⟨hNum, hadm, hk, hCB, e4, hs0, hsA, hB⟩
  have hLow : K.UniformlyPositive c₀ := hL₁ K D hHyp rfl rfl e1
  have hS := hsmooth K D CB c₀ hHyp hLow
  have hq := hQ K D hHyp hLow rfl rfl e2
  have hv := hV K D hHyp hLow rfl rfl e3
  have hp := hP K D hHyp rfl
  refine
    { isOpen_setOf_mem_gluingRegion := hS.1
      frame_isSmoothNear := hS.2.1
      translate_mem_domain := hS.2.2.1
      carry_of_isReflection := hFold K D CB c₀ hHyp hLow
      sheetChart_isSmoothNear := h23 K D CB c₀ hHyp hLow
      latticeDiskChart_isSmoothNear := h13 K D CB c₀ hHyp hLow
      exactStrip_of_abs_re_lt := hPr.1 K D CB c₀ hHyp hLow
      contDiff_and_abs_le_const := ⟨hp.1, fun p σ hσ => (hp.2 p σ hσ).trans l3⟩
      exists_quasiChart := fun p sg h1 h2 x₀ h3 h4 h5 => ?_
      volumeDensity_bound := fun p σ hσ x h1 h2 h3 => ?_ }
  · have := hq p sg h1 h2 x₀ h3 h4 h5
    exact ⟨fun h => hasQuasiChart_of_le (this.1 h) l1, fun h h' => hasQuasiChart_of_le (this.2 h h') l1⟩
  · refine (hv p σ hσ x h1 h2 h3).trans ?_
    gcongr

instance instFactGeometricChartConditions
    [Fact PositivityEverywhere] [Fact FrameSmoothAndDeckInvariant] [Fact ReflectionsReverseFrame] [Fact FrameCarriedToHorizontalPosTube] [Fact FrameCarriedToHorizontalNegTube] [Fact FrameCarriedToProductModel]
    [Fact ExistsQuasiCharts] [Fact VolumeDensityBound] : Fact EventuallyCollarGeometry := ⟨eventually_collarGeometry⟩

end MonopoleEquations.BubbleGluing
