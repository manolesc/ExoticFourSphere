import MonopoleEquations.NeckMetricEstimates.UniformPositivityOfDepthBound
open scoped ContDiff Topology Real RealInnerProductSpace ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.UniformPositivityByDepth
open MonopoleEquations.BubbleGluing MonopoleEquations.SmoothParameterDependence

theorem isUniformlyPositive_of_baseDepth_lt [Fact CovariantUnderBaseDataChange] [Fact StandingHypothesesConsequences] {K : BubblingData} {D : ℝ × ℝ → ℂ} {A CB c : ℝ} (hK : K.StandingHypotheses D CB)
    (hA : K.constants.lengthOffset = A)
    (hc : ∀ (σ₀ : ℝ) (Wd : Set ℝ) (z₀ : ℂ) (m : ℝ) (ψ : ℂ → ℂ) (Zh ph : ℝ × ℂ → ℂ) (Uh bh : ℝ × ℂ → ℝ)
      (κ' : ℂ → ℝ), AdaptedChart K.constants K.gluing K.baseData CB σ₀ Wd z₀ m ψ Zh ph Uh bh κ' →
      (∀ z ∈ K.gluing.cuspComplement, 0 ≤ K.baseData.depth z) → ∀ σ ∈ Wd, ∀ p x, (realFourSpaceToComplexPair x).2 ∈ ball (0 : ℂ) 1 →
      K.baseData.depth (ψ (realFourSpaceToComplexPair x).2) ≤ 10 * (A + CB) → K.gluing.depth ^ (1 / 20 : ℝ) < BubblingData.height x →
      K.IsAdmissibleHeightDepth p (BubblingData.height x) (K.baseData.depth (ψ (realFourSpaceToComplexPair x).2)) →
      (K.withBaseData (chartBaseData Zh ph Uh κ' σ) (K.baseData.depth ∘ ψ)).IsRegularPoint p 0 x ∧ (K.withBaseData (chartBaseData Zh ph Uh κ' σ) (K.baseData.depth ∘ ψ)).IsUniformlyPositive p 0 x c)
    {p σ : ℝ} {x : RealFourSpace} (hx : x ∈ K.gluingRegion p) (hbe : K.baseDepth x < CB) : K.IsUniformlyPositive p σ x c := by
  have hH := (Fact.out : StandingHypothesesConsequences) K D CB hK
  have hglue := hK.2.2.2.2.2.2.2
  have hCB1 : (1 : ℝ) ≤ CB := hK.2.2.2.1
  have hA1 : (1 : ℝ) ≤ K.constants.lengthOffset := hK.1.1
  have hbez : K.baseData.depth (realFourSpaceToComplexPair x).2 < CB := hbe
  obtain ⟨-, -, -, -, -, hzb'⟩ := hH.1 _ hx.1
  have hz' : (realFourSpaceToComplexPair x).2 ∈ K.gluing.cuspComplementBoundedLog := hzb' (le_trans hbez.le (le_depth_div_three_of_standingHypotheses hK))
  have hd := hglue.threshold_margin_bounds.1
  set σ0 := max 0 (min σ (K.baseData.deformationTime + 1)) with hσ0
  have hσ0m : σ0 ∈ Icc 0 (K.baseData.deformationTime + 1) := ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hDσ : K.baseData.baseData σ = K.baseData.baseData σ0 := by
    rcases le_or_gt σ 0 with h | h
    · rw [hσ0, min_eq_left (by linarith), max_eq_left h]
      exact hglue.data_const_outside_interval.1 σ h
    rcases le_or_gt (K.baseData.deformationTime + 1) σ with h' | h'
    · rw [hσ0, min_eq_right h', max_eq_right (by linarith)]
      exact (hglue.data_const_outside_interval.2 σ h').1
    · rw [hσ0, min_eq_left h'.le, max_eq_right h.le]
  obtain ⟨m, ψ, Zh, ph, Uh, bh, κ', hch, -⟩ := hglue.exists_chart σ0 hσ0m _ hz'
  have hmem : σ0 ∈ (if σ0 ≤ K.baseData.deformationTime then Icc (σ0 - 1) (min (σ0 + 1) K.baseData.deformationTime) else ({σ0} : Set ℝ)) := by
    split_ifs with h
    · exact ⟨by linarith, le_min (by linarith) h⟩
    · exact rfl
  set x' : RealFourSpace := complexPairToRealFourSpace ((realFourSpaceToComplexPair x).1, 0) with hx'
  have hx'2 : (realFourSpaceToComplexPair x').2 = 0 := by simp [hx', realFourSpaceToComplexPair_complexPairToRealFourSpace]
  have hx'a : BubblingData.height x' = BubblingData.height x := by rw [hx', height_complexPairToRealFourSpace, realFourSpaceToComplexPair_fst_re]; rfl
  have hψ0 : ψ 0 = (realFourSpaceToComplexPair x).2 := hch.map_zero
  have hlift : BubblingData.baseMapLift ψ x' = x := by
    simp only [BubblingData.baseMapLift, hx', realFourSpaceToComplexPair_complexPairToRealFourSpace, hψ0]
    exact complexPairToRealFourSpace_realFourSpaceToComplexPair x
  have hPtx := hH.2 p σ0 x hx
  have hm := hc σ0 _ _ m ψ Zh ph Uh bh κ' hch (fun y hy => (hH.1 y hy).1) σ0 hmem p x'
    (by rw [hx'2]; simp) (by rw [hx'2, hψ0]; linarith) (by rw [hx'a]; exact hx.2.1)
    (by rw [hx'a, hx'2, hψ0]; exact hPtx.2.2.2)
  have hcar : CarriesHolomorphicallyAt (chartBaseData Zh ph Uh κ' σ0) (K.baseData.baseData σ0) ψ (realFourSpaceToComplexPair x').2 := by
    rw [hx'2]; exact hch.carriesHolomorphicallyAt σ0 hmem 0 (by simp)
  have hcov := (Fact.out : CovariantUnderBaseDataChange) K (chartBaseData Zh ph Uh κ' σ0) (K.baseData.baseData σ0) (K.baseData.depth ∘ ψ) K.baseData.depth ψ p x' 0 c hK.1 hm.1
    (by rw [hlift]; exact hPtx) hcar (Eventually.of_forall fun y => rfl)
  have h2 := hcov.2.1
  rw [baseMapLift_add_complexPairToRealFourSpace_zero, hlift] at h2
  have h3 : (K.withBaseData (K.baseData.baseData σ0) K.baseData.depth).IsUniformlyPositive p 0 x c := h2.mp hm.2
  show (K.withBaseData (K.baseData.baseData σ) K.baseData.depth).IsUniformlyPositive p 0 x c
  rw [hDσ]
  exact h3

end MonopoleEquations.UniformPositivityByDepth

namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.UniformPositivityByDepth MonopoleEquations.SmoothParameterDependence

theorem positivityEverywhere_holds [Fact FibreDataCarrySpec] [Fact CovariantUnderBaseDataChange] [Fact StandingHypothesesConsequences] [Fact PositivityNearCusps] [Fact PositivityAwayFromCusps] : PositivityEverywhere := by
  have h1 : PositivityNearCusps := Fact.out
  have h2 : PositivityAwayFromCusps := Fact.out
  unfold PositivityNearCusps at h1
  unfold PositivityAwayFromCusps at h2
  unfold PositivityEverywhere
  filter_upwards [h1, h2] with κ hC hM
  intro A CB
  by_cases hCB : 1 ≤ CB
  swap
  · exact ⟨1, one_pos, 0, fun K D hK => absurd hK.2.2.2.1 hCB⟩
  obtain ⟨c1, hc1, hC1⟩ := hC A
  obtain ⟨c2, hc2, L₀, hL₀⟩ := hM A CB hCB
  refine ⟨min c1 c2, lt_min hc1 hc2, L₀, fun K D hK hκ hA hL =>
    ⟨lt_min hc1 hc2, fun p σ x hx => ⟨((Fact.out : StandingHypothesesConsequences) K D CB hK).2 p σ x hx, ?_⟩⟩⟩
  rcases le_or_gt CB (K.baseDepth x) with hb | hb
  · exact isUniformlyPositive_mono (isUniformlyPositive_of_le_baseDepth hK (hC1 K hK.1 hκ hA) hx hb) (min_le_left _ _)
  · exact isUniformlyPositive_mono (isUniformlyPositive_of_baseDepth_lt hK hA (hL₀ K hK.1 hκ hA hL) hx hb) (min_le_right _ _)

instance instFactPositivityEverywhere
    [Fact FibreDataCarrySpec] [Fact CovariantUnderBaseDataChange] [Fact StandingHypothesesConsequences] [Fact PositivityNearCusps] [Fact PositivityAwayFromCusps] : Fact PositivityEverywhere :=
  ⟨positivityEverywhere_holds⟩

end MonopoleEquations.BubbleGluing
