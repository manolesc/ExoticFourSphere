import MonopoleEquations.NeckMetricEstimates.DeckTranslationHeight
open scoped ContDiff Topology Real RealInnerProductSpace ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.SmoothParameterDependence
open MonopoleEquations.BubbleGluing

theorem deckTranslation_mem_gluingRegion {K : BubblingData} {D : ℝ × ℝ → ℂ} {CB : ℝ} (hH : K.StandingHypotheses D CB) {p : ℝ} {j k m : ℤ} {x : RealFourSpace}
    (hx : x ∈ K.gluingRegion p) : K.deckTranslation j k m x ∈ K.gluingRegion p := by
  have hB := baseGeometry_of_standingHypotheses hH
  obtain ⟨hz, ha, hX⟩ := hx
  have hd := hB.lattice_translate_coord_add 0 j k _ hz
  have hbe : K.baseDepth (K.deckTranslation j k m x) = K.baseDepth x := by simp only [BubblingData.baseDepth, snd_realFourSpaceToComplexPair_deckTranslation, hd.2.2.2.1]
  show _ ∧ _ ∧ _
  refine ⟨?_, ?_, ?_⟩
  · rw [snd_realFourSpaceToComplexPair_deckTranslation]; exact hd.1
  · rw [height_deckTranslation]; exact ha
  · show BubblingData.height _ + K.baseDepth _ / 2 < 11 / 20 * K.widthOfDepth p (K.baseDepth _)
    rw [height_deckTranslation, hbe]; exact hX

theorem carriesFrameFunctionAtPoint_deckTranslation [Fact CovariantUnderBaseDataChange] {K : BubblingData} {D : ℝ × ℝ → ℂ} {CB c : ℝ} (hH : K.StandingHypotheses D CB) (hA : K.UniformlyPositive c)
    {p σ : ℝ} {j k m : ℤ} {x : RealFourSpace} (hx : x ∈ K.gluingRegion p) :
    CarriesFrameFunctionAtPoint (K.frame p σ) (K.frame p σ) (K.logVolumeRatio p σ) (K.logVolumeRatio p σ) (K.deckTranslation j k m) 1 x := by
  have hB := baseGeometry_of_standingHypotheses hH
  have hz := hx.1
  have hd := hB.lattice_translate_coord_add σ j k _ hz
  have hPt := (hA.2 p σ x hx).1
  have hL := (hA.2 p σ x hx).2
  have hPt2 : K.IsRegularPoint p σ (BubblingData.baseMapLift (fun w => w + K.gluing.torusLattice j k) x) :=
    (isRegularPoint_congr (x := K.deckTranslation j k m x) (by rw [realFourSpaceToComplexPair_baseMapLift_snd, snd_realFourSpaceToComplexPair_deckTranslation]) (by rw [height_comp_baseMapLift, height_deckTranslation])).2 (hA.2 p σ _ (deckTranslation_mem_gluingRegion hH hx)).1
  have hb : ∀ᶠ y in 𝓝 (realFourSpaceToComplexPair x).2, K.baseData.depth (y + K.gluing.torusLattice j k) = K.baseData.depth y := by
    filter_upwards [hB.isOpen_cuspComplement.mem_nhds hz] with y hy using (hB.lattice_translate_coord_add σ j k y hy).2.2.2.1
  have h := (Fact.out : CovariantUnderBaseDataChange) K (K.baseData.baseData σ) (K.baseData.baseData σ) K.baseData.depth K.baseData.depth (fun w => w + K.gluing.torusLattice j k) p x
    (2 * π * m) c hH.1 hPt hPt2 hd.2.2.2.2 hb
  rw [deckTranslation_eq]
  exact h.2.2 hL

theorem carriesHolomorphicallyAt_cuspBaseData {K : BubblingData} {ζ ζ' w : ℂ → ℂ} {z : ℂ} (hζ : IsSmoothNear ζ z) (hζ' : IsSmoothNear ζ' z)
    (hbe : ContinuousAt K.baseData.depth z) (hne : K.baseData.depth z ≠ 0)
    (hev : ∀ᶠ y in 𝓝 z, K.baseData.depth y = -2 * (ζ y).re ∧ (Complex.exp (ζ y) = w y ∨ Complex.exp (-ζ y) = w y))
    (hev' : ∀ᶠ y in 𝓝 z, K.baseData.depth y = -2 * (ζ' y).re ∧ (Complex.exp (ζ' y) = w y ∨ Complex.exp (-ζ' y) = w y)) :
    CarriesHolomorphicallyAt (cuspBaseData K ζ K.baseData.depth) (cuspBaseData K ζ' K.baseData.depth) id z := by
  have hζc : ContinuousAt ζ z := hζ.self_of_nhds.continuousAt
  have hζc' : ContinuousAt ζ' z := hζ'.self_of_nhds.continuousAt
  have hg : ContinuousAt (fun y => ζ' y - ζ y) z := hζc'.sub hζc
  have h1 : ∀ᶠ y in 𝓝 z, Complex.exp (ζ' y - ζ y) = 1 := by
    filter_upwards [hev, hev', hbe.eventually_ne hne] with y ⟨hb1, ha1⟩ ⟨hb2, ha2⟩ hn
    have hre : (ζ y).re = (ζ' y).re := by linarith
    have hr0 : (ζ y).re ≠ 0 := by intro h; apply hn; rw [hb1, h]; ring
    rcases ha1 with a1 | a1 <;> rcases ha2 with a2 | a2
    · have hw : w y ≠ 0 := by rw [← a1]; exact Complex.exp_ne_zero _
      rw [Complex.exp_sub, a1, a2, div_self hw]
    · exfalso
      have := congrArg norm (a1.trans a2.symm)
      rw [Complex.norm_exp, Complex.norm_exp, Real.exp_eq_exp, Complex.neg_re] at this
      exact hr0 (by linarith)
    · exfalso
      have := congrArg norm (a1.trans a2.symm)
      rw [Complex.norm_exp, Complex.norm_exp, Real.exp_eq_exp, Complex.neg_re] at this
      exact hr0 (by linarith)
    · have hw : w y ≠ 0 := by rw [← a1]; exact Complex.exp_ne_zero _
      have e : ζ' y - ζ y = -ζ y - -ζ' y := by ring
      rw [e, Complex.exp_sub, a1, a2, div_self hw]
  have h2 : ∀ᶠ y in 𝓝 z, ζ' y - ζ y = ζ' z - ζ z := by
    obtain ⟨n0, hn0⟩ := Complex.exp_eq_one_iff.1 h1.self_of_nhds
    have hball : ∀ᶠ y in 𝓝 z, ‖(ζ' y - ζ y) - (ζ' z - ζ z)‖ < 2 * π := by
      have := hg.eventually (Metric.ball_mem_nhds _ (by positivity : (0:ℝ) < 2 * π))
      filter_upwards [this] with y hy
      rwa [dist_eq_norm] at hy
    filter_upwards [h1, hball] with y hy hb
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 hy
    rw [hn, hn0] at hb ⊢
    have him := lt_of_le_of_lt (Complex.abs_im_le_norm _) hb
    have e : ((n : ℂ) * (2 * π * Complex.I) - (n0 : ℂ) * (2 * π * Complex.I)).im = 2 * π * (n - n0) := by
      simp; ring
    rw [e, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * π)] at him
    have h3 : |((n : ℝ) - n0)| < 1 := by
      by_contra hc; have hc' := not_lt.1 hc; nlinarith [Real.pi_pos]
    have e1 : n - n0 < 1 := by
      have : ((n - n0 : ℤ) : ℝ) < 1 := by push_cast; linarith [(abs_lt.1 h3).2]
      exact_mod_cast this
    have e2 : -1 < n - n0 := by
      have : (-1 : ℝ) < ((n - n0 : ℤ) : ℝ) := by push_cast; linarith [(abs_lt.1 h3).1]
      exact_mod_cast this
    have : n = n0 := by omega
    rw [this]
  refine ⟨fun u => u + (ζ' z - ζ z), fun _ => 0, ?_, ?_, analyticAt_const,
    Eventually.of_forall fun y => contDiffAt_id, ?_⟩
  · exact analyticAt_id.add analyticAt_const
  · simp
  · filter_upwards [h2] with y hy
    refine ⟨?_, ?_, ?_⟩
    · show ζ' y = ζ y + (ζ' z - ζ z)
      linear_combination hy
    · simp [cuspBaseData, logNorm]
    · simp [cuspBaseData, Function.comp_def]

end MonopoleEquations.SmoothParameterDependence
