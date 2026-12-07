import MonopoleEquations.ControlledCharts.FoldFrameInvertibility
open scoped ContDiff Topology Real RealInnerProductSpace ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.FoldChartGluing
open MonopoleEquations MonopoleEquations.BubbleGluing

lemma logNorm_fromNormalized_snd (g : GluingData) (x : ComplexTwoSpace) : logNorm (g.fromNormalized .horizontalNeg x).2 = logNorm x.2 := by
  simp [GluingData.fromNormalized, logNorm, Complex.norm_exp]

lemma continuousAt_logNorm_fst {P : ComplexTwoSpace} (h : P.1 ≠ 0) : ContinuousAt (fun Q : ComplexTwoSpace => logNorm Q.1) P := by
  show ContinuousAt (fun Q : ComplexTwoSpace => Real.log ‖Q.1‖) P
  exact continuous_fst.norm.continuousAt.log (norm_ne_zero_iff.mpr h)

lemma continuousAt_logNorm_snd {P : ComplexTwoSpace} (h : P.2 ≠ 0) : ContinuousAt (fun Q : ComplexTwoSpace => logNorm Q.2) P := by
  show ContinuousAt (fun Q : ComplexTwoSpace => Real.log ‖Q.2‖) P
  exact continuous_snd.norm.continuousAt.log (norm_ne_zero_iff.mpr h)

lemma logNorm_conjFoldLargeSnd_fst (g : GluingData) {P : ComplexTwoSpace} (h1 : P.1 ≠ 0) (h2 : P.2 ≠ 0) :
    logNorm (conjFoldLargeSnd g P).1 = -2 * g.depth + logNorm P.2 - logNorm P.1 := by
  have c1 : conj P.1 ≠ 0 := by simpa using h1
  have c2 : conj P.2 ≠ 0 := by simpa using h2
  have hq2 : -(g.expNegDepth : ℂ) ^ 2 ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ (expNegDepth_ne_zero g))
  simp only [conjFoldLargeSnd]
  rw [logNorm_div (mul_ne_zero hq2 c2) c1, logNorm_mul hq2 c2, logNorm_neg, logNorm_pow, logNorm_conj, logNorm_conj, logNorm_expNegDepth]
  push_cast; ring

lemma logNorm_conjFoldSmallSnd_fst (g : GluingData) {P : ComplexTwoSpace} (h1 : P.1 ≠ 0) (h2 : P.2 ≠ 0) :
    logNorm (conjFoldSmallSnd g P).1 = -2 * g.depth - logNorm P.1 - logNorm P.2 := by
  have c1 : conj P.1 ≠ 0 := by simpa using h1
  have c2 : conj P.2 ≠ 0 := by simpa using h2
  have hq2 : (g.expNegDepth : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (expNegDepth_ne_zero g)
  simp only [conjFoldSmallSnd]
  rw [logNorm_div hq2 (mul_ne_zero c1 c2), logNorm_mul c1 c2, logNorm_pow, logNorm_conj, logNorm_conj, logNorm_expNegDepth]
  push_cast; ring

lemma logNorm_neg_inv_conj (P : ComplexTwoSpace) : logNorm (-(conj P.2)⁻¹) = -logNorm P.2 := by
  rw [logNorm_neg, logNorm_inv, logNorm_conj]

lemma three_mul_errorZoneDepth_lt {L : ℝ} (hL : 2 ^ 24 ≤ L) : 3 * errorZoneDepth L < L / 100 := by
  unfold errorZoneDepth
  have hL0 : 0 ≤ L := by linarith [show (0 : ℝ) ≤ 2 ^ 24 by positivity]
  set b := L ^ (1 / 24 : ℝ) with hbdef
  have hb0 : 0 ≤ b := Real.rpow_nonneg hL0 _
  have hb24 : b ^ 24 = L := by
    rw [hbdef, ← Real.rpow_natCast, ← Real.rpow_mul hL0]; norm_num
  have hb2 : 2 ≤ b := by
    by_contra h
    replace h := not_le.mp h
    have := pow_lt_pow_left₀ h hb0 (by norm_num : (24 : ℕ) ≠ 0)
    rw [hb24] at this
    linarith
  have h23 : (2 : ℝ) ^ 23 ≤ b ^ 23 := pow_le_pow_left₀ (by norm_num) hb2 23
  have : b ^ 24 = b * b ^ 23 := by ring
  nlinarith

lemma lt_norm_of_sixteen_le_logNorm {w : ℂ} (hw : w ≠ 0) (h : 16 ≤ logNorm w) : 100 < ‖w‖ := by
  have h1 : ‖w‖ = Real.exp (logNorm w) := by unfold logNorm; rw [Real.exp_log (norm_pos_iff.mpr hw)]
  have h2 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ logNorm w by linarith)
  rw [h1]; nlinarith

lemma norm_lt_of_logNorm_le_neg_sixteen {w : ℂ} (hw : w ≠ 0) (h : logNorm w ≤ -16) : ‖w‖ < 1 / 100 := by
  have := lt_norm_of_sixteen_le_logNorm (inv_ne_zero hw) (by rw [logNorm_inv]; linarith)
  rw [norm_inv] at this
  have hp : 0 < ‖w‖ := norm_pos_iff.mpr hw
  rw [lt_inv_comm₀ (by norm_num) hp] at this
  linarith [this]

lemma exists_carriesFrameFunctionAt_normalizedTubeChart_fold [Fact OrthogonalComplexStructureFacts] [Fact CarriesFrameFunctionProperties] [Fact BubbleGluing.TubeStripPropertiesHold] {c : ConstantChoice} {g : GluingData} (hgk : g.params = c.parameters)
    (hg : g.IsAdmissible) (hTube : TubesAreOpenCharts c.parameters) {W : ComplexTwoSpace → ComplexTwoSpace} {p : ComplexTwoSpace} (hpD : p ∈ g.normalizedTubeDomain .horizontalNeg)
    (hPdom : g.fromNormalized .horizontalNeg p ∈ tubeDomain c.parameters .horizontalNeg)
    (hM1 : CarriesFrameFunctionAt (potentialFrame (c.tubeModelPotential (scaleParameter c g.depth) .horizontalNeg ∘ realFourSpaceToComplexPair)) (c.gluedFrame g.depth) (potentialLogVolume (c.tubeModelPotential (scaleParameter c g.depth) .horizontalNeg ∘ realFourSpaceToComplexPair))
      (c.gluedLogVolume g.depth) (realMapOfComplexPairMap (tubeChart c.parameters .horizontalNeg)) 1 (complexPairToRealFourSpace (g.fromNormalized .horizontalNeg p)))
    (hcarry₂ : CarriesFrameFunctionAt (potentialFrame (c.tubeModelPotential (scaleParameter c g.depth) .horizontalNeg ∘ realFourSpaceToComplexPair)) (c.gluedFrame g.depth) (potentialLogVolume (c.tubeModelPotential (scaleParameter c g.depth) .horizontalNeg ∘ realFourSpaceToComplexPair))
      (c.gluedLogVolume g.depth) (realMapOfComplexPairMap (tubeChart c.parameters .horizontalNeg)) 1 (complexPairToRealFourSpace (g.fromNormalized .horizontalNeg (horizontalNegFoldingMap p))))
    (hWP : W (g.fromNormalized .horizontalNeg p) = g.fromNormalized .horizontalNeg (horizontalNegFoldingMap p))
    (hW : CarriesFrameFunctionAt (potentialFrame (c.tubeModelPotential (scaleParameter c g.depth) .horizontalNeg ∘ realFourSpaceToComplexPair)) (potentialFrame (c.tubeModelPotential (scaleParameter c g.depth) .horizontalNeg ∘ realFourSpaceToComplexPair))
      (potentialLogVolume (c.tubeModelPotential (scaleParameter c g.depth) .horizontalNeg ∘ realFourSpaceToComplexPair)) (potentialLogVolume (c.tubeModelPotential (scaleParameter c g.depth) .horizontalNeg ∘ realFourSpaceToComplexPair)) (realMapOfComplexPairMap W) (-1)
      (complexPairToRealFourSpace (g.fromNormalized .horizontalNeg p)))
    (he : ∀ᶠ y in 𝓝 (complexPairToRealFourSpace (tubeChart c.parameters .horizontalNeg (g.fromNormalized .horizontalNeg p))), (c.gluedFrame g.depth y).IsInvertible)
    (hmap : ∀ᶠ p' in 𝓝 p, W (g.fromNormalized .horizontalNeg p') = g.fromNormalized .horizontalNeg (horizontalNegFoldingMap p')) :
    ∃ Φ : ComplexTwoSpace → ComplexTwoSpace, (∀ᶠ p' in 𝓝 p, Φ (g.normalizedTubeChart .horizontalNeg p') = g.normalizedTubeChart .horizontalNeg (horizontalNegFoldingMap p')) ∧
      CarriesFrameFunctionAt (c.gluedFrame g.depth) (c.gluedFrame g.depth) (c.gluedLogVolume g.depth) (c.gluedLogVolume g.depth) (realMapOfComplexPairMap Φ) (-1) (complexPairToRealFourSpace (g.normalizedTubeChart .horizontalNeg p)) := by
  obtain ⟨hop, -, hinj, hloc⟩ := hTube .horizontalNeg
  refine ⟨tubeChart c.parameters .horizontalNeg ∘ W ∘ tubeChartInv c.parameters .horizontalNeg, ?_, ?_⟩
  · have hdomN : ∀ᶠ p' in 𝓝 p, p' ∈ g.normalizedTubeDomain .horizontalNeg :=
      (((Fact.out : BubbleGluing.TubeStripPropertiesHold) g hg).isOpen_normalizedTubeDomain .horizontalNeg).mem_nhds hpD
    filter_upwards [hdomN, hmap] with p' h1 h2
    have h1' : g.fromNormalized .horizontalNeg p' ∈ tubeDomain c.parameters .horizontalNeg := by rw [← hgk]; exact h1.2.2
    simp only [GluingData.normalizedTubeChart, hgk, Function.comp, tubeChartInv_tubeChart hinj h1', h2]
  · have := carriesFrameFunctionAt_tubeChart_comp_tubeChartInv hinj hop hPdom (hloc _ hPdom) hM1 hcarry₂ hWP hW he
    have ht : g.normalizedTubeChart .horizontalNeg p = tubeChart c.parameters .horizontalNeg (g.fromNormalized .horizontalNeg p) := by simp [GluingData.normalizedTubeChart, hgk]
    rw [ht]
    exact this

end MonopoleEquations.FoldChartGluing
