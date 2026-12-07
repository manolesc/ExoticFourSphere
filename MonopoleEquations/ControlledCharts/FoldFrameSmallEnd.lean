import MonopoleEquations.ControlledCharts.FoldDeepLocus
open scoped ContDiff Topology Real RealInnerProductSpace ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.FoldChartGluing
open MonopoleEquations MonopoleEquations.BubbleGluing

section
variable [Fact OrthogonalComplexStructureFacts] [Fact HolomorphicMapCalculus] [Fact LogAbsDetFDerivPullbackProperties] [Fact ProfileFunctionProperties] [Fact CarriesFrameFunctionProperties] [Fact BubbleGluing.TubeStripPropertiesHold]
  [Fact BubbleGluing.NormalizationPropertiesHold]

lemma exists_fold_carriesFrameFunctionAt_of_logNorm_le_neg {c : ConstantChoice} {g : GluingData} (hc : ConstantInequalities c) (hs3 : 16 ≤ c.terminalDepth) (hgk : g.params = c.parameters) (hg : g.IsAdmissible) (hL : 0 < g.depth)
    (hTube : TubesAreOpenCharts c.parameters) (hinv : ∀ p, horizontalNegFoldingMap (horizontalNegFoldingMap p) = p) {p : ComplexTwoSpace} (hpS : p ∈ g.tubeStrip .horizontalNeg 1)
    (hlg : logNorm p.2 ≤ -(c.terminalDepth + 2))
    (hpD : p ∈ g.normalizedTubeDomain .horizontalNeg) (hPdom : g.fromNormalized .horizontalNeg p ∈ tubeDomain c.parameters .horizontalNeg)
    (hPDeep : g.fromNormalized .horizontalNeg p ∈ c.deepLocus .horizontalNeg) (hPraw : g.depth / 100 ≤ tubeLogWeight c.initialDepth .horizontalNeg (g.fromNormalized .horizontalNeg p))
    (hQDeep : g.fromNormalized .horizontalNeg (horizontalNegFoldingMap p) ∈ c.deepLocus .horizontalNeg)
    (hQraw : g.depth / 100 ≤ tubeLogWeight c.initialDepth .horizontalNeg (g.fromNormalized .horizontalNeg (horizontalNegFoldingMap p)))
    (hM1 : CarriesFrameFunctionAt (potentialFrame (c.tubeModelPotential (scaleParameter c g.depth) .horizontalNeg ∘ realFourSpaceToComplexPair)) (c.gluedFrame g.depth) (potentialLogVolume (c.tubeModelPotential (scaleParameter c g.depth) .horizontalNeg ∘ realFourSpaceToComplexPair))
      (c.gluedLogVolume g.depth) (realMapOfComplexPairMap (tubeChart c.parameters .horizontalNeg)) 1 (complexPairToRealFourSpace (g.fromNormalized .horizontalNeg p)))
    (hcarry₂ : CarriesFrameFunctionAt (potentialFrame (c.tubeModelPotential (scaleParameter c g.depth) .horizontalNeg ∘ realFourSpaceToComplexPair)) (c.gluedFrame g.depth) (potentialLogVolume (c.tubeModelPotential (scaleParameter c g.depth) .horizontalNeg ∘ realFourSpaceToComplexPair))
      (c.gluedLogVolume g.depth) (realMapOfComplexPairMap (tubeChart c.parameters .horizontalNeg)) 1 (complexPairToRealFourSpace (g.fromNormalized .horizontalNeg (horizontalNegFoldingMap p))))
    (hsmoothQ : IsSmoothNear (c.tubeModelPotential (scaleParameter c g.depth) .horizontalNeg) (g.fromNormalized .horizontalNeg (horizontalNegFoldingMap p)))
    (hlevQ : complexSecondDeriv (c.tubeModelPotential (scaleParameter c g.depth) .horizontalNeg ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (g.fromNormalized .horizontalNeg (horizontalNegFoldingMap p))) ∈ posDefComplexLinearOperators)
    (he : ∀ᶠ y in 𝓝 (complexPairToRealFourSpace (tubeChart c.parameters .horizontalNeg (g.fromNormalized .horizontalNeg p))), (c.gluedFrame g.depth y).IsInvertible) :
    ∃ Φ : ComplexTwoSpace → ComplexTwoSpace, (∀ᶠ p' in 𝓝 p, Φ (g.normalizedTubeChart .horizontalNeg p') = g.normalizedTubeChart .horizontalNeg (horizontalNegFoldingMap p')) ∧
      CarriesFrameFunctionAt (c.gluedFrame g.depth) (c.gluedFrame g.depth) (c.gluedLogVolume g.depth) (c.gluedLogVolume g.depth) (realMapOfComplexPairMap Φ) (-1) (complexPairToRealFourSpace (g.normalizedTubeChart .horizontalNeg p)) := by
  have hNrm := (Fact.out : BubbleGluing.NormalizationPropertiesHold) g hg
  have h1 : (g.fromNormalized .horizontalNeg p).1 ≠ 0 := hPDeep.1
  have h2 : (g.fromNormalized .horizontalNeg p).2 ≠ 0 := hPDeep.2.1
  have hQ1 : (g.fromNormalized .horizontalNeg (horizontalNegFoldingMap p)).1 ≠ 0 := hQDeep.1
  have hQ2 : (g.fromNormalized .horizontalNeg (horizontalNegFoldingMap p)).2 ≠ 0 := hQDeep.2.1
  have hlP : logNorm (g.fromNormalized .horizontalNeg p).2 = logNorm p.2 := logNorm_fromNormalized_snd g p
  have hp1 : p.1 ≠ 0 := hpS.1
  have hp2 : p.2 ≠ 0 := hpS.2.1
  have hsmall : ‖p.2‖ < 1 / 100 := norm_lt_of_logNorm_le_neg_sixteen hp2 (by linarith)
  have he0 : cutoffRadius⁻¹ = 100 := by unfold cutoffRadius; norm_num
  have hq : g.expNegDepth ≠ 0 := by unfold GluingData.expNegDepth; exact (Real.exp_pos _).ne'
  have key : ∀ p' : ComplexTwoSpace, p'.1 ≠ 0 → p'.2 ≠ 0 → ‖p'.2‖ < 1 / 100 →
      conjFoldSmallSnd g (g.fromNormalized .horizontalNeg p') = g.fromNormalized .horizontalNeg (horizontalNegFoldingMap p') := by
    intro p' a b d
    have n2 : 100 < ‖(horizontalNegFoldingMap p').2‖ := by
      simp only [horizontalNegFoldingMap, norm_inv, Complex.norm_conj]
      have hp : 0 < ‖p'.2‖ := norm_pos_iff.mpr b
      rw [lt_inv_comm₀ (by norm_num) hp]; linarith
    have m1 : (horizontalNegFoldingMap p').1 ≠ 0 := by simp [horizontalNegFoldingMap, a]
    have m2 : (horizontalNegFoldingMap p').2 ≠ 0 := by simp [horizontalNegFoldingMap, b]
    have m3 : (horizontalNegFoldingMap p').2 ≠ 1 := by
      intro h; rw [h, norm_one] at n2; linarith
    have hf := hNrm.fromNormalized_horizontalNegFoldingMap_of_le_norm (horizontalNegFoldingMap p') m1 (by rw [he0]; linarith)
    rw [hinv] at hf
    have hm := (hNrm.bijOn_fromNormalized .horizontalNeg).mapsTo (show horizontalNegFoldingMap p' ∈ {p : ComplexTwoSpace | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 ≠ 1} from ⟨m1, m2, m3⟩)
    rw [hf]
    exact conjFoldSmallSnd_conjFoldLargeSnd g hq _ hm.1 hm.2.1
  have hWP : conjFoldSmallSnd g (g.fromNormalized .horizontalNeg p) = g.fromNormalized .horizontalNeg (horizontalNegFoldingMap p) := key p hp1 hp2 hsmall
  have hmap : ∀ᶠ p' in 𝓝 p, conjFoldSmallSnd g (g.fromNormalized .horizontalNeg p') = g.fromNormalized .horizontalNeg (horizontalNegFoldingMap p') := by
    have ev1 : ∀ᶠ p' in 𝓝 p, p'.1 ≠ 0 := continuous_fst.continuousAt.eventually_ne hp1
    have ev2 : ∀ᶠ p' in 𝓝 p, p'.2 ≠ 0 := continuous_snd.continuousAt.eventually_ne hp2
    have ev3 : ∀ᶠ p' in 𝓝 p, ‖p'.2‖ < 1 / 100 :=
      continuous_snd.norm.continuousAt.eventually_lt continuousAt_const hsmall
    filter_upwards [ev1, ev2, ev3] with p' a b d
    exact key p' a b d
  have hHol : IsHolomorphicWithSignAt (conjFoldSmallSnd g) (-1) (g.fromNormalized .horizontalNeg p) := Or.inr ⟨rfl, foldSmallSnd g,
    Eventually.of_forall (fun y => congrFun (conjFoldSmallSnd_eq_comp g) y), analyticAt_foldSmallSnd g h1 h2, by
      rw [complexDerivDet_foldSmallSnd g h1 h2]
      exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (expNegDepth_ne_zero g)))
        (mul_ne_zero (pow_ne_zero _ h1) (pow_ne_zero _ h2))⟩
  have hw : logNorm (g.fromNormalized .horizontalNeg p).2 < -(c.terminalDepth + 1) := by rw [hlP]; linarith
  have rP := tubeLogWeight_horizontalNeg_of_logNorm_snd_lt hc hw
  have lQ1 : logNorm (g.fromNormalized .horizontalNeg (horizontalNegFoldingMap p)).1 = -2 * g.depth - logNorm (g.fromNormalized .horizontalNeg p).1 - logNorm (g.fromNormalized .horizontalNeg p).2 := by
    rw [← hWP]; exact logNorm_conjFoldSmallSnd_fst g h1 h2
  have lQ2 : logNorm (g.fromNormalized .horizontalNeg (horizontalNegFoldingMap p)).2 = -logNorm (g.fromNormalized .horizontalNeg p).2 := by
    rw [← hWP]; exact logNorm_neg_inv_conj _
  have hwQ : c.terminalDepth + 1 < logNorm (g.fromNormalized .horizontalNeg (horizontalNegFoldingMap p)).2 := by rw [lQ2]; linarith
  have rQ := tubeLogWeight_horizontalNeg_of_lt_logNorm_snd hc hwQ
  rw [rP] at hPraw
  rw [rQ, lQ1, lQ2] at hQraw
  have hA := hc.one_le_lengthOffset
  have hsP : logNorm (g.fromNormalized .horizontalNeg p).2 < 0 := by linarith
  have c1 := continuousAt_logNorm_fst h1
  have c2 := continuousAt_logNorm_snd h2
  have hid : c.tubeModelPotential (scaleParameter c g.depth) .horizontalNeg =ᶠ[𝓝 (g.fromNormalized .horizontalNeg p)] volumeFormPullback (c.tubeModelPotential (scaleParameter c g.depth) .horizontalNeg) (conjFoldSmallSnd g) := by
    have e1 : ∀ᶠ P₁ in 𝓝 (g.fromNormalized .horizontalNeg p), P₁.1 ≠ 0 := continuous_fst.continuousAt.eventually_ne h1
    have e2 : ∀ᶠ P₁ in 𝓝 (g.fromNormalized .horizontalNeg p), P₁.2 ≠ 0 := continuous_snd.continuousAt.eventually_ne h2
    have e3 : ∀ᶠ P₁ in 𝓝 (g.fromNormalized .horizontalNeg p), logNorm P₁.2 < -(c.terminalDepth + 1) := c2.eventually_lt continuousAt_const hw
    have c4 : ContinuousAt (fun P₁ : ComplexTwoSpace => -logNorm P₁.1) (g.fromNormalized .horizontalNeg p) := c1.neg
    have c6 : ContinuousAt (fun P₁ : ComplexTwoSpace => 2 * g.depth + logNorm P₁.1 + 2 * logNorm P₁.2) (g.fromNormalized .horizontalNeg p) :=
      (continuousAt_const.add c1).add (continuousAt_const.mul c2)
    have i4 : -c.lengthOffset < -logNorm (g.fromNormalized .horizontalNeg p).1 := by linarith
    have i5 : -logNorm (g.fromNormalized .horizontalNeg p).1 < 2 * g.depth + c.lengthOffset := by linarith
    have i6 : -c.lengthOffset < 2 * g.depth + logNorm (g.fromNormalized .horizontalNeg p).1 + 2 * logNorm (g.fromNormalized .horizontalNeg p).2 := by linarith
    have i7 : 2 * g.depth + logNorm (g.fromNormalized .horizontalNeg p).1 + 2 * logNorm (g.fromNormalized .horizontalNeg p).2 < 2 * g.depth + c.lengthOffset := by linarith
    have e4 : ∀ᶠ P₁ : ComplexTwoSpace in 𝓝 (g.fromNormalized .horizontalNeg p), -c.lengthOffset < -logNorm P₁.1 :=
      continuousAt_const.eventually_lt c4 i4
    have e5 : ∀ᶠ P₁ : ComplexTwoSpace in 𝓝 (g.fromNormalized .horizontalNeg p), -logNorm P₁.1 < 2 * g.depth + c.lengthOffset :=
      c4.eventually_lt continuousAt_const i5
    have e6 : ∀ᶠ P₁ : ComplexTwoSpace in 𝓝 (g.fromNormalized .horizontalNeg p), -c.lengthOffset < 2 * g.depth + logNorm P₁.1 + 2 * logNorm P₁.2 :=
      continuousAt_const.eventually_lt c6 i6
    have e7 : ∀ᶠ P₁ : ComplexTwoSpace in 𝓝 (g.fromNormalized .horizontalNeg p), 2 * g.depth + logNorm P₁.1 + 2 * logNorm P₁.2 < 2 * g.depth + c.lengthOffset :=
      c6.eventually_lt continuousAt_const i7
    filter_upwards [e1, e2, e3, e4, e5, e6, e7] with P₁ a1 a2 a3 a4 a5 a6 a7
    exact tubeModelPotential_eq_pullbackPotential_conjFoldSmallSnd hc g hL a1 a2 a3 a4 a5 a6 a7
  have hW := (Fact.out : CarriesFrameFunctionProperties).potentialFrame_of_holomorphic_pullback (c.tubeModelPotential (scaleParameter c g.depth) .horizontalNeg) (c.tubeModelPotential (scaleParameter c g.depth) .horizontalNeg) (conjFoldSmallSnd g) (-1)
    (g.fromNormalized .horizontalNeg p) hHol (by rw [hWP]; exact hsmoothQ) hid (by rw [hWP]; exact hlevQ)
  exact exists_carriesFrameFunctionAt_normalizedTubeChart_fold hgk hg hTube hpD hPdom hM1 hcarry₂ hWP hW he hmap

end
end MonopoleEquations.FoldChartGluing
