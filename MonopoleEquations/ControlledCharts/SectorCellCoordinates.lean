import MonopoleEquations.ControlledCharts.GluedFrameCarrying
open scoped ContDiff Topology Real RealInnerProductSpace ComplexConjugate
open Set Metric Filter FourManifoldQuotient MonopoleEquations MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.SectorCellGluing

theorem realFourSpaceToComplexPair_complexPairToRealFourSpace (z : ComplexTwoSpace) : realFourSpaceToComplexPair (complexPairToRealFourSpace z) = z := by
  simp [realFourSpaceToComplexPair, complexPairToRealFourSpace]

theorem complexPairToRealFourSpace_realFourSpaceToComplexPair (x : RealFourSpace) : complexPairToRealFourSpace (realFourSpaceToComplexPair x) = x := by
  ext i; fin_cases i <;> simp [realFourSpaceToComplexPair, complexPairToRealFourSpace]

theorem contDiff_realFourSpaceToComplexPair [Fact OrthogonalComplexStructureFacts] : ContDiff ℝ ∞ realFourSpaceToComplexPair := by
  obtain ⟨L, -, h2⟩ := (Fact.out : OrthogonalComplexStructureFacts).exists_continuousLinearEquiv_complexPair; rw [← h2]; exact L.symm.contDiff

theorem contDiff_complexPairToRealFourSpace [Fact OrthogonalComplexStructureFacts] : ContDiff ℝ ∞ complexPairToRealFourSpace := by
  obtain ⟨L, h1, -⟩ := (Fact.out : OrthogonalComplexStructureFacts).exists_continuousLinearEquiv_complexPair; rw [← h1]; exact L.contDiff

theorem tendsto_realFourSpaceToComplexPair [Fact OrthogonalComplexStructureFacts] (p : ComplexTwoSpace) : Tendsto realFourSpaceToComplexPair (𝓝 (complexPairToRealFourSpace p)) (𝓝 p) := by
  simpa [realFourSpaceToComplexPair_complexPairToRealFourSpace] using (contDiff_realFourSpaceToComplexPair.continuous.tendsto (complexPairToRealFourSpace p))

theorem isSmoothNear_comp_realFourSpaceToComplexPair [Fact OrthogonalComplexStructureFacts] {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {f : ComplexTwoSpace → A} {p : ComplexTwoSpace} (h : IsSmoothNear f p) : IsSmoothNear (f ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace p) := by
  unfold IsSmoothNear at *
  filter_upwards [(tendsto_realFourSpaceToComplexPair p).eventually h] with y hy
  exact hy.comp y contDiff_realFourSpaceToComplexPair.contDiffAt

theorem logNorm_mul {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) : logNorm (a * b) = logNorm a + logNorm b := by
  simp only [logNorm, norm_mul]; exact Real.log_mul (by simpa using ha) (by simpa using hb)
theorem logNorm_inv (a : ℂ) : logNorm a⁻¹ = -logNorm a := by simp [logNorm, Real.log_inv]
theorem logNorm_div {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) : logNorm (a / b) = logNorm a - logNorm b := by
  rw [div_eq_mul_inv, logNorm_mul ha (inv_ne_zero hb), logNorm_inv]; ring
theorem logNorm_neg (a : ℂ) : logNorm (-a) = logNorm a := by simp [logNorm]
theorem logNorm_conj (a : ℂ) : logNorm (conj a) = logNorm a := by simp [logNorm]
theorem logNorm_pow (a : ℂ) (n : ℕ) : logNorm (a ^ n) = n * logNorm a := by simp [logNorm, Real.log_pow]
theorem logNorm_ofReal_exp (x : ℝ) : logNorm ((Real.exp x : ℝ) : ℂ) = x := by
  simp [logNorm]

theorem complexDerivDet_prodMk_mul (f F g : ℂ → ℂ) (f' F' g' : ℂ) (z : ComplexTwoSpace) (hf : HasDerivAt f f' z.1)
    (hF : HasDerivAt F F' z.1) (hg : HasDerivAt g g' z.2) :
    complexDerivDet (fun p : ComplexTwoSpace => (f p.1, F p.1 * g p.2)) z = f' * (F z.1 * g') := by
  have h1 : HasFDerivAt (fun p : ComplexTwoSpace => f p.1) (f' • ContinuousLinearMap.fst ℂ ℂ ℂ) z :=
    hf.comp_hasFDerivAt z (hasFDerivAt_fst)
  have h2 : HasFDerivAt (fun p : ComplexTwoSpace => F p.1) (F' • ContinuousLinearMap.fst ℂ ℂ ℂ) z :=
    hF.comp_hasFDerivAt z (hasFDerivAt_fst)
  have h3 : HasFDerivAt (fun p : ComplexTwoSpace => g p.2) (g' • ContinuousLinearMap.snd ℂ ℂ ℂ) z :=
    hg.comp_hasFDerivAt z (hasFDerivAt_snd)
  have h : HasFDerivAt (fun p : ComplexTwoSpace => (f p.1, F p.1 * g p.2)) _ z := h1.prodMk (h2.mul h3)
  rw [complexDerivDet, h.fderiv]
  simp

theorem analyticAt_prodMk_mul {f F g : ℂ → ℂ} {z : ComplexTwoSpace} (hf : AnalyticAt ℂ f z.1) (hF : AnalyticAt ℂ F z.1)
    (hg : AnalyticAt ℂ g z.2) : AnalyticAt ℂ (fun p : ComplexTwoSpace => (f p.1, F p.1 * g p.2)) z := by
  have a1 : AnalyticAt ℂ (fun p : ComplexTwoSpace => f p.1) z := hf.comp analyticAt_fst
  have a2 : AnalyticAt ℂ (fun p : ComplexTwoSpace => F p.1) z := hF.comp analyticAt_fst
  have a3 : AnalyticAt ℂ (fun p : ComplexTwoSpace => g p.2) z := hg.comp analyticAt_snd
  exact a1.prod (a2.mul a3)

theorem logAbsDetFDeriv_eq_two_mul_logNorm_complexDerivDet [Fact HolomorphicMapCalculus] [Fact LogAbsDetFDerivPullbackProperties] (Φ : ComplexTwoSpace → ComplexTwoSpace) (p : ComplexTwoSpace) (h : AnalyticAt ℂ Φ p) :
    logAbsDetFDeriv Φ p = 2 * logNorm (complexDerivDet Φ p) := by
  have h' : AnalyticAt ℂ Φ (realFourSpaceToComplexPair (complexPairToRealFourSpace p)) := by rwa [realFourSpaceToComplexPair_complexPairToRealFourSpace]
  have e1 := ((Fact.out : HolomorphicMapCalculus).smooth_complexLinear_realMap_of_analyticAt h').2.2.2.1
  have e2 := (Fact.out : LogAbsDetFDerivPullbackProperties).det_fderiv_real_eq_det_fderiv Φ (complexPairToRealFourSpace p)
  rw [realFourSpaceToComplexPair_complexPairToRealFourSpace] at e1 e2
  rw [logAbsDetFDeriv, ← e2, e1, abs_of_nonneg (by positivity), Real.log_pow, logNorm]; push_cast; ring

theorem logAbsDetFDeriv_conjComplexPair_comp [Fact HolomorphicMapCalculus] [Fact LogAbsDetFDerivPullbackProperties] (Ψ : ComplexTwoSpace → ComplexTwoSpace) (p : ComplexTwoSpace) (h : AnalyticAt ℂ Ψ p) :
    logAbsDetFDeriv (conjComplexPair ∘ Ψ) p = 2 * logNorm (complexDerivDet Ψ p) := by
  have h' : AnalyticAt ℂ Ψ (realFourSpaceToComplexPair (complexPairToRealFourSpace p)) := by rwa [realFourSpaceToComplexPair_complexPairToRealFourSpace]
  have e1 := ((Fact.out : HolomorphicMapCalculus).smooth_antilinear_conjComp_of_analyticAt h').2.2
  have e2 := (Fact.out : LogAbsDetFDerivPullbackProperties).det_fderiv_real_eq_det_fderiv (conjComplexPair ∘ Ψ) (complexPairToRealFourSpace p)
  rw [realFourSpaceToComplexPair_complexPairToRealFourSpace] at e1 e2
  rw [logAbsDetFDeriv, ← e2, e1, abs_of_nonneg (by positivity), Real.log_pow, logNorm]; push_cast; ring

def symmetricToricPart (A L a b c : ℝ) : ℝ :=
  logSincProfile ((2 * L + 2 * A)⁻¹ * (A + a)) + logSincProfile ((2 * L + 2 * A)⁻¹ * (A + b)) +
    logSincProfile ((2 * L + 2 * A)⁻¹ * (A + c)) - 2 * logSincProfile ((2 * L + 2 * A)⁻¹ * A) - logSincProfile (1 - (2 * L + 2 * A)⁻¹ * A)

theorem interactionTerms_sum_eq_symmetricToricPart [Fact ProfileFunctionProperties] {A L a b : ℝ} (hA : 0 < A) (hL : 0 < L) (ha : 0 ≤ a) (ha' : a < 2 * L)
    (hb : 0 ≤ b) (hb' : b < 2 * L) :
    selfInteractionTerm A (2 * L + 2 * A)⁻¹ a + selfInteractionTerm A (2 * L + 2 * A)⁻¹ b + farInteractionTerm A (2 * L + 2 * A)⁻¹ (a + b) =
      symmetricToricPart A L a b (2 * L - a - b) := by
  set t := (2 * L + 2 * A)⁻¹ with ht0
  have hM : 0 < 2 * L + 2 * A := by linarith
  have ht : t * (2 * L + 2 * A) = 1 := inv_mul_cancel₀ hM.ne'
  have tp : 0 < t := inv_pos.2 hM
  have lt1 : ∀ l, 0 ≤ l → l < 2 * L → t * (A + l) < 1 := fun l _ hl => by
    rw [← ht]; exact mul_lt_mul_of_pos_left (by linarith) tp
  have P := (Fact.out : ProfileFunctionProperties)
  have h0 : t * A < 1 := by have := lt1 0 le_rfl (by linarith); simpa using this
  rw [P.ownTerm_eq_sub_profile A t a hA tp h0 (by linarith) (lt1 a ha ha'),
    P.ownTerm_eq_sub_profile A t b hA tp h0 (by linarith) (lt1 b hb hb'), farInteractionTerm, symmetricToricPart]
  have : 1 - t * (A + (a + b)) = t * (A + (2 * L - a - b)) := by linear_combination -ht
  rw [this]; ring

theorem symmetricToricPart_cycle_and_swap (A L a b c : ℝ) : symmetricToricPart A L a b c = symmetricToricPart A L b c a ∧ symmetricToricPart A L a b c = symmetricToricPart A L b a c := by
  constructor <;> (unfold symmetricToricPart; ring)

theorem endDomain_mem_nhds (g : GluingData) {κ : ComplexTwoSpace} (h : κ ∈ g.endDomain) : g.endDomain ∈ 𝓝 κ := by
  obtain ⟨h1, h2, h3⟩ := h
  have hc1 : ContinuousAt (fun κ : ComplexTwoSpace => g.scaledLogNorm κ.1) κ := by
    unfold GluingData.scaledLogNorm logNorm
    exact ((Real.continuousAt_log (by simpa using h1)).comp
      (continuous_norm.comp continuous_fst).continuousAt).div_const _
  have hc2 : ContinuousAt (fun κ : ComplexTwoSpace => g.scaledLogNorm κ.2) κ := by
    unfold GluingData.scaledLogNorm logNorm
    exact ((Real.continuousAt_log (by simpa using h2)).comp
      (continuous_norm.comp continuous_snd).continuousAt).div_const _
  have hk : ContinuousAt g.scaledLogNormRadius κ := by unfold GluingData.scaledLogNormRadius; exact (hc1.prodMk hc2).norm
  filter_upwards [continuous_fst.continuousAt.eventually_ne h1,
    continuous_snd.continuousAt.eventually_ne h2, hk.eventually_lt continuousAt_const h3]
    with κ' a b c using ⟨a, b, c⟩

theorem ne_zero_and_abs_logNorm_lt_of_mem_endDomain (g : GluingData) {κ : ComplexTwoSpace} (h : κ ∈ g.endDomain) (hL : 0 < g.depth) :
    κ.1 ≠ 0 ∧ κ.2 ≠ 0 ∧ |logNorm κ.1| < g.depth / 25 ∧ |logNorm κ.2| < g.depth / 25 := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, ?_⟩
  have hr : 0 < g.heightUnit := by unfold GluingData.heightUnit; positivity
  simp only [GluingData.scaledLogNormRadius, Prod.norm_def, Real.norm_eq_abs, max_lt_iff, GluingData.scaledLogNorm, abs_div, abs_of_pos hr,
    div_lt_iff₀ hr] at h3
  unfold GluingData.heightUnit at h3
  constructor <;> linarith [h3.1, h3.2]

end MonopoleEquations.SectorCellGluing
