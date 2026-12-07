import MonopoleEquations.ControlledCharts.HolomorphicDerivativeDeterminant
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient
noncomputable section

namespace MonopoleEquations.ComplexPairDerivativeDeterminant
open MonopoleEquations.BubbleGluing

theorem eventually_isHolomorphicWithSignAt {Φ : ComplexTwoSpace → ComplexTwoSpace} {σ : ℝ} {p : ComplexTwoSpace} (h : IsHolomorphicWithSignAt Φ σ p) : ∀ᶠ p' in 𝓝 p, IsHolomorphicWithSignAt Φ σ p' := by
  rcases h with ⟨hσ, ha, hc⟩ | ⟨hσ, Ψ, he, ha, hc⟩
  · filter_upwards [ha.eventually_analyticAt, (analyticAt_complexDerivDet ha).continuousAt.eventually_ne hc]
      with q hq1 hq2
    exact Or.inl ⟨hσ, hq1, hq2⟩
  · filter_upwards [he.eventuallyEq_nhds, ha.eventually_analyticAt,
      (analyticAt_complexDerivDet ha).continuousAt.eventually_ne hc] with q h0 hq1 hq2
    exact Or.inr ⟨hσ, Ψ, h0, hq1, hq2⟩

theorem isSmoothLocalDiffeomorphAt_and_complexSecondDeriv_eq_zero [Fact OrthogonalComplexStructureFacts] [Fact HolomorphicMapCalculus] [Fact ComplexSecondDerivCalculus] {Φ : ComplexTwoSpace → ComplexTwoSpace} {σ : ℝ} {p : ComplexTwoSpace}
    (h : IsHolomorphicWithSignAt Φ σ p) : IsSmoothLocalDiffeomorphAt Φ p ∧ (∀ᶠ p' in 𝓝 p, IsHolomorphicWithSignAt Φ σ p') ∧
    complexSecondDeriv (logAbsDetFDeriv Φ ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace p) = 0 ∧ (σ = 1 → logAbsDetFDeriv Φ p = 2 * logNorm (complexDerivDet Φ p) ∧
      complexLinearPart (fderiv ℝ (realMapOfComplexPairMap Φ) (complexPairToRealFourSpace p)) = fderiv ℝ (realMapOfComplexPairMap Φ) (complexPairToRealFourSpace p)) := by
  refine ⟨isSmoothLocalDiffeomorphAt_of_isHolomorphicWithSignAt h, eventually_isHolomorphicWithSignAt h, (complexSecondDeriv_logAbsDetFDeriv_eq_zero h).2, fun hσ => ?_⟩
  rcases h with ⟨-, ha, hc⟩ | ⟨h1, -⟩
  swap
  · rw [h1] at hσ; norm_num at hσ
  obtain ⟨-, h2, h3⟩ := complexLinear_det_eq_sq_norm_complexDerivDet_of_analyticAt ha
  refine ⟨?_, ?_⟩
  · rw [logAbsDetFDeriv_eq_log_abs_det_fderiv, h3.self_of_nhds, realFourSpaceToComplexPair_complexPairToRealFourSpace, abs_pow, abs_norm, Real.log_pow]; simp [logNorm]
  · refine ContinuousLinearMap.ext fun v => ?_
    have hc := h2.self_of_nhds v
    have hJ : ∀ w, complexStructureCLM w = complexStructure w := fun w => rfl
    simp only [complexLinearPart, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.comp_apply, hJ, hc, (Fact.out : OrthogonalComplexStructureFacts).complexStructure_complexStructure]
    rw [sub_neg_eq_add, ← two_smul ℝ, smul_smul]; norm_num

theorem conjComplexPair_add (x y : ComplexTwoSpace) : conjComplexPair (x + y) = conjComplexPair x + conjComplexPair y := by simp [conjComplexPair]
theorem conjComplexPair_smul (c : ℂ) (x : ComplexTwoSpace) : conjComplexPair (c • x) = (starRingEnd ℂ c) • conjComplexPair x := by simp [conjComplexPair]
theorem conjComplexPair_conjComplexPair (x : ComplexTwoSpace) : conjComplexPair (conjComplexPair x) = x := by simp [conjComplexPair]
theorem norm_conjComplexPair (x : ComplexTwoSpace) : ‖conjComplexPair x‖ = ‖x‖ := by simp [conjComplexPair, Prod.norm_def]
theorem continuous_conjComplexPair : Continuous conjComplexPair :=
  (Complex.continuous_conj.comp continuous_fst).prodMk (Complex.continuous_conj.comp continuous_snd)

def conjComplexPairCLM : ComplexTwoSpace →L[ℝ] ComplexTwoSpace := (Complex.conjCLE : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap.prodMap
  (Complex.conjCLE : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap
theorem conjComplexPairCLM_apply (x : ComplexTwoSpace) : conjComplexPairCLM x = conjComplexPair x := rfl

def conjMultilinearMap {n : ℕ} (f : ContinuousMultilinearMap ℂ (fun _ : Fin n => ComplexTwoSpace) ComplexTwoSpace) :
    ContinuousMultilinearMap ℂ (fun _ : Fin n => ComplexTwoSpace) ComplexTwoSpace where
  toFun v := conjComplexPair (f (conjComplexPair ∘ v))
  map_update_add' := by
    intro _ v i x y
    simp only [Function.comp_update, conjComplexPair_add, f.map_update_add]
  map_update_smul' := by
    intro _ v i c x
    simp only [Function.comp_update, conjComplexPair_smul, f.map_update_smul, Complex.conj_conj]
  cont := continuous_conjComplexPair.comp (f.cont.comp
    (continuous_pi fun i => continuous_conjComplexPair.comp (continuous_apply i)))

theorem conjMultilinearMap_apply {n : ℕ} (f : ContinuousMultilinearMap ℂ (fun _ : Fin n => ComplexTwoSpace) ComplexTwoSpace) (v : Fin n → ComplexTwoSpace) :
    conjMultilinearMap f v = conjComplexPair (f (conjComplexPair ∘ v)) := rfl

theorem norm_conjMultilinearMap_le {n : ℕ} (f : ContinuousMultilinearMap ℂ (fun _ : Fin n => ComplexTwoSpace) ComplexTwoSpace) : ‖conjMultilinearMap f‖ ≤ ‖f‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg f) fun m => ?_
  rw [conjMultilinearMap_apply, norm_conjComplexPair]
  refine (f.le_opNorm _).trans (le_of_eq ?_)
  simp [norm_conjComplexPair]

theorem analyticAt_conjComplexPair_comp {Φ : ComplexTwoSpace → ComplexTwoSpace} {z : ComplexTwoSpace} (h : AnalyticAt ℂ Φ z) :
    AnalyticAt ℂ (conjComplexPair ∘ Φ ∘ conjComplexPair) (conjComplexPair z) := by
  obtain ⟨p, r, hp⟩ := h
  refine ⟨fun n => conjMultilinearMap (p n), r, hp.r_le.trans (ENNReal.le_of_forall_nnreal_lt fun r' hr' => ?_),
    hp.r_pos, fun {y} hy => ?_⟩
  · obtain ⟨C, hC⟩ := p.norm_mul_pow_le_of_lt_radius hr'
    exact FormalMultilinearSeries.le_radius_of_bound _ C fun n =>
      (mul_le_mul_of_nonneg_right (norm_conjMultilinearMap_le (p n)) (by positivity)).trans (hC.2 n)
  · have hy' : conjComplexPair y ∈ Metric.eball (0 : ComplexTwoSpace) r := by
      have hnn : ‖conjComplexPair y‖₊ = ‖y‖₊ := NNReal.eq (norm_conjComplexPair y)
      have hn : ‖conjComplexPair y‖ₑ = ‖y‖ₑ := by rw [enorm_eq_nnnorm, enorm_eq_nnnorm, hnn]
      simpa [edist_zero_right, hn] using hy
    have := (hp.hasSum hy').mapL conjComplexPairCLM
    have e1 : (fun n => conjMultilinearMap (p n) fun _ => y) = fun b => conjComplexPairCLM (p b fun _ => conjComplexPair y) := by funext n; rfl
    have e2 : (conjComplexPair ∘ Φ ∘ conjComplexPair) (conjComplexPair z + y) = conjComplexPairCLM (Φ (z + conjComplexPair y)) := by
      simp [conjComplexPairCLM_apply, conjComplexPair_add, conjComplexPair_conjComplexPair]
    rw [e1, e2]; exact this

theorem complexDerivDet_conjComplexPair_comp {Φ : ComplexTwoSpace → ComplexTwoSpace} {z : ComplexTwoSpace} (h : AnalyticAt ℂ Φ z) :
    complexDerivDet (conjComplexPair ∘ Φ ∘ conjComplexPair) (conjComplexPair z) = starRingEnd ℂ (complexDerivDet Φ z) := by
  have hg : DifferentiableAt ℂ (conjComplexPair ∘ Φ ∘ conjComplexPair) (conjComplexPair z) := (analyticAt_conjComplexPair_comp h).differentiableAt
  have hΦ : HasFDerivAt Φ ((fderiv ℂ Φ z).restrictScalars ℝ) (conjComplexPairCLM (conjComplexPair z)) := by
    rw [conjComplexPairCLM_apply, conjComplexPair_conjComplexPair]; exact h.differentiableAt.hasFDerivAt.restrictScalars ℝ
  have h2 : HasFDerivAt (conjComplexPairCLM ∘ Φ ∘ conjComplexPairCLM) (conjComplexPairCLM ∘L (fderiv ℂ Φ z).restrictScalars ℝ ∘L conjComplexPairCLM) (conjComplexPair z) :=
    conjComplexPairCLM.hasFDerivAt.comp (conjComplexPair z) (hΦ.comp (conjComplexPair z) conjComplexPairCLM.hasFDerivAt)
  have e : ∀ v, fderiv ℂ (conjComplexPair ∘ Φ ∘ conjComplexPair) (conjComplexPair z) v = conjComplexPair (fderiv ℂ Φ z (conjComplexPair v)) := by
    intro v
    have h3 := hg.fderiv_restrictScalars ℝ
    have h4 : fderiv ℝ (conjComplexPair ∘ Φ ∘ conjComplexPair) (conjComplexPair z) = conjComplexPairCLM ∘L (fderiv ℂ Φ z).restrictScalars ℝ ∘L conjComplexPairCLM :=
      h2.fderiv
    have := congrArg (fun T : ComplexTwoSpace →L[ℝ] ComplexTwoSpace => T v) (h3.symm.trans h4)
    simpa [conjComplexPairCLM_apply] using this
  unfold complexDerivDet
  simp only [e]
  simp [conjComplexPair, map_sub, map_mul]

theorem complexDerivDet_comp {Φ Ψ : ComplexTwoSpace → ComplexTwoSpace} {p : ComplexTwoSpace} (hΨ : DifferentiableAt ℂ Ψ p) (hΦ : DifferentiableAt ℂ Φ (Ψ p)) :
    complexDerivDet (Φ ∘ Ψ) p = complexDerivDet Φ (Ψ p) * complexDerivDet Ψ p := by
  unfold complexDerivDet
  rw [fderiv_comp p hΦ hΨ]
  set A := fderiv ℂ Φ (Ψ p)
  set B := fderiv ℂ Ψ p
  have e : ∀ w : ComplexTwoSpace, A w = w.1 • A (1, 0) + w.2 • A (0, 1) := fun w => by
    rw [← map_smul, ← map_smul, ← map_add]; congr 1; ext <;> simp
  simp only [ContinuousLinearMap.comp_apply]
  rw [e (B (1, 0)), e (B (0, 1))]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem complexDerivDet_congr_of_eventuallyEq {F G : ComplexTwoSpace → ComplexTwoSpace} {p : ComplexTwoSpace} (h : F =ᶠ[𝓝 p] G) : complexDerivDet F p = complexDerivDet G p := by
  unfold complexDerivDet; rw [h.fderiv_eq]

theorem analyticAt_comp_and_complexDerivDet_ne_zero {Φ Ψ : ComplexTwoSpace → ComplexTwoSpace} {p : ComplexTwoSpace} (hΨ : AnalyticAt ℂ Ψ p) (hΨc : complexDerivDet Ψ p ≠ 0)
    (hΦ : AnalyticAt ℂ Φ (Ψ p)) (hΦc : complexDerivDet Φ (Ψ p) ≠ 0) :
    AnalyticAt ℂ (Φ ∘ Ψ) p ∧ complexDerivDet (Φ ∘ Ψ) p ≠ 0 :=
  ⟨hΦ.comp hΨ, by rw [complexDerivDet_comp hΨ.differentiableAt hΦ.differentiableAt]; exact mul_ne_zero hΦc hΨc⟩

theorem analyticAt_conj_and_complexDerivDet_ne_zero {Φ : ComplexTwoSpace → ComplexTwoSpace} {q : ComplexTwoSpace} (h : AnalyticAt ℂ Φ q) (hc : complexDerivDet Φ q ≠ 0) :
    AnalyticAt ℂ (conjComplexPair ∘ Φ ∘ conjComplexPair) (conjComplexPair q) ∧ complexDerivDet (conjComplexPair ∘ Φ ∘ conjComplexPair) (conjComplexPair q) ≠ 0 :=
  ⟨analyticAt_conjComplexPair_comp h, by rw [complexDerivDet_conjComplexPair_comp h]; exact (map_ne_zero _).2 hc⟩

theorem isHolomorphicWithSignAt_comp {Φ Ψ : ComplexTwoSpace → ComplexTwoSpace} {σ σ' : ℝ} {p : ComplexTwoSpace} (hΨ : IsHolomorphicWithSignAt Ψ σ p) (hΦ : IsHolomorphicWithSignAt Φ σ' (Ψ p)) :
    IsHolomorphicWithSignAt (Φ ∘ Ψ) (σ * σ') p := by
  rcases hΨ with ⟨rfl, ha, hc⟩ | ⟨rfl, Ψ0, he, ha, hc⟩ <;>
    rcases hΦ with ⟨rfl, hb, hd⟩ | ⟨rfl, Φ0, hf, hb, hd⟩
  · exact Or.inl ⟨by norm_num, analyticAt_comp_and_complexDerivDet_ne_zero ha hc hb hd⟩
  · refine Or.inr ⟨by norm_num, Φ0 ∘ Ψ, hf.comp_tendsto ha.continuousAt.tendsto, analyticAt_comp_and_complexDerivDet_ne_zero ha hc hb hd⟩
  · have hp : Ψ p = conjComplexPair (Ψ0 p) := he.self_of_nhds
    obtain ⟨g1, g2⟩ := analyticAt_conj_and_complexDerivDet_ne_zero hb hd
    rw [hp, conjComplexPair_conjComplexPair] at g1 g2
    refine Or.inr ⟨by norm_num, (conjComplexPair ∘ Φ ∘ conjComplexPair) ∘ Ψ0, ?_, analyticAt_comp_and_complexDerivDet_ne_zero ha hc g1 g2⟩
    filter_upwards [he] with q hq
    simp [Function.comp_apply, hq, conjComplexPair_conjComplexPair]
  · have hp : Ψ p = conjComplexPair (Ψ0 p) := he.self_of_nhds
    obtain ⟨g1, g2⟩ := analyticAt_conj_and_complexDerivDet_ne_zero hb hd
    rw [hp, conjComplexPair_conjComplexPair] at g1 g2
    obtain ⟨k1, k2⟩ := analyticAt_comp_and_complexDerivDet_ne_zero ha hc g1 g2
    have hcont : ContinuousAt Ψ p :=
      (continuous_conjComplexPair.continuousAt.comp ha.continuousAt).congr he.symm
    have e1 := hf.comp_tendsto hcont.tendsto
    have eq : Φ ∘ Ψ =ᶠ[𝓝 p] (conjComplexPair ∘ Φ0 ∘ conjComplexPair) ∘ Ψ0 := by
      filter_upwards [e1, he] with q h1 h2
      simp only [Function.comp_apply] at h1 h2 ⊢
      rw [h1, h2]
    refine Or.inl ⟨by norm_num, k1.congr eq.symm, ?_⟩
    rw [complexDerivDet_congr_of_eventuallyEq eq]; exact k2

end MonopoleEquations.ComplexPairDerivativeDeterminant
