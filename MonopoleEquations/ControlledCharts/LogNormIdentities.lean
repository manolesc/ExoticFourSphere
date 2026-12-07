import MonopoleEquations.ControlledCharts.DeepLocusTubeLogWeightBounds
open scoped ContDiff Topology Real ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.FoldingMapLogDeterminant
open MonopoleEquations MonopoleEquations.BubbleGluing

lemma logNorm_mul {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) : logNorm (a * b) = logNorm a + logNorm b := by
  simp only [logNorm, norm_mul]
  exact Real.log_mul (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hb)

lemma logNorm_div {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) : logNorm (a / b) = logNorm a - logNorm b := by
  simp only [logNorm, norm_div]
  exact Real.log_div (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hb)

lemma logNorm_neg (a : ℂ) : logNorm (-a) = logNorm a := by simp [logNorm]

lemma logNorm_conj (a : ℂ) : logNorm (conj a) = logNorm a := by simp [logNorm]

lemma logNorm_inv (a : ℂ) : logNorm a⁻¹ = -logNorm a := by simp [logNorm, Real.log_inv]

lemma logNorm_sq (a : ℂ) : logNorm (a ^ 2) = 2 * logNorm a := by simp [logNorm, Real.log_pow]

lemma logNorm_ofReal_exp (x : ℝ) : logNorm ((Real.exp x : ℝ) : ℂ) = x := by
  simp [logNorm]

lemma logNorm_zero : logNorm 0 = 0 := by simp [logNorm]

lemma ne_zero_of_logNorm_ne_zero {z : ℂ} (h : logNorm z ≠ 0) : z ≠ 0 := by rintro rfl; exact h logNorm_zero

lemma deriv_transitionAtZero {f : ℂ} (h : 2 - f ≠ 0) : deriv transitionAtZero f = 4 / (2 - f) ^ 2 := by
  have h1 : HasDerivAt (fun f : ℂ => 2 * f) 2 f := by simpa using (hasDerivAt_id f).const_mul (2 : ℂ)
  have h2 : HasDerivAt (fun f : ℂ => 2 - f) (-1) f := by simpa using (hasDerivAt_id f).const_sub (2 : ℂ)
  have : HasDerivAt transitionAtZero (4 / (2 - f) ^ 2) f := (h1.div h2 h).congr_deriv (by field_simp; ring)
  exact this.deriv

lemma deriv_transitionAtInfinity {f : ℂ} (h : 2 * f - 1 ≠ 0) : deriv transitionAtInfinity f = -4 / (2 * f - 1) ^ 2 := by
  have h2 : HasDerivAt (fun f : ℂ => 2 * f - 1) 2 f := by
    simpa using ((hasDerivAt_id f).const_mul (2 : ℂ)).sub_const (1 : ℂ)
  have : HasDerivAt transitionAtInfinity (-4 / (2 * f - 1) ^ 2) f :=
    ((hasDerivAt_const f (2 : ℂ)).div h2 h).congr_deriv (by field_simp; ring)
  exact this.deriv

lemma deriv_localCoordAtOne {w : ℂ} (h : w + 1 ≠ 0) : deriv localCoordAtOne w = 4 / (w + 1) ^ 2 := by
  have h1 : HasDerivAt (fun w : ℂ => 2 * (w - 1)) 2 w := by
    simpa using ((hasDerivAt_id w).sub_const (1 : ℂ)).const_mul (2 : ℂ)
  have h2 : HasDerivAt (fun w : ℂ => w + 1) 1 w := by simpa using (hasDerivAt_id w).add_const (1 : ℂ)
  have : HasDerivAt localCoordAtOne (4 / (w + 1) ^ 2) w := (h1.div h2 h).congr_deriv (by field_simp; ring)
  exact this.deriv

lemma pantsEndLogDensity_zero_of_isVertical {D : TubeFace} (hD : isVertical D = true) {w : ℂ} (hw : w ≠ 0) (h2 : 2 - w ≠ 0) :
    pantsEndLogDensity D 0 w = pantsLogDensity w - 2 * logNorm (2 / (w * (2 - w))) := by
  have e : endCoordinate D 0 = transitionAtZero := by funext f; simp [endCoordinate, hD]
  have r : deriv transitionAtZero w / transitionAtZero w = 2 / (w * (2 - w)) := by rw [deriv_transitionAtZero h2]; unfold transitionAtZero; field_simp; ring
  simp only [pantsEndLogDensity, e, r]

lemma pantsEndLogDensity_one_of_isVertical {D : TubeFace} (hD : isVertical D = true) {w : ℂ} (h1 : 2 * w - 1 ≠ 0) :
    pantsEndLogDensity D 1 w = pantsLogDensity w - 2 * logNorm (-2 / (2 * w - 1)) := by
  have e : endCoordinate D 1 = transitionAtInfinity := by funext f; simp [endCoordinate, hD]
  have r : deriv transitionAtInfinity w / transitionAtInfinity w = -2 / (2 * w - 1) := by rw [deriv_transitionAtInfinity h1]; unfold transitionAtInfinity; field_simp; ring
  simp only [pantsEndLogDensity, e, r]

lemma pantsEndLogDensity_two (D : TubeFace) {w : ℂ} (h1 : w + 1 ≠ 0) (h2 : w - 1 ≠ 0) :
    pantsEndLogDensity D 2 w = pantsLogDensity w - 2 * logNorm (2 / ((w + 1) * (w - 1))) := by
  have e : endCoordinate D 2 = localCoordAtOne := by funext f; cases h : isVertical D <;> simp [endCoordinate, h]
  have r : deriv localCoordAtOne w / localCoordAtOne w = 2 / ((w + 1) * (w - 1)) := by rw [deriv_localCoordAtOne h1]; unfold localCoordAtOne; field_simp; ring
  simp only [pantsEndLogDensity, e, r]

lemma pantsEndLogDensity_zero_of_not_isVertical {D : TubeFace} (hD : isVertical D = false) (w : ℂ) :
    pantsEndLogDensity D 0 w = pantsLogDensity w - 2 * logNorm (1 / w) := by
  have e : endCoordinate D 0 = fun w => w := by funext f; simp [endCoordinate, hD]
  simp only [pantsEndLogDensity, e, deriv_id'']

lemma pantsEndLogDensity_one_of_not_isVertical {D : TubeFace} (hD : isVertical D = false) {w : ℂ} (hw : w ≠ 0) :
    pantsEndLogDensity D 1 w = pantsLogDensity w - 2 * logNorm (-1 / w) := by
  have e : endCoordinate D 1 = fun w => w⁻¹ := by funext f; simp [endCoordinate, hD]
  have r : deriv (fun w : ℂ => w⁻¹) w / w⁻¹ = -1 / w := by rw [deriv_inv]; field_simp
  simp only [pantsEndLogDensity, e, r]

lemma triangularEndDepthSum_basePotential_perm {c : ConstantChoice} (t : ℝ) (D D' : TubeFace) (σ : Equiv.Perm (Fin 3)) (w w' : ℂ) (hs3 : 0 ≤ c.terminalDepth)
    (hlb : ∀ j, c.neighbourDepth D' (σ j) w' = c.neighbourDepth D j w) (htri : ∀ j, cornerInTriangle D' (σ j) = cornerInTriangle D j)
    (hrP : ∀ j, c.terminalDepth < c.neighbourDepth D j w → pantsEndLogDensity D' (σ j) w' = pantsEndLogDensity D j w) :
    c.triangularEndDepthSum D' w' = c.triangularEndDepthSum D w ∧ c.basePotential t D' w' - pantsLogDensity w' = c.basePotential t D w - pantsLogDensity w := by
  constructor
  · unfold ConstantChoice.triangularEndDepthSum
    rw [← Equiv.sum_comp σ]
    exact Finset.sum_congr rfl fun j _ => by rw [htri j, hlb j]
  · unfold ConstantChoice.basePotential
    simp only [add_sub_cancel_left]
    rw [← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [htri j, hlb j]
    by_cases h : c.terminalDepth < c.neighbourDepth D j w
    · rw [hrP j h]
    · have : smoothStep (c.neighbourDepth D j w - c.terminalDepth) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      rw [this, zero_mul, zero_mul]

lemma contDiffAt_logNorm {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ logNorm z := by
  show ContDiffAt ℝ ∞ (fun z : ℂ => Real.log ‖z‖) z
  exact (Real.contDiffAt_log.2 (norm_ne_zero_iff.2 hz)).comp z (contDiffAt_norm ℝ hz)

lemma continuousAt_tubeLogWeight {a : ℝ} {D : TubeFace} {p : ComplexTwoSpace} (hgam : ContinuousAt (rampedDepthCorrection a D) p.2) (hp1 : p.1 ≠ 0) :
    ContinuousAt (tubeLogWeight a D) p := by
  show ContinuousAt (fun p : ComplexTwoSpace => faceMultiplicity D * (-logNorm p.1 + rampedDepthCorrection a D p.2)) p
  exact continuousAt_const.mul (((contDiffAt_logNorm hp1).continuousAt.comp continuousAt_fst).neg.add
    (hgam.comp continuousAt_snd))

lemma continuousAt_triangularEndDepthSum {c : ConstantChoice} {D : TubeFace} {w : ℂ} (h : ∀ j, ContinuousAt (fun w => smoothRamp c.initialDepth (endDepth D j w)) w) :
    ContinuousAt (c.triangularEndDepthSum D) w := by
  show ContinuousAt (fun w => ∑ j, if cornerInTriangle D j then c.neighbourDepth D j w else 0) w
  refine tendsto_finsetSum _ fun j _ => ?_
  by_cases hj : cornerInTriangle D j = true
  · simp only [hj, if_true]; exact h j
  · simp only [hj]; exact continuousAt_const

lemma realFourSpaceToComplexPair_complexPairToRealFourSpace [Fact OrthogonalComplexStructureFacts] (z : ComplexTwoSpace) : realFourSpaceToComplexPair (complexPairToRealFourSpace z) = z := by
  obtain ⟨L, h1, h2⟩ := (Fact.out : OrthogonalComplexStructureFacts).exists_continuousLinearEquiv_complexPair
  have := L.symm_apply_apply z
  rw [h1, h2] at this
  exact this

lemma logAbsDetFDeriv_conjComplexPair_comp [Fact OrthogonalComplexStructureFacts] [Fact HolomorphicMapCalculus] [Fact LogAbsDetFDerivPullbackProperties] {Ψ : ComplexTwoSpace → ComplexTwoSpace} {p : ComplexTwoSpace} (h : AnalyticAt ℂ Ψ p) :
    logAbsDetFDeriv (conjComplexPair ∘ Ψ) p = 2 * logNorm (complexDerivDet Ψ p) := by
  have h' : AnalyticAt ℂ Ψ (realFourSpaceToComplexPair (complexPairToRealFourSpace p)) := by rwa [realFourSpaceToComplexPair_complexPairToRealFourSpace]
  have e1 := (Fact.out : LogAbsDetFDerivPullbackProperties).det_fderiv_real_eq_det_fderiv (conjComplexPair ∘ Ψ) (complexPairToRealFourSpace p)
  have e2 := ((Fact.out : HolomorphicMapCalculus).smooth_antilinear_conjComp_of_analyticAt h').2.2
  rw [realFourSpaceToComplexPair_complexPairToRealFourSpace] at e1 e2
  unfold logAbsDetFDeriv
  rw [← e1, e2, abs_of_nonneg (by positivity), Real.log_pow]
  simp [logNorm]

lemma logAbsDetFDeriv_eq_of_isHolomorphicWithSignAt [Fact LogAbsDetFDerivPullbackProperties] {Φ : ComplexTwoSpace → ComplexTwoSpace} {p : ComplexTwoSpace} (h : IsHolomorphicWithSignAt Φ 1 p) : logAbsDetFDeriv Φ p = 2 * logNorm (complexDerivDet Φ p) :=
  (((Fact.out : LogAbsDetFDerivPullbackProperties).isSmoothLocalDiffeomorphAt_of_isHolomorphicWithSignAt Φ 1 p h).2.2.2 rfl).1

theorem complexDerivDet_eq_mul_sub_mul {Φ : ComplexTwoSpace → ComplexTwoSpace} {z : ComplexTwoSpace} (hΦ : DifferentiableAt ℂ Φ z) {a b c d : ℂ}
    (ha : HasDerivAt (fun t => (Φ (t, z.2)).1) a z.1) (hb : HasDerivAt (fun t => (Φ (z.1, t)).1) b z.2)
    (hc : HasDerivAt (fun t => (Φ (t, z.2)).2) c z.1) (hd : HasDerivAt (fun t => (Φ (z.1, t)).2) d z.2) :
    complexDerivDet Φ z = a * d - b * c := by
  have hΦ' : HasFDerivAt Φ (fderiv ℂ Φ z) (z.1, z.2) := by simpa using hΦ.hasFDerivAt
  have e1 : HasDerivAt (fun t => Φ (t, z.2)) (fderiv ℂ Φ z (1, 0)) z.1 :=
    hΦ'.comp_hasDerivAt z.1 ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2))
  have e2 : HasDerivAt (fun t => Φ (z.1, t)) (fderiv ℂ Φ z (0, 1)) z.2 :=
    hΦ'.comp_hasDerivAt z.2 ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))
  have f1 := ((ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt).comp_hasDerivAt z.1 e1
  have f2 := ((ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt).comp_hasDerivAt z.1 e1
  have f3 := ((ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt).comp_hasDerivAt z.2 e2
  have f4 := ((ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt).comp_hasDerivAt z.2 e2
  have u1 := ha.unique f1
  have u2 := hc.unique f2
  have u3 := hb.unique f3
  have u4 := hd.unique f4
  simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] at u1 u2 u3 u4
  simp only [complexDerivDet, u1, u2, u3, u4]

end MonopoleEquations.FoldingMapLogDeterminant
