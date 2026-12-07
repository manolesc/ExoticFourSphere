import MonopoleEquations.AreaEstimates.CuspEventualBehaviour
open scoped Topology Real ENNReal ComplexConjugate ContDiff
open Set Metric Filter MeasureTheory Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.CuspAreaDecay
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

theorem exists_complexCoordinate_eventuallyEq_add_const (P : LengthIndependentData) (hS : P.StandardHypotheses) {τ B : ℝ} (hB : P.baseBound - 1 < B) {x : ℂ}
    (hx1 : ‖x‖ ≤ 3 * Real.exp (-(2 * P.baseModulus))) (hxv : 10 < |logNorm (twistCoordOfLog P.baseModulus x)|)
    (hc : ContinuousAt (fun y => logNorm (twistCoordOfLog P.baseModulus y)) x) (hre : x.re ≠ 0) :
    ∃ κ : ℂ, P.complexCoordinate τ B =ᶠ[𝓝 x] fun y => P.twistedCoordinate (P.rampedModulus τ) (1 - smoothStep (τ - 2)) y + κ := by
  have hsm := four_mul_exp_neg_two_baseModulus_lt P hS
  have key : ∀ y : ℂ, ‖y‖ < 4 * Real.exp (-(2 * P.baseModulus)) → |logNorm (twistCoordOfLog P.baseModulus y) - logNorm (twistCoordOfLog P.baseModulus x)| < 1 →
      ‖y‖ < 1 ∧ 2 < |logNorm (twistCoordOfLog P.baseModulus y)| := by
    intro y hy1 hy2
    have := abs_sub_abs_le_abs_sub (logNorm (twistCoordOfLog P.baseModulus x)) (logNorm (twistCoordOfLog P.baseModulus y))
    rw [abs_sub_comm] at this
    constructor <;> linarith
  rcases hre.lt_or_gt with hneg | hpos
  · refine ⟨-((smoothStep (τ - 4) * B / 2 : ℝ) : ℂ) + (LengthIndependentData.rotationAngle τ : ℂ) * I, ?_⟩
    filter_upwards [eventually_norm_lt_and_abs_logNorm_sub_lt P hS hx1 hc, (Complex.continuous_re.tendsto x).eventually (gt_mem_nhds hneg)]
      with y ⟨hy1, hy2⟩ hy3
    obtain ⟨k1, k2⟩ := key y hy1 hy2
    rw [((hS.coordinateFamilySpec.eq_translate_near_punctures τ B hB y k1 (Or.inl k2)).2 hy3.le).2]
    ring
  · refine ⟨((smoothStep (τ - 4) * B / 2 : ℝ) : ℂ), ?_⟩
    filter_upwards [eventually_norm_lt_and_abs_logNorm_sub_lt P hS hx1 hc, (Complex.continuous_re.tendsto x).eventually (lt_mem_nhds hpos)]
      with y ⟨hy1, hy2⟩ hy3
    obtain ⟨k1, k2⟩ := key y hy1 hy2
    exact ((hS.coordinateFamilySpec.eq_translate_near_punctures τ B hB y k1 (Or.inl k2)).1 hy3).2

theorem density_eq_selfInteractionTerm_add_of_le_cuspDepth (P : LengthIndependentData) (hS : P.StandardHypotheses) {b2 : ℝ}
    (hb2 : ∀ t τ B, P.InScaleRange t → P.IsOccurringParam τ B → ∀ x ∈ P.densityDomain t, b2 ≤ P.cuspDepthOfData x →
      P.density t τ B x = cuspDensity P.constants (P.rampedModulus τ) t (latticeReduce (P.rampedModulus τ) (P.twistedCoordinate (P.rampedModulus τ) (1 - smoothStep (τ - 2)) x)))
    {t τ B : ℝ} (ht : P.InScaleRange t) (hD : P.IsOccurringParam τ B) {x : ℂ} (hx : x ∈ P.densityRegion t) (hbx : b2 ≤ P.cuspDepthOfData x)
    (hred : latticeReduce P.baseModulus x = x) (hpos : 0 < P.cuspDepthOfData x) :
    P.density t τ B x = selfInteractionTerm P.constants.lengthOffset t (P.cuspDepthOfData x) + 2 * logNorm (deriv (twistCoordOfLog (P.rampedModulus τ)) (P.twistedCoordinate (P.rampedModulus τ) (1 - smoothStep (τ - 2)) x) /
      twistCoordOfLog (P.rampedModulus τ) (P.twistedCoordinate (P.rampedModulus τ) (1 - smoothStep (τ - 2)) x)) ∧
    latticeReduce (P.rampedModulus τ) (P.twistedCoordinate (P.rampedModulus τ) (1 - smoothStep (τ - 2)) x) = P.twistedCoordinate (P.rampedModulus τ) (1 - smoothStep (τ - 2)) x := by
  have hl : 10 < P.rampedModulus τ := by linarith [(hS.coordinateFamilySpec.contDiff_rampedModulus.2 τ).1, baseModulus_ge_twenty_two_hundred P hS]
  have hr : latticeReduce (P.rampedModulus τ) (P.twistedCoordinate (P.rampedModulus τ) (1 - smoothStep (τ - 2)) x) = P.twistedCoordinate (P.rampedModulus τ) (1 - smoothStep (τ - 2)) x := by
    rw [(hS.coordinateFamilySpec.twistedCoordinate_map_add_latticePoint _ _ hl x 0 0).2.2.2.1, hred]
  have hbe := (hS.coordinateFamilySpec.twistCoordOfLog_twistedCoordinate _ (1 - smoothStep (τ - 2)) hl x).2.2
  have hlt : P.constants.triangularEndDepthSum .horizontalNeg (conj (twistCoordOfLog (P.rampedModulus τ) (P.twistedCoordinate (P.rampedModulus τ) (1 - smoothStep (τ - 2)) x))) = P.cuspDepthOfData x := by
    unfold cuspDepth at hbe
    rw [hr] at hbe
    split_ifs at hbe
    · exact hbe
    · linarith
  have hgood : x ∈ P.densityDomain t := by
    refine ⟨hx.1.2, ?_⟩
    rw [abs_of_nonneg ht.1]
    linarith [hx.2]
  refine ⟨?_, hr⟩
  rw [hb2 t τ B ht hD x hgood hbx, hr]
  simp only [cuspDensity, hlt]

theorem areaDensity_le_of_le_cuspDepth (P : LengthIndependentData) (hS : P.StandardHypotheses) (hPun : PunctureEstimatesHold) (hAth : TwoArtanhHalfProperties) (hDif : SmoothDiffeoFamilyClosure) {b2 : ℝ}
    (hb2s : P.constants.terminalDepth + 20 ≤ b2)
    (hb2 : ∀ t τ B, P.InScaleRange t → P.IsOccurringParam τ B → ∀ x ∈ P.densityDomain t, b2 ≤ P.cuspDepthOfData x →
      P.density t τ B x = cuspDensity P.constants (P.rampedModulus τ) t (latticeReduce (P.rampedModulus τ) (P.twistedCoordinate (P.rampedModulus τ) (1 - smoothStep (τ - 2)) x)))
    {t τ B : ℝ} (ht : P.InScaleRange t) (hD : P.IsOccurringParam τ B) {x : ℂ} (hx : x ∈ P.densityRegion t) (hbx : b2 ≤ P.cuspDepthOfData x) :
    P.areaDensity t τ B x ≤ ENNReal.ofReal (π * (P.constants.lengthOffset ^ 2 / (P.constants.lengthOffset + P.cuspDepthOfData x) ^ 2) *
      (Complex.normSq (deriv (twistCoordOfLog P.baseModulus) x) / ‖twistCoordOfLog P.baseModulus x‖ ^ 2)) := by
  obtain ⟨hred, hx1, h10, hbe, hxp, hxm, hre, hana, hv0, hx2⟩ := cusp_properties_of_terminalDepth_add_le_cuspDepth P hS hPun hx (by linarith)
  have hl0 := baseModulus_ge_twenty_two_hundred P hS
  have hll : P.baseModulus ≤ P.rampedModulus τ := (hS.coordinateFamilySpec.contDiff_rampedModulus.2 τ).1
  have hl : 10 < P.rampedModulus τ := by linarith
  have hc : ContinuousAt (fun y => logNorm (twistCoordOfLog P.baseModulus y)) x :=
    (hana.continuousAt.norm).log (norm_ne_zero_iff.2 hv0)
  have hloc := eventually_twistCoordOfLog_twistedCoordinate_eq P hS hAth (a := 1 - smoothStep (τ - 2)) hll hx1 h10 hc
  obtain ⟨κ, hZ⟩ := exists_complexCoordinate_eventuallyEq_add_const P hS (τ := τ) (B := B) (by linarith [hD.1]) hx1 h10 hc hre
  have hW0 : ContDiff ℝ ∞ (P.twistedCoordinate (P.rampedModulus τ) (1 - smoothStep (τ - 2))) := by
    obtain ⟨g, hg⟩ := hS.coordinateFamilySpec.isSmoothDiffeoFamily_twistedCoordinate
    have hopen : IsOpen {p : ℝ × ℝ | 10 < p.1} := isOpen_lt continuous_const continuous_fst
    exact ((hDif (E := ℝ × ℝ) (E' := ℝ × ℝ) (A := ℂ) _ (fun p : ℝ × ℝ => P.twistedCoordinate p.1 p.2) g
      (fun p : ℝ × ℝ => P.twistedCoordinate p.1 p.2) g).2.2.2 hopen hg (P.rampedModulus τ, 1 - smoothStep (τ - 2)) hl).1
  have hpos : 0 < P.cuspDepthOfData x := by linarith [hS.isAdmissible.initialDepth_add_two_le_terminalDepth, hS.isAdmissible.twenty_le_initialDepth]
  obtain ⟨hU, hr⟩ := density_eq_selfInteractionTerm_add_of_le_cuspDepth P hS hb2 ht hD hx hbx hred hpos
  have hPl := hPun _ hl
  have e0 : ∀ l : ℝ, rectangularLatticePoint l 0 0 = 0 := by intro l; simp [rectangularLatticePoint]
  have hsm := four_mul_exp_neg_two_baseModulus_lt P hS
  have hw1 : ‖P.twistedCoordinate (P.rampedModulus τ) (1 - smoothStep (τ - 2)) x‖ < 1 := by
    have := ((hS.coordinateFamilySpec.twistedCoordinate_map_add_latticePoint _ (1 - smoothStep (τ - 2)) hl x 0 0).2.2.2.2.2.2).1 (by rw [e0, sub_zero]; linarith)
    rwa [e0, sub_zero] at this
  have hwSf := ((hS.coordinateFamilySpec.twistedCoordinate_map_add_latticePoint _ (1 - smoothStep (τ - 2)) hl x 0 0).2.2.2.2.2.1).2 hx.1.2
  have hwm : P.twistedCoordinate (P.rampedModulus τ) (1 - smoothStep (τ - 2)) x ≠ -(puncturePos (P.rampedModulus τ) : ℂ) := by
    have := hwSf.2; rwa [hr] at this
  have hanaw := hPl.analyticAt_twistCoordOfLog _ (by linarith) hwm
  have hdet := abs_det_fderiv_eq_of_eventuallyEq (Complex.norm_exp_ofReal_mul_I _) hZ hloc (hW0.differentiable (by simp) x)
    hanaw.1.differentiableAt hana.differentiableAt
  have hvw : ‖twistCoordOfLog (P.rampedModulus τ) (P.twistedCoordinate (P.rampedModulus τ) (1 - smoothStep (τ - 2)) x)‖ = ‖twistCoordOfLog P.baseModulus x‖ := by
    rw [hloc.self_of_nhds, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hv0' : 0 < ‖twistCoordOfLog P.baseModulus x‖ := norm_pos_iff.2 hv0
  have hq : Real.exp (2 * logNorm (deriv (twistCoordOfLog (P.rampedModulus τ)) (P.twistedCoordinate (P.rampedModulus τ) (1 - smoothStep (τ - 2)) x) /
      twistCoordOfLog (P.rampedModulus τ) (P.twistedCoordinate (P.rampedModulus τ) (1 - smoothStep (τ - 2)) x))) =
      ‖deriv (twistCoordOfLog (P.rampedModulus τ)) (P.twistedCoordinate (P.rampedModulus τ) (1 - smoothStep (τ - 2)) x)‖ ^ 2 / ‖twistCoordOfLog P.baseModulus x‖ ^ 2 := by
    have hd0 : 0 < ‖deriv (twistCoordOfLog (P.rampedModulus τ)) (P.twistedCoordinate (P.rampedModulus τ) (1 - smoothStep (τ - 2)) x)‖ := norm_pos_iff.2 hanaw.2.1
    rw [logNorm, norm_div, hvw, show (2 : ℝ) * Real.log (‖deriv (twistCoordOfLog (P.rampedModulus τ)) (P.twistedCoordinate (P.rampedModulus τ) (1 - smoothStep (τ - 2)) x)‖ /
      ‖twistCoordOfLog P.baseModulus x‖) = Real.log ((‖deriv (twistCoordOfLog (P.rampedModulus τ)) (P.twistedCoordinate (P.rampedModulus τ) (1 - smoothStep (τ - 2)) x)‖ /
      ‖twistCoordOfLog P.baseModulus x‖) ^ 2) by rw [Real.log_pow]; norm_num, Real.exp_log (by positivity), div_pow]
  have hG := exp_selfInteractionTerm_le (by linarith [hS.isAdmissible.one_le_lengthOffset]) ht.1 hpos.le hx.2
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hdet
  unfold LengthIndependentData.areaDensity
  apply ENNReal.ofReal_le_ofReal
  rw [hU, Real.exp_add, hq, Complex.normSq_eq_norm_sq]
  calc _ = Real.exp (selfInteractionTerm P.constants.lengthOffset t (P.cuspDepthOfData x)) * (‖deriv (twistCoordOfLog P.baseModulus) x‖ ^ 2 / ‖twistCoordOfLog P.baseModulus x‖ ^ 2) := by
        rw [← hdet]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hG (by positivity)

end MonopoleEquations.CuspAreaDecay
