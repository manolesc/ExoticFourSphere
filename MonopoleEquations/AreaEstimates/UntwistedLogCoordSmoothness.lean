import MonopoleEquations.AreaEstimates.RadialTwistMap
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.UntwistedLogCoord
open MonopoleEquations.ThickPuncturedDiscCharts

theorem baseModulus_bounds (P : LengthIndependentData) (hs : P.StandardHypotheses) : 2300 ≤ P.baseModulus ∧ P.thickRadius + 1 ≤ P.baseModulus / 2 ∧ 30 ≤ P.thickRadius := by
  obtain ⟨h1, h2, h3, h4⟩ := constants_bounds P hs
  unfold LengthIndependentData.thickRadius
  refine ⟨by linarith, by linarith, by linarith⟩

theorem exp_neg_le_half_of_one_le (x : ℝ) (hx : 1 ≤ x) : Real.exp (-x) ≤ 1 / 2 := by
  have : Real.exp (-x) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
  have h5 : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
    have := Real.add_one_lt_exp (x := 1) (by norm_num)
    linarith
  linarith

theorem isOpen_puncturedDisc (l : ℝ) : IsOpen (puncturedDisc l) :=
  (isOpen_lt continuous_norm continuous_const).inter isOpen_ne

theorem twistCoordInv_twistCoordOfLog (hpun : PunctureEstimatesHold) (l : ℝ) (hl : 10 < l) (W : ℂ) (hW : ‖W‖ < 2) (hW' : W ≠ -puncturePos l) :
    twistCoordInv l (twistCoordOfLog l W) = W :=
  (hpun l hl).twistCoordOfLog_injOn.leftInvOn_invFunOn ⟨hW, hW'⟩

theorem lt_norm_localCoordAtOne_of_mul_lt (c : ℝ) (v : ℂ) (hv : v ≠ -1) (h : c * ‖v + 1‖ < 2 * ‖v - 1‖) : c < ‖localCoordAtOne v‖ := by
  have hp : 0 < ‖v + 1‖ := norm_pos_iff.mpr (fun h' => hv (eq_neg_of_add_eq_zero_left h'))
  rw [norm_localCoordAtOne, lt_div_iff₀ hp]
  exact h

theorem norm_mul_norm_localCoordAtOne_eq_exp (v W : ℂ) (r : ℝ) (hp : localCoordAtOne v * localCoordAtOne (exp W) = -((Real.exp r : ℝ) : ℂ)) :
    ‖localCoordAtOne v‖ * ‖localCoordAtOne (exp W)‖ = Real.exp r := by
  have h2 := congrArg (fun z : ℂ => ‖z‖) hp
  simpa only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)] using h2

theorem exists_eq_untwistedLogCoord_of_mem_openCentreNhd (P : LengthIndependentData) (b : ℝ) (hs : P.StandardHypotheses) (hpun : PunctureEstimatesHold) (hath : TwoArtanhHalfProperties) (y : ℂ) (hy : y ∈ openCentreNhd P b) :
    ∃ W : ℂ, ‖W‖ < 1 / 400 ∧ W ≠ -puncturePos P.baseModulus ∧ W ≠ puncturePos P.baseModulus ∧ twistCoordOfLog P.baseModulus W = P.radialTwistMap (-1) y ∧ untwistedLogCoord P y = W ∧
      ‖localCoordAtOne (exp W)‖ ≤ Real.exp (-(2 * P.baseModulus) + P.baseModulus / 2) := by
  obtain ⟨hl1, hl2, hl3⟩ := baseModulus_bounds P hs
  have hl : 10 < P.baseModulus := by linarith
  have hA := hpun P.baseModulus hl
  obtain ⟨hy1, hy2, hy3⟩ := hy
  have hc0 : 0 ≤ Real.exp (-(P.thickRadius + 1)) := (Real.exp_pos _).le
  have hc : Real.exp (-(P.thickRadius + 1)) ≤ 1 / 2 := exp_neg_le_half_of_one_le _ (by linarith)
  have hK : Real.exp (-(P.thickRadius + 1)) * ‖P.radialTwistMap (-1) y + 1‖ < 2 * ‖P.radialTwistMap (-1) y - 1‖ := by
    by_cases h : |logNorm y| ≤ 1
    · rw [radialTwistMap_eq_self_of_abs_logNorm_le_one P _ y h]; exact hy3
    · exact mul_norm_add_one_lt_of_one_lt_abs_logNorm _ _ hc0 hc (by rw [logNorm_radialTwistMap]; exact not_le.mp h)
  have hv1 : P.radialTwistMap (-1) y ≠ 1 := by
    intro h
    rw [h, sub_self, norm_zero, mul_zero] at hK
    exact absurd hK (not_lt.mpr (mul_nonneg hc0 (norm_nonneg _)))
  have hv0 : P.radialTwistMap (-1) y ≠ 0 := by
    have : 0 < ‖P.radialTwistMap (-1) y‖ := by rw [norm_radialTwistMap]; exact lt_trans (Real.exp_pos _) hy1
    exact norm_pos_iff.mp this
  have hexp2 : 2 * Real.exp (-(2 * P.baseModulus)) ≤ Real.exp (-(P.thickRadius + 1)) := by
    have he : 2 ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
    calc 2 * Real.exp (-(2 * P.baseModulus)) ≤ Real.exp 1 * Real.exp (-(2 * P.baseModulus)) :=
          mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
      _ = Real.exp (1 + -(2 * P.baseModulus)) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have hon : 2 * Real.exp (-(2 * P.baseModulus)) < ‖localCoordAtOne (P.radialTwistMap (-1) y)‖ ∨ P.radialTwistMap (-1) y = -1 := by
    by_cases h : P.radialTwistMap (-1) y = -1
    · exact Or.inr h
    · exact Or.inl (lt_of_le_of_lt hexp2 (lt_norm_localCoordAtOne_of_mul_lt _ _ h hK))
  obtain ⟨W, hW1, hWp, hWv⟩ := hA.exists_twistCoordOfLog_eq _ hon hv1
  have hpsi : untwistedLogCoord P y = W := by
    show twistCoordInv P.baseModulus (P.radialTwistMap (-1) y) = W
    rw [← hWv]
    exact twistCoordInv_twistCoordOfLog hpun _ hl W (by linarith) hWp
  have hWp' : W ≠ puncturePos P.baseModulus := by
    intro h
    apply hv0
    rw [← hWv]
    exact ((hA.analyticAt_twistCoordOfLog W (by linarith) hWp).2.2.2.1).mpr h
  have hXX : ‖localCoordAtOne (exp W)‖ ≤ Real.exp (-(2 * P.baseModulus) + P.baseModulus / 2) ∧ ‖W‖ < 1 / 400 := by
    by_cases hW0 : W = 0
    · subst hW0
      refine ⟨?_, by norm_num⟩
      simp only [Complex.exp_zero, localCoordAtOne, sub_self, mul_zero, zero_div, norm_zero]
      positivity
    have hp := (hA.analyticAt_twistCoordOfLog W (by linarith) hWp).2.2.2.2 hW0
    rw [hWv] at hp
    have hn := norm_mul_norm_localCoordAtOne_eq_exp _ _ _ hp
    have hvm : P.radialTwistMap (-1) y ≠ -1 := by
      intro h
      rw [h, localCoordAtOne_neg_one, norm_zero, zero_mul] at hn
      exact (Real.exp_pos _).ne' hn.symm
    have hlb := lt_norm_localCoordAtOne_of_mul_lt _ _ hvm hK
    have hX0 : 0 ≤ ‖localCoordAtOne (exp W)‖ := norm_nonneg _
    have hlt : ‖localCoordAtOne (exp W)‖ < Real.exp (-(2 * P.baseModulus) + P.baseModulus / 2) := by
      have e1 : Real.exp (-(2 * P.baseModulus) + P.baseModulus / 2) = Real.exp (-(2 * P.baseModulus)) * Real.exp (P.baseModulus / 2) :=
        Real.exp_add _ _
      have e2 : 1 ≤ Real.exp (-(P.thickRadius + 1)) * Real.exp (P.baseModulus / 2) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
      rw [e1]
      rcases hX0.eq_or_lt with h0 | h0
      · rw [← h0]; positivity
      · have h3 : ‖localCoordAtOne (exp W)‖ * Real.exp (-(P.thickRadius + 1)) < Real.exp (-(2 * P.baseModulus)) := by
          rw [← hn, mul_comm (‖localCoordAtOne (P.radialTwistMap (-1) y)‖)]
          exact mul_lt_mul_of_pos_left hlb h0
        have h4 : 0 < Real.exp (P.baseModulus / 2) := Real.exp_pos _
        nlinarith [mul_lt_mul_of_pos_right h3 h4, mul_le_mul_of_nonneg_left e2 h0.le]
    have hE : Real.exp (-(2 * P.baseModulus) + P.baseModulus / 2) * 800 ≤ 1 := by
      have h5 : 800 ≤ Real.exp (3 * P.baseModulus / 2) := by linarith [Real.add_one_le_exp (3 * P.baseModulus / 2)]
      have h6 : Real.exp (-(2 * P.baseModulus) + P.baseModulus / 2) * Real.exp (3 * P.baseModulus / 2) = 1 := by
        rw [← Real.exp_add, show -(2 * P.baseModulus) + P.baseModulus / 2 + 3 * P.baseModulus / 2 = 0 by ring]
        exact Real.exp_zero
      nlinarith [Real.exp_pos (-(2 * P.baseModulus) + P.baseModulus / 2)]
    have hsz := (hath.norm_localCoord_exp_bounds W hW1.le).1
    exact ⟨hlt.le, by linarith⟩
  exact ⟨W, hXX.2, hWp, hWp', hWv, hpsi, hXX.1⟩

theorem isOpen_openCentreNhd (P : LengthIndependentData) (b : ℝ) : IsOpen (openCentreNhd P b) :=
  (isOpen_lt continuous_const continuous_norm).inter ((isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt (f := fun y : ℂ => Real.exp (-(P.thickRadius + 1)) * ‖y + 1‖) (g := fun y : ℂ => 2 * ‖y - 1‖)
      (by fun_prop) (by fun_prop)))

theorem contDiffAt_radialTwistMap (P : LengthIndependentData) (a : ℝ) (y : ℂ) (hy : y ≠ 0) : ContDiffAt ℝ ∞ (P.radialTwistMap a) y := by
  have hn : ContDiffAt ℝ ∞ (fun v : ℂ => ‖v‖) y := contDiffAt_norm ℝ hy
  have hlg : ContDiffAt ℝ ∞ (fun v : ℂ => logNorm v) y := hn.log (norm_ne_zero_iff.mpr hy)
  have hg : ContDiffAt ℝ ∞ (fun v : ℂ => a * P.twists.radialTwist (logNorm v)) y :=
    contDiffAt_const.mul (P.twists.contDiff_radialTwist.contDiffAt.comp y hlg)
  have hc : ContDiffAt ℝ ∞ (fun v : ℂ => ((a * P.twists.radialTwist (logNorm v) : ℝ) : ℂ) * I) y :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp y hg).mul contDiffAt_const
  unfold LengthIndependentData.radialTwistMap
  exact contDiffAt_id.mul hc.cexp

theorem contDiffAt_twistCoordInv (hpun : PunctureEstimatesHold) (l : ℝ) (hl : 10 < l) (W : ℂ) (hW : ‖W‖ < 2) (hW' : W ≠ -puncturePos l) :
    ContDiffAt ℝ ∞ (twistCoordInv l) (twistCoordOfLog l W) := by
  have hA := hpun l hl
  have := (analyticAt_invFunOn_and_deriv_of_injOn (isOpen_puncturedDisc l) hA.twistCoordOfLog_injOn
    (fun b hb => ⟨(hA.analyticAt_twistCoordOfLog b hb.1 hb.2).1, (hA.analyticAt_twistCoordOfLog b hb.1 hb.2).2.1⟩) W ⟨hW, hW'⟩).1
  exact this.contDiffAt.restrict_scalars ℝ

theorem contDiffAt_untwistedLogCoord (P : LengthIndependentData) (b : ℝ) (hs : P.StandardHypotheses) (hpun : PunctureEstimatesHold) (hath : TwoArtanhHalfProperties) (y : ℂ) (hy : y ∈ openCentreNhd P b) :
    ContDiffAt ℝ ∞ (untwistedLogCoord P) y := by
  obtain ⟨W, hW1, hWp, -, hWv, -, -⟩ := exists_eq_untwistedLogCoord_of_mem_openCentreNhd P b hs hpun hath y hy
  have hl : 10 < P.baseModulus := by linarith [(baseModulus_bounds P hs).1]
  have hy0 : y ≠ 0 := by
    intro h
    have := hy.1
    rw [h, norm_zero] at this
    linarith [Real.exp_pos (-(logRadiusBound P b + 1))]
  have h1 := contDiffAt_twistCoordInv hpun P.baseModulus hl W (by linarith) hWp
  rw [hWv] at h1
  exact h1.comp y (contDiffAt_radialTwistMap P (-1) y hy0)

end MonopoleEquations.UntwistedLogCoord
