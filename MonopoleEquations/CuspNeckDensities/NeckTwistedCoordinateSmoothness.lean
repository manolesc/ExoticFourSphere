import MonopoleEquations.CuspNeckDensities.NeckTwistAngleTerm
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.NeckCollarCharts
open MonopoleEquations MonopoleEquations.BubbleGluing MonopoleEquations.SurfaceDegenerationHypotheses

theorem one_le_norm_localCoordAtOne {w : ℂ} (h : 100 ≤ ‖w‖ ∨ (‖w‖ ≤ 1 / 100)) : 1 ≤ ‖localCoordAtOne w‖ := by
  have hw1 : w + 1 ≠ 0 := by
    intro e; have : w = -1 := by linear_combination e
    rw [this] at h; norm_num at h
  have hp : 0 < ‖w + 1‖ := norm_pos_iff.mpr hw1
  have a : ‖w + 1‖ ≤ ‖w‖ + 1 := by simpa using norm_add_le w 1
  unfold localCoordAtOne
  rw [norm_div, norm_mul, le_div_iff₀ hp, one_mul]
  simp only [Complex.norm_ofNat]
  rcases h with h | h
  · have b : ‖w‖ - 1 ≤ ‖w - 1‖ := by simpa using norm_sub_norm_le w 1
    linarith
  · have b : 1 - ‖w‖ ≤ ‖w - 1‖ := by
      have := norm_sub_norm_le 1 w; rw [norm_sub_rev] at this; simpa using this
    linarith

theorem thickRadius_baseModulus_bounds {P : LengthIndependentData} (hS : P.StandardHypotheses) : 32 ≤ P.thickRadius ∧ 50 * P.thickRadius ≤ P.baseModulus ∧ 2300 ≤ P.baseModulus ∧ 100 * P.constants.lengthOffset ≤ P.baseModulus := by
  have := hS.isAdmissible.twenty_le_initialDepth; have := hS.isAdmissible.one_le_lengthOffset; have := hS.isAdmissible.initialDepth_add_two_le_terminalDepth; have := hS.isAdmissible.hundred_mul_terminalDepth_add_lengthOffset_le
  unfold LengthIndependentData.thickRadius; refine ⟨by linarith, by nlinarith, by nlinarith, by nlinarith⟩

section
variable [hM : Fact NeckRescaleProperties] [Fact NeckRescalingFamilyProperties] [hD : Fact SmoothDiffeoFamilyClosure] {P : LengthIndependentData} (hS : P.StandardHypotheses)
include hS

theorem twistedCoordinate_on_neck {l' : ℝ} (hl : P.baseModulus ≤ l') {x : ℂ} (h1 : P.thickRadius / 2 ≤ x.re) (h2 : x.re ≤ P.baseModulus - P.thickRadius / 2) :
    P.twistedCoordinate l' 1 x = neckRescale P.profile P.profileInv P.baseModulus l' x.re + x.im * I ∧ P.thickRadius / 2 ≤ (P.twistedCoordinate l' 1 x).re ∧
      (P.twistedCoordinate l' 1 x).re ≤ l' - P.thickRadius / 2 := by
  have hb := thickRadius_baseModulus_bounds hS
  have e := modulusChange_eq_neckRescale P hS (l₁ := P.baseModulus) (l₂ := l') (by linarith) (by linarith) x (by linarith) (by linarith)
  have r := neckRescale_mem_margin hS.isAdmissible.isNeckCoordinate (A := P.baseModulus) (A' := l') (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) h1 h2
  have hre : (P.modulusChange P.baseModulus l' x).re = neckRescale P.profile P.profileInv P.baseModulus l' x.re := by rw [e]; simp
  have hrd := le_norm_latticeReduce l' (P.thickRadius / 2) (P.modulusChange P.baseModulus l' x) (by linarith) (by rw [hre]; exact r.1) (by rw [hre]; exact r.2)
  have hw : P.twistedCoordinate l' 1 x = P.modulusChange P.baseModulus l' x :=
    (hS.coordinateFamilySpec.twistCoordOfLog_twistedCoordinate l' 1 (by linarith) x).2.1 (fun hlt => absurd hlt (by linarith))
  rw [hw, hre]; exact ⟨e, r.1, r.2⟩

theorem contDiff_twistedCoordinate {l' : ℝ} (hl : P.baseModulus ≤ l') : ContDiff ℝ ∞ (P.twistedCoordinate l' 1) := by
  obtain ⟨g, hg⟩ := hS.coordinateFamilySpec.isSmoothDiffeoFamily_twistedCoordinate
  have ho : IsOpen {p : ℝ × ℝ | 10 < p.1} := isOpen_lt continuous_const continuous_fst
  have hb := thickRadius_baseModulus_bounds hS
  exact ((hD.out (E' := ℝ) _ (fun p : ℝ × ℝ => P.twistedCoordinate p.1 p.2) g g g).2.2.2 ho hg (l', 1)
    (show (10 : ℝ) < l' by linarith)).1

theorem contDiff_twistAngleTerm : ContDiff ℝ ∞ (twistAngleTerm P) := by
  have hb : ContDiff ℝ ∞ P.twists.areaTwist := P.twists.contDiff_areaTwist
  unfold twistAngleTerm
  have h1 : ContDiff ℝ ∞ fun y : ℂ => P.twists.areaTwist (y.re / P.baseModulus) :=
    hb.comp (Complex.reCLM.contDiff.div_const _)
  exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp h1)).mul contDiff_const

theorem latticePhaseForm_on_neck {l' : ℝ} (hl : P.baseModulus ≤ l') {x : ℂ} (h1 : P.thickRadius / 2 < x.re) (h2 : x.re < P.baseModulus - P.thickRadius / 2) :
    P.latticePhaseForm l' x = -fderiv ℝ (P.twistedCoordinate l' 1) x - fderiv ℝ (twistAngleTerm P) x := by
  have hb := thickRadius_baseModulus_bounds hS
  have hc := hS.isAdmissible.twenty_le_initialDepth; have hc3 := hS.isAdmissible.initialDepth_add_two_le_terminalDepth
  have ha4 : P.thickRadius = P.constants.terminalDepth + 10 := rfl
  have ho : IsOpen {x' : ℂ | P.thickRadius / 2 < x'.re ∧ x'.re < P.baseModulus - P.thickRadius / 2} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)
  have hn : ∀ᶠ x' in 𝓝 x, P.thickRadius / 2 < x'.re ∧ x'.re < P.baseModulus - P.thickRadius / 2 := ho.mem_nhds ⟨h1, h2⟩
  have hWd : DifferentiableAt ℝ (P.twistedCoordinate l' 1) x := ((contDiff_twistedCoordinate hS hl).differentiable (by simp)) x
  have hBd : DifferentiableAt ℝ (twistAngleTerm P) x := ((contDiff_twistAngleTerm hS).differentiable (by simp)) x
  have e16 : (100 : ℝ) ≤ Real.exp 16 := by
    have h5 : (5 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp 4]
    have e : Real.exp 16 = Real.exp 4 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e]; have := pow_le_pow_left₀ (by norm_num) h5 4; norm_num at this; linarith
  have hexp : ∀ s : ℝ, P.thickRadius / 2 ≤ s → 100 ≤ Real.exp s := fun s hs =>
    e16.trans (Real.exp_le_exp.mpr (by linarith))
  have hexp' : ∀ s : ℝ, s ≤ -(P.thickRadius / 2) → Real.exp s ≤ 1 / 100 := fun s hs => by
    have := hexp (-s) (by linarith); rw [Real.exp_neg] at this
    have hp := Real.exp_pos s
    rw [le_div_iff₀ (by norm_num)]; rw [le_inv_comm₀ (by norm_num) hp] at this; linarith
  have W0x := twistedCoordinate_on_neck hS hl h1.le h2.le
  rcases le_or_gt x.re (P.baseModulus / 2) with hx | hx
  · have hE : P.fibreFactorHorizontalDeck l' 0 =ᶠ[𝓝 x] fun y => -1 * exp (-(P.twistedCoordinate l' 1 y) + -twistAngleTerm P y) := by
      filter_upwards [hn] with y hy
      have W := twistedCoordinate_on_neck hS hl hy.1.le hy.2.le
      exact fibreFactorHorizontalDeck_zero_eq P l' y (by linarith [W.2.1]) (by rw [Complex.norm_exp]; exact hexp _ W.2.1)
    have hA := hS.phaseFormProperties.latticePhaseForm_eq_logDerivative_horizontalDeck l' 0 (by linarith) x (by simp; rw [abs_of_pos (by linarith)]; linarith)
      (by
        simp only [Int.cast_zero, zero_mul, sub_zero]
        intro e; have hn := congrArg norm e; rw [Complex.norm_exp, norm_one] at hn
        linarith [hexp _ W0x.2.1])
      (by
        simp only [Int.cast_zero, zero_mul, sub_zero]
        have := one_le_norm_localCoordAtOne (w := exp (P.twistedCoordinate l' 1 x)) (Or.inl (by rw [Complex.norm_exp]; exact hexp _ W0x.2.1))
        have := Real.log_nonneg this
        unfold logNorm; linarith)
    have hf : HasFDerivAt (fun y => -(P.twistedCoordinate l' 1 y) + -twistAngleTerm P y)
        (-fderiv ℝ (P.twistedCoordinate l' 1) x + -fderiv ℝ (twistAngleTerm P) x) x := hWd.hasFDerivAt.neg.add hBd.hasFDerivAt.neg
    rw [hA.2.2, logDerivative_eq_fderiv_of_eventuallyEq_mul_exp (-1) (by norm_num) hE (hWd.neg.add hBd.neg), hf.fderiv]
    simp; abel
  · have hper : ∀ s, P.twists.areaTwist (s - 1) = P.twists.areaTwist s - 1 := fun s => by
      have := P.twists.areaTwist_add_one (s - 1); simp at this; linarith
    have hE : P.fibreFactorHorizontalDeck l' 1 =ᶠ[𝓝 x] fun y => 1 * exp (-twistAngleTerm P y + ↑π * I) := by
      filter_upwards [hn] with y hy
      have W := twistedCoordinate_on_neck hS hl hy.1.le hy.2.le
      rw [fibreFactorHorizontalDeck_one_eq P l' y (by linarith) (by simp; linarith [W.2.2])
        (by rw [Complex.norm_exp]; exact hexp' _ (by simp; linarith [W.2.2])), hper]
      congr 2; simp [twistAngleTerm]; ring
    have hA := hS.phaseFormProperties.latticePhaseForm_eq_logDerivative_horizontalDeck l' 1 (by linarith) x (by simp; rw [abs_lt]; constructor <;> linarith)
      (by
        simp only [Int.cast_one, one_mul]
        intro e; have hn := congrArg norm e; rw [Complex.norm_exp, norm_one] at hn
        have := hexp' ((P.twistedCoordinate l' 1 x - l').re) (by simp; linarith [W0x.2.2]); linarith)
      (by
        simp only [Int.cast_one, one_mul]
        have := one_le_norm_localCoordAtOne (w := exp (P.twistedCoordinate l' 1 x - l')) (Or.inr (by
          rw [Complex.norm_exp]; exact hexp' _ (by simp; linarith [W0x.2.2])))
        have := Real.log_nonneg this
        unfold logNorm; linarith)
    have hf : HasFDerivAt (fun y => -twistAngleTerm P y + ↑π * I) (-fderiv ℝ (twistAngleTerm P) x) x :=
      hBd.hasFDerivAt.neg.add_const _
    rw [hA.2.2, logDerivative_eq_fderiv_of_eventuallyEq_mul_exp 1 one_ne_zero hE (hBd.neg.add_const _), hf.fderiv]
    simp; abel

end
end MonopoleEquations.NeckCollarCharts
