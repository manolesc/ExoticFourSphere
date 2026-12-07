import MonopoleEquations.CuspNeckDensities.LatticeNeck
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.LatticeFibreFactor
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

variable {P : LengthIndependentData}

lemma le_abs_sub_int_mul_of_mem_Icc {a L t : ℝ} (hL : 0 < L) (h1 : a ≤ t) (h2 : t ≤ L - a) (n : ℤ) : a ≤ |t - n * L| := by
  rcases le_or_gt n 0 with hn | hn
  · have : (n : ℝ) ≤ 0 := by exact_mod_cast hn
    have : (n : ℝ) * L ≤ 0 := mul_nonpos_of_nonpos_of_nonneg this hL.le
    exact le_abs.2 (Or.inl (by linarith))
  · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have : L ≤ (n : ℝ) * L := by nlinarith
    exact le_abs.2 (Or.inr (by linarith))

lemma latticeReduce_re (l : ℝ) (z : ℂ) : (latticeReduce l z).re = z.re - realLatticeIndex l z * l := by
  simp [latticeReduce, rectangularLatticePoint]

lemma fibreFactorHorizontalDeck_eq_succ_mul_exp (h : AdmissibilityHypotheses P) {l : ℝ} (hl : P.baseModulus / 2 < l) (i : ℤ) (y : ℂ)
    (h1 : P.baseModulus / 4 ≤ y.re - i * P.baseModulus) (h2 : y.re - i * P.baseModulus ≤ 3 * P.baseModulus / 4) :
    P.fibreFactorHorizontalDeck l i y = P.fibreFactorHorizontalDeck l (i + 1) y * exp (-(P.twistedCoordinate l 1 y - i * l)) ∧
      exp (P.twistedCoordinate l 1 y - ((i + 1 : ℤ) : ℂ) * l) ≠ 1 ∧ exp (P.twistedCoordinate l 1 y - i * l) ≠ 1 := by
  have hl0 := two_thousand_le_baseModulus h
  have hs1 := twenty_le_initialDepth_and_baseModulus_ge h
  have hl10 : 10 < l := by linarith
  have hl010 : 10 < P.baseModulus := by linarith
  have hA : 0 < P.baseModulus := by linarith
  have hA' : 0 < l := by linarith
  set s := y.re - i * P.baseModulus with hs
  set m := min P.baseModulus l with hm
  have hm1 : P.baseModulus / 2 ≤ m := le_min (by linarith) (by linarith)
  have hm2 : m ≤ P.baseModulus := min_le_left _ _
  have hm3 : m ≤ l := min_le_right _ _
  obtain ⟨hr1, hr2⟩ := lineNeckRescale_mem_Icc_of_mem_Icc h hA hA' (x := s) (by linarith) (by linarith)
  set r := lineNeckRescale P.profile P.profileInv P.baseModulus l s with hr
  have hred0 : 1 / 10 ≤ ‖latticeReduce P.baseModulus y‖ := by
    have e : (latticeReduce P.baseModulus y).re = s - ((realLatticeIndex P.baseModulus y - i : ℤ) : ℝ) * P.baseModulus := by
      rw [latticeReduce_re, hs]; push_cast; ring
    have := le_abs_sub_int_mul_of_mem_Icc (a := P.baseModulus / 4) (L := P.baseModulus) (t := s) hA h1 (by linarith) (realLatticeIndex P.baseModulus y - i)
    rw [← e] at this
    have := Complex.abs_re_le_norm (latticeReduce P.baseModulus y)
    linarith
  have hrescale : P.modulusChange P.baseModulus l y = stripNeckRescale P.profile P.profileInv P.baseModulus l y := (h.modulusChangeSpec.eq_stripNeckRescale_of_far P.baseModulus l hl010 hl10 y hred0).1
  have hsh : stripNeckRescale P.profile P.profileInv P.baseModulus l y = ((r + i * l : ℝ) : ℂ) + y.im * I := by
    unfold stripNeckRescale
    have e : y.re = s + i * P.baseModulus := by rw [hs]; ring
    rw [e, periodicNeckRescale_add_int_mul h hA hA' s i, periodicNeckRescale_eq_lineNeckRescale h hA hA' (by linarith) (by linarith)]
  have hW : P.twistedCoordinate l 1 y = ((r + i * l : ℝ) : ℂ) + y.im * I := by
    rw [← hsh, ← hrescale]
    refine (h.coordinateFamilySpec.twistCoordOfLog_twistedCoordinate l 1 hl10 y).2.1 (fun hlt => absurd hlt (not_lt.2 ?_))
    rw [hrescale, hsh]
    have e : (latticeReduce l (((r + i * l : ℝ) : ℂ) + y.im * I)).re =
        r - ((realLatticeIndex l (((r + i * l : ℝ) : ℂ) + y.im * I) - i : ℤ) : ℝ) * l := by
      rw [latticeReduce_re]; simp; ring
    have := le_abs_sub_int_mul_of_mem_Icc (a := m / 4) (L := l) (t := r) hA' hr1 (by linarith)
      (realLatticeIndex l (((r + i * l : ℝ) : ℂ) + y.im * I) - i)
    rw [← e] at this
    have := Complex.abs_re_le_norm (latticeReduce l (((r + i * l : ℝ) : ℂ) + y.im * I))
    linarith
  have e1 : P.twistedCoordinate l 1 y - i * l = (r : ℂ) + y.im * I := by rw [hW]; push_cast; ring
  have e2 : P.twistedCoordinate l 1 y - ((i + 1 : ℤ) : ℂ) * l = ((r - l : ℝ) : ℂ) + y.im * I := by
    rw [hW]; push_cast; ring
  have nw : ‖exp ((r : ℂ) + y.im * I)‖ = Real.exp r := by rw [Complex.norm_exp]; simp
  have nw' : ‖exp (((r - l : ℝ) : ℂ) + y.im * I)‖ = Real.exp (r - l) := by rw [Complex.norm_exp]; simp
  have big : 1000 ≤ Real.exp r := thousand_le_exp_of_le (by linarith)
  have small : Real.exp (r - l) ≤ 1 / 1000 := by
    have a := thousand_le_exp_of_le (x := l - r) (by linarith)
    have b : Real.exp (r - l) * Real.exp (l - r) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (r - l)]
  have ne1 : exp (P.twistedCoordinate l 1 y - ((i + 1 : ℤ) : ℂ) * l) ≠ 1 := by
    rw [e2]; intro e; have := nw'; rw [e, norm_one] at this; linarith
  have ne2 : exp (P.twistedCoordinate l 1 y - i * l) ≠ 1 := by
    rw [e1]; intro e; have := nw; rw [e, norm_one] at this; linarith
  refine ⟨?_, ne1, ne2⟩
  have lg1 : logNorm (exp ((r : ℂ) + y.im * I)) = r := by unfold logNorm; rw [nw, Real.log_exp]
  have lg2 : logNorm (exp (((r - l : ℝ) : ℂ) + y.im * I)) = r - l := by unfold logNorm; rw [nw', Real.log_exp]
  have th1 : smoothRamp P.constants.initialDepth (2 * r) = 2 * r := smoothRamp_eq_self_of_le (by linarith)
  have th2 : smoothRamp P.constants.initialDepth (2 * (r - l)) = 0 := smoothRamp_eq_zero_of_le (by linarith)
  have pp1 : cutoffOneSubAtThreePoints (exp ((r : ℂ) + y.im * I)) = -exp ((r : ℂ) + y.im * I) :=
    MonopoleEquations.CutoffProfile.cutoffOneSub_eq_neg_of_le_norm _ (by rw [nw]; unfold cutoffRadius; norm_num; linarith)
  have pp2 : cutoffOneSubAtThreePoints (exp (((r - l : ℝ) : ℂ) + y.im * I)) = 1 :=
    MonopoleEquations.CutoffProfile.cutoffOneSub_eq_one_of_norm_le _ (exp_ne_zero _) (by rw [nw']; unfold cutoffRadius; linarith)
  have hbe : P.twists.areaTwist (y.re / P.baseModulus - ((i + 1 : ℤ) : ℝ)) = P.twists.areaTwist (y.re / P.baseModulus - i) - 1 := by
    have := P.twists.areaTwist_add_one (y.re / P.baseModulus - ((i + 1 : ℤ) : ℝ))
    rw [show y.re / P.baseModulus - ((i + 1 : ℤ) : ℝ) + 1 = y.re / P.baseModulus - i by push_cast; ring] at this
    linarith
  rw [fibreFactorHorizontalDeck_eq, fibreFactorHorizontalDeck_eq, e1, e2, lg1, lg2, th1, th2, pp1, pp2, hbe, unitVector_one, unitVector_neg]
  set B := P.twists.areaTwist (y.re / P.baseModulus - i)
  set w := exp ((r : ℂ) + y.im * I) with hw
  have hwinv : exp (-((r : ℂ) + y.im * I)) = w⁻¹ := by rw [Complex.exp_neg]
  have hun : unitVector w = w / (Real.exp r : ℂ) := by unfold unitVector; rw [nw]
  have hw0 : w ≠ 0 := exp_ne_zero _
  have hE : (Real.exp r : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos r).ne'
  have hrr : (Real.exp (-(2 * r) / 2) : ℂ) * (Real.exp r : ℂ) = 1 := by
    have : Real.exp (-(2 * r) / 2) * Real.exp r = 1 := by
      rw [← Real.exp_add, show -(2 * r) / 2 + r = 0 by ring, Real.exp_zero]
    exact_mod_cast this
  have hr' : (Real.exp (-r) : ℂ) * (Real.exp r : ℂ) = 1 := by
    have : Real.exp (-r) * Real.exp r = 1 := by rw [← Real.exp_add]; simp
    exact_mod_cast this
  have hpi : exp (-π * ((B - 1 : ℝ) : ℂ) * I) = -exp (-π * (B : ℂ) * I) := by
    rw [show -π * ((B - 1 : ℝ) : ℂ) * I = -π * (B : ℂ) * I + π * I by push_cast; ring, exp_add,
      Complex.exp_pi_mul_I]; ring
  rw [hwinv, hun, hpi]
  simp only [neg_zero, zero_div, Real.exp_zero, Complex.ofReal_one, one_mul, inv_one, mul_one]
  field_simp
  linear_combination (-1 : ℂ) * hr'

end MonopoleEquations.LatticeFibreFactor
