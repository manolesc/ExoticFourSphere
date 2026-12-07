import MonopoleEquations.AreaEstimates.ModulusChange
open scoped ContDiff Topology Real ComplexConjugate
open Set Metric Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.NeckGluingCoordinates
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

theorem smoothRamp_of_nonpos {a s : ℝ} (ha : 0 < a) (hs : s ≤ 0) : smoothRamp a s = 0 := by
  simp only [smoothRamp, smoothStep, Real.smoothTransition.zero_of_nonpos (by linarith : s - a ≤ 0), mul_zero]

theorem smoothRamp_neg_add_smoothRamp {a : ℝ} (ha : 0 < a) (y : ℝ) : smoothRamp a (-y) + smoothRamp a y = smoothRamp a |y| := by
  rcases le_total 0 y with hy | hy
  · rw [smoothRamp_of_nonpos ha (by linarith), abs_of_nonneg hy, zero_add]
  · rw [smoothRamp_of_nonpos ha hy, abs_of_nonpos hy, add_zero]

theorem smoothRamp_le_self {a s : ℝ} (hs : 0 ≤ s) : smoothRamp a s ≤ s := by
  unfold smoothRamp; have := Real.smoothTransition.le_one (s - a)
  nlinarith [Real.smoothTransition.nonneg (s - a)]

theorem smoothRamp_eq_self {a s : ℝ} (hs : a + 1 ≤ s) : smoothRamp a s = s := by
  simp only [smoothRamp, smoothStep, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ s - a), mul_one]

theorem smoothRamp_lt_iff {a s M : ℝ} (hs : 0 ≤ s) (hM : a + 1 ≤ M) : smoothRamp a s < M ↔ s < M := by
  constructor
  · intro h; by_contra h'; rw [not_lt] at h'; rw [smoothRamp_eq_self (by linarith)] at h; linarith
  · intro h; exact lt_of_le_of_lt (smoothRamp_le_self hs) h

theorem smoothRamp_le_iff {a s M : ℝ} (hs : 0 ≤ s) (hM : a + 1 < M) : smoothRamp a s ≤ M ↔ s ≤ M := by
  constructor
  · intro h; by_contra h'; rw [not_le] at h'; rw [smoothRamp_eq_self (by linarith)] at h; linarith
  · intro h; exact le_trans (smoothRamp_le_self hs) h

theorem triangularEndDepthSum_horizontalNeg (c : ConstantChoice) (w : ℂ) : c.triangularEndDepthSum .horizontalNeg w = smoothRamp c.initialDepth (-2 * logNorm w) + smoothRamp c.initialDepth (2 * logNorm w) := by
  simp [ConstantChoice.triangularEndDepthSum, ConstantChoice.neighbourDepth, cornerInTriangle, endDepth, isVertical, Fin.sum_univ_three]

theorem logNorm_conj (v : ℂ) : logNorm (conj v) = logNorm v := by simp [logNorm]

theorem cuspDepth_of_norm_latticeReduce_lt (c : ConstantChoice) (hs : 0 < c.initialDepth) (l : ℝ) (z : ℂ) (hz : ‖latticeReduce l z‖ < 1 / 2) :
    cuspDepth c l z = smoothRamp c.initialDepth (2 * |logNorm (twistCoordOfLog l (latticeReduce l z))|) := by
  simp only [cuspDepth, hz, if_true, triangularEndDepthSum_horizontalNeg, logNorm_conj]
  rw [show -2 * logNorm (twistCoordOfLog l (latticeReduce l z)) = -(2 * logNorm (twistCoordOfLog l (latticeReduce l z))) by ring, smoothRamp_neg_add_smoothRamp hs, abs_mul,
    abs_two]

theorem cuspDepth_eq_zero_of_half_le_norm_latticeReduce (c : ConstantChoice) (l : ℝ) (z : ℂ) (hz : 1 / 2 ≤ ‖latticeReduce l z‖) : cuspDepth c l z = 0 := by
  simp only [cuspDepth, not_lt.2 hz, if_false]

theorem horizontalNegBaseCoord_eq_conj_twistCoordinate (g : GluingData) (ζ : ℂ) : g.horizontalNegBaseCoord ζ = conj (twistCoordinate (Real.exp (2 * g.depth) * ζ)) := by
  have hq : ((g.expNegDepth : ℂ)) ^ 2 * (Real.exp (2 * g.depth) : ℂ) = 1 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, GluingData.expNegDepth, sq, ← Real.exp_add, ← Real.exp_add,
      show -g.depth + -g.depth + 2 * g.depth = 0 by ring, Real.exp_zero, Complex.ofReal_one]
  have hE : (Real.exp (2 * g.depth) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  simp only [GluingData.horizontalNegBaseCoord, twistCoordinate, map_div₀, map_sub, map_add, map_mul, Complex.conj_ofReal, map_ofNat, map_one]
  rw [show 2 * ((Real.exp (2 * g.depth) : ℂ) * conj ζ) - 1 = (Real.exp (2 * g.depth) : ℂ) * (2 * conj ζ - (g.expNegDepth : ℂ) ^ 2)
    by linear_combination hq,
    show 2 * ((Real.exp (2 * g.depth) : ℂ) * conj ζ) + 1 = (Real.exp (2 * g.depth) : ℂ) * (2 * conj ζ + (g.expNegDepth : ℂ) ^ 2)
    by linear_combination -hq, mul_div_mul_left _ _ hE]

theorem horizontalNegBaseCoord_localCoordAtOne_exp (g : GluingData) (w : ℂ) : g.horizontalNegBaseCoord (localCoordAtOne (exp w)) = conj (twistCoordOfLog g.depth w) := by
  rw [horizontalNegBaseCoord_eq_conj_twistCoordinate]; rfl

theorem forall_latticePoint_iff_latticeReduce [Fact TwoArtanhHalfProperties] {l : ℝ} (hl : 4 ≤ l) (z : ℂ) (Φ : ℂ → Prop) :
    (∀ j k : ℤ, ‖z - rectangularLatticePoint l j k‖ < 1 → Φ (z - rectangularLatticePoint l j k)) ↔ (‖latticeReduce l z‖ < 1 → Φ (latticeReduce l z)) := by
  have R := ((Fact.out : TwoArtanhHalfProperties).abs_re_le_abs_im_le_reduce l hl z).2.2
  constructor
  · intro H hr; exact H _ _ hr
  · intro H j k hjk
    obtain ⟨hj, hk⟩ := (R j k).2.2.2 (by linarith)
    have : latticeReduce l z = z - rectangularLatticePoint l j k := by simp only [latticeReduce, hj, hk]
    rw [← this] at hjk ⊢; exact H hjk

end MonopoleEquations.NeckGluingCoordinates
