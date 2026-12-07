import MonopoleEquations.RadialAndCylinderGauges.DbarEstimatesAndGauges
open scoped RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace WeightedDbarEstimate
open PlanarFieldEquations

def sqDist (w z : ℂ) : ℝ := (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2

def expNegSqDistWeight (lam : ℝ) (w z : ℂ) : ℝ := Real.exp (-lam * sqDist w z)

theorem sqDist_eq_dist_sq (w z : ℂ) : sqDist w z = dist z w ^ 2 := by
  rw [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply, sqDist]
  simp only [Complex.sub_re, Complex.sub_im]
  ring

theorem hasFDerivAt_sqDist (w z : ℂ) : HasFDerivAt (sqDist w)
    ((2 * (z.re - w.re)) • Complex.reCLM + (2 * (z.im - w.im)) • Complex.imCLM) z := by
  have h1 := (Complex.reCLM.hasFDerivAt (x := z)).sub_const w.re
  have h2 := (Complex.imCLM.hasFDerivAt (x := z)).sub_const w.im
  have := (h1.mul h1).add (h2.mul h2)
  have e : sqDist w = ((fun x => Complex.reCLM x - w.re) * fun x => Complex.reCLM x - w.re) +
      ((fun x => Complex.imCLM x - w.im) * fun x => Complex.imCLM x - w.im) := by
    funext x; simp [sqDist, sq]
  rw [e]
  refine this.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp; ring

theorem hasFDerivAt_expNegSqDistWeight (lam : ℝ) (w z : ℂ) : HasFDerivAt (expNegSqDistWeight lam w)
    (expNegSqDistWeight lam w z • ((-lam) • ((2 * (z.re - w.re)) • Complex.reCLM + (2 * (z.im - w.im)) • Complex.imCLM))) z := by
  exact ((hasFDerivAt_sqDist w z).const_mul (-lam)).exp

theorem derivAlongReal_eq_of_hasFDerivAt {F : ℂ → ℝ} {L : ℂ → ℂ →L[ℝ] ℝ} (h : ∀ z, HasFDerivAt F (L z) z) :
    derivAlongReal F = fun z => L z 1 := by
  funext z; rw [derivAlongReal, (h z).fderiv]

theorem derivAlongImag_eq_of_hasFDerivAt {F : ℂ → ℝ} {L : ℂ → ℂ →L[ℝ] ℝ} (h : ∀ z, HasFDerivAt F (L z) z) :
    derivAlongImag F = fun z => L z Complex.I := by
  funext z; rw [derivAlongImag, (h z).fderiv]

theorem derivAlongReal_expNegSqDistWeight (lam : ℝ) (w : ℂ) : derivAlongReal (expNegSqDistWeight lam w) = fun z => -2 * lam * (z.re - w.re) * expNegSqDistWeight lam w z := by
  rw [derivAlongReal_eq_of_hasFDerivAt (hasFDerivAt_expNegSqDistWeight lam w)]
  funext z; simp; ring

theorem derivAlongImag_expNegSqDistWeight (lam : ℝ) (w : ℂ) : derivAlongImag (expNegSqDistWeight lam w) = fun z => -2 * lam * (z.im - w.im) * expNegSqDistWeight lam w z := by
  rw [derivAlongImag_eq_of_hasFDerivAt (hasFDerivAt_expNegSqDistWeight lam w)]
  funext z; simp; ring

theorem sumSecondDerivs_expNegSqDistWeight_eq (lam : ℝ) (w z : ℂ) : derivAlongReal (derivAlongReal (expNegSqDistWeight lam w)) z + derivAlongImag (derivAlongImag (expNegSqDistWeight lam w)) z =
    4 * lam * expNegSqDistWeight lam w z * (lam * sqDist w z - 1) := by
  have hr : ∀ x, HasFDerivAt (fun z : ℂ => -2 * lam * (z.re - w.re) * expNegSqDistWeight lam w z)
      ((-2 * lam * (x.re - w.re)) • (expNegSqDistWeight lam w x • ((-lam) • ((2 * (x.re - w.re)) • Complex.reCLM +
        (2 * (x.im - w.im)) • Complex.imCLM))) + expNegSqDistWeight lam w x • ((-2 * lam) • Complex.reCLM)) x := by
    intro x
    have h1 := ((Complex.reCLM.hasFDerivAt (x := x)).sub_const w.re).const_mul (-2 * lam)
    have := h1.mul (hasFDerivAt_expNegSqDistWeight lam w x)
    refine this.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp
  have hi : ∀ x, HasFDerivAt (fun z : ℂ => -2 * lam * (z.im - w.im) * expNegSqDistWeight lam w z)
      ((-2 * lam * (x.im - w.im)) • (expNegSqDistWeight lam w x • ((-lam) • ((2 * (x.re - w.re)) • Complex.reCLM +
        (2 * (x.im - w.im)) • Complex.imCLM))) + expNegSqDistWeight lam w x • ((-2 * lam) • Complex.imCLM)) x := by
    intro x
    have h1 := ((Complex.imCLM.hasFDerivAt (x := x)).sub_const w.im).const_mul (-2 * lam)
    have := h1.mul (hasFDerivAt_expNegSqDistWeight lam w x)
    refine this.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp
  rw [derivAlongReal_expNegSqDistWeight, derivAlongImag_expNegSqDistWeight, derivAlongReal_eq_of_hasFDerivAt hr, derivAlongImag_eq_of_hasFDerivAt hi]
  simp [sqDist]; ring

theorem contDiff_expNegSqDistWeight (lam : ℝ) (w : ℂ) : ContDiff ℝ ∞ (expNegSqDistWeight lam w) := by
  have h1 : ContDiff ℝ ∞ (fun z : ℂ => z.re - w.re) := Complex.reCLM.contDiff.sub contDiff_const
  have h2 : ContDiff ℝ ∞ (fun z : ℂ => z.im - w.im) := Complex.imCLM.contDiff.sub contDiff_const
  exact Real.contDiff_exp.comp (contDiff_const.mul ((h1.pow 2).add (h2.pow 2)))

theorem expNegSqDistWeight_pos (lam : ℝ) (w z : ℂ) : 0 < expNegSqDistWeight lam w z := Real.exp_pos _

theorem expNegSqDistWeight_le_of_le_dist (lam r : ℝ) (w z : ℂ) (hl : 0 ≤ lam) (hr : 0 ≤ r) (h : r ≤ dist z w) :
    expNegSqDistWeight lam w z ≤ Real.exp (-lam * r ^ 2) := by
  rw [expNegSqDistWeight, sqDist_eq_dist_sq]
  apply Real.exp_le_exp.2
  have := pow_le_pow_left₀ hr h 2
  nlinarith

theorem le_expNegSqDistWeight_of_dist_le (lam r : ℝ) (w z : ℂ) (hl : 0 ≤ lam) (h : dist z w ≤ r) :
    Real.exp (-lam * r ^ 2) ≤ expNegSqDistWeight lam w z := by
  rw [expNegSqDistWeight, sqDist_eq_dist_sq]
  apply Real.exp_le_exp.2
  have := pow_le_pow_left₀ dist_nonneg h 2
  nlinarith

theorem le_sumSecondDerivs_expNegSqDistWeight_of_mem_annulus (a R : ℝ) (w z : ℂ) (ha : 0 < a) (h1 : a ≤ dist z w) (h2 : dist z w ≤ R) :
    4 * (2 / a ^ 2) * Real.exp (-(2 / a ^ 2) * R ^ 2) ≤
      derivAlongReal (derivAlongReal (expNegSqDistWeight (2 / a ^ 2) w)) z + derivAlongImag (derivAlongImag (expNegSqDistWeight (2 / a ^ 2) w)) z := by
  rw [sumSecondDerivs_expNegSqDistWeight_eq]
  have hl : 0 < 2 / a ^ 2 := by positivity
  have hw := le_expNegSqDistWeight_of_dist_le (2 / a ^ 2) R w z hl.le h2
  have hq : 1 ≤ 2 / a ^ 2 * sqDist w z - 1 := by
    rw [sqDist_eq_dist_sq]
    have := pow_le_pow_left₀ ha.le h1 2
    rw [div_mul_eq_mul_div, le_sub_iff_add_le, le_div_iff₀ (by positivity)]
    nlinarith
  have h4 : 0 < 4 * (2 / a ^ 2) := by positivity
  calc 4 * (2 / a ^ 2) * Real.exp (-(2 / a ^ 2) * R ^ 2) ≤ 4 * (2 / a ^ 2) * expNegSqDistWeight (2 / a ^ 2) w z :=
        by gcongr
    _ = 4 * (2 / a ^ 2) * expNegSqDistWeight (2 / a ^ 2) w z * 1 := by ring
    _ ≤ _ := by gcongr; exact mul_nonneg h4.le (expNegSqDistWeight_pos _ _ _).le

end WeightedDbarEstimate
end MonopoleEquations
