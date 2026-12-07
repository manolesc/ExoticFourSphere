import MonopoleEquations.QuasiCharts.OrientedOrthogonalCriterion
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations
namespace FillingChartTransition
open TubeModelGeometry

def logRatio (U0 : ℂ) (y' : RealFourSpace) : ℂ := Complex.log (evenCoordsToComplex y' / U0)

def sqrtRatioPhase (U0 : ℂ) (y' : RealFourSpace) : ℂ :=
  Complex.exp ((((logRatio U0 y').re / 2 : ℝ) : ℂ) + ((3 / 2 * (logRatio U0 y').im : ℝ) : ℂ) * Complex.I)

def logChartToAdaptedChart (k : ℤ) (U0 z0 : ℂ) (x y : RealFourSpace) (y' : RealFourSpace) : RealFourSpace := WithLp.toLp 2
  ![(z0 * sqrtRatioPhase U0 y').re, x 1 + (y' 1 - y 1) + k * (logRatio U0 y').im, (z0 * sqrtRatioPhase U0 y').im, x 3 + (y' 3 - y 3)]

def explicitNeighborhood (U0 : ℂ) : Set RealFourSpace := {y' | ‖evenCoordsToComplex y' / U0 - 1‖ < 1 / 2 ∧ ‖evenCoordsToComplex y'‖ < 1 / 16}

theorem evenCoordsToComplex_logChartToAdaptedChart (k : ℤ) (U0 z0 : ℂ) (x y y' : RealFourSpace) : evenCoordsToComplex (logChartToAdaptedChart k U0 z0 x y y') = z0 * sqrtRatioPhase U0 y' := by
  apply Complex.ext <;> rfl

theorem exp_arg_mul_I_eq_div_norm {z : ℂ} (hz : z ≠ 0) : Complex.exp (↑(Complex.arg z) * Complex.I) = z / (‖z‖ : ℂ) := by
  have h := Complex.norm_mul_exp_arg_mul_I z
  have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
  rw [eq_div_iff hn, mul_comm]; exact h

theorem coe_phase_eq_div_norm {z : ℂ} (hz : z ≠ 0) : (phase z : ℂ) = z / (‖z‖ : ℂ) := by
  rw [phase, Circle.coe_exp]; exact exp_arg_mul_I_eq_div_norm hz

theorem sqrtRatioPhase_sq {U0 : ℂ} {y' : RealFourSpace} (hq : evenCoordsToComplex y' / U0 ≠ 0) :
    sqrtRatioPhase U0 y' ^ 2 = (‖evenCoordsToComplex y' / U0‖ : ℂ) * (evenCoordsToComplex y' / U0 / (‖evenCoordsToComplex y' / U0‖ : ℂ)) ^ 3 := by
  have hn : (‖evenCoordsToComplex y' / U0‖ : ℂ) = Complex.exp ↑((logRatio U0 y').re) := by
    rw [← Complex.ofReal_exp, logRatio, Complex.log_re, Real.exp_log (norm_pos_iff.2 hq)]
  rw [sqrtRatioPhase, ← exp_arg_mul_I_eq_div_norm hq, hn, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1; rw [logRatio, Complex.log_im]; push_cast; ring

theorem norm_sqrtRatioPhase_sq {U0 : ℂ} {y' : RealFourSpace} (hq : evenCoordsToComplex y' / U0 ≠ 0) : ‖sqrtRatioPhase U0 y'‖ ^ 2 = ‖evenCoordsToComplex y' / U0‖ := by
  rw [sqrtRatioPhase, Complex.norm_exp]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
  rw [sq, ← Real.exp_add, add_halves, logRatio, Complex.log_re, Real.exp_log (norm_pos_iff.2 hq)]

theorem exp_three_mul_mul_I (t : ℂ) : Complex.exp (3 * t * Complex.I) = Complex.exp (t * Complex.I) ^ 3 := by
  rw [← Complex.exp_nat_mul]; push_cast; ring_nf

theorem fillingGluingMap_eq_branchedCoverMap_logChart (k : ℤ) (hk : k = 1 ∨ k = -1) (x y y' : RealFourSpace) (hy0 : evenCoordsToComplex y ≠ 0) (hq : evenCoordsToComplex y' ≠ 0)
    (h : fillingGluingMap (gluingMatrix k) (fillingChartMap k y) = branchedCoverMap x) :
    fillingGluingMap (gluingMatrix k) (fillingChartMap k y') = branchedCoverMap (logChartToAdaptedChart k (evenCoordsToComplex y) (evenCoordsToComplex x) x y y') := by
  rcases hk with rfl | rfl
  · simp only [fillingGluingMap, fillingChartMap, branchedCoverMap, adaptedChartMap, gluingMatrix, Prod.mk.injEq] at h ⊢
    simp at h ⊢
    have hr : (4 * (invTubeRadius : ℂ) ^ 2) ≠ 0 := by norm_num [invTubeRadius]
    generalize (4 * (invTubeRadius : ℂ) ^ 2) = R at h hr ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have hA : (‖evenCoordsToComplex y‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hy0
    have hB : (‖evenCoordsToComplex y'‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hq
    have hR : (‖R‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hr
    have hE1 : Complex.exp (↑(y 1) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    have hE1' : Complex.exp (↑(y' 1) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    have hv : evenCoordsToComplex y * Complex.exp (↑(y 1) * Complex.I) / R ≠ 0 :=
      div_ne_zero (mul_ne_zero hy0 hE1) hr
    have hv' : evenCoordsToComplex y' * Complex.exp (↑(y' 1) * Complex.I) / R ≠ 0 :=
      div_ne_zero (mul_ne_zero hq hE1') hr
    have h2' := congrArg (fun c : Circle => (c : ℂ)) h2
    simp only [coe_phase_eq_div_norm hv, Circle.coe_exp] at h2'
    rw [coe_phase_eq_div_norm hv] at h3
    have hq0 : evenCoordsToComplex y' / evenCoordsToComplex y ≠ 0 := div_ne_zero hq hy0
    have hm := sqrtRatioPhase_sq hq0
    have hpz : evenCoordsToComplex (logChartToAdaptedChart 1 (evenCoordsToComplex y) (evenCoordsToComplex x) x y y') = evenCoordsToComplex x * sqrtRatioPhase (evenCoordsToComplex y) y' := evenCoordsToComplex_logChartToAdaptedChart _ _ _ _ _ _
    have hph1 : (logChartToAdaptedChart 1 (evenCoordsToComplex y) (evenCoordsToComplex x) x y y') 1 = x 1 + (y' 1 - y 1) + (Complex.arg (evenCoordsToComplex y' / evenCoordsToComplex y)) := by
      simp [logChartToAdaptedChart, logRatio, Complex.log_im]
    have hph3 : (logChartToAdaptedChart 1 (evenCoordsToComplex y) (evenCoordsToComplex x) x y y') 3 = x 3 + (y' 3 - y 3) := rfl
    have hea := exp_arg_mul_I_eq_div_norm hq0
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hph3, show x 3 + (y' 3 - y 3) = y' 3 + (x 3 - y 3) by ring, Circle.exp_add, Circle.exp_sub, ← h1,
        div_self', mul_one]
    · apply Circle.ext
      rw [coe_phase_eq_div_norm hv', Circle.coe_exp, hph1]
      push_cast
      rw [add_mul, add_mul, sub_mul, Complex.exp_add, Complex.exp_add, Complex.exp_sub, ← h2', hea]
      simp only [norm_div, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
      push_cast
      field_simp
    · rw [hpz, coe_phase_eq_div_norm hv', show (evenCoordsToComplex x * sqrtRatioPhase (evenCoordsToComplex y) y' / ↑invTubeRadius) ^ 2 = (evenCoordsToComplex x / ↑invTubeRadius) ^ 2 * sqrtRatioPhase (evenCoordsToComplex y) y' ^ 2 by ring,
        ← h3, hm, exp_three_mul_mul_I, exp_three_mul_mul_I]
      simp only [norm_div, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
      push_cast
      field_simp
  · simp only [fillingGluingMap, fillingChartMap, branchedCoverMap, adaptedChartMap, gluingMatrix, Prod.mk.injEq] at h ⊢
    simp at h ⊢
    simp only [Complex.exp_neg, norm_inv, Complex.norm_exp_ofReal_mul_I, inv_one, mul_one] at h ⊢
    have hr : (4 * (invTubeRadius : ℂ) ^ 2) ≠ 0 := by norm_num [invTubeRadius]
    generalize (4 * (invTubeRadius : ℂ) ^ 2) = R at h hr ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have hA : (‖evenCoordsToComplex y‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hy0
    have hB : (‖evenCoordsToComplex y'‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hq
    have hR : (‖R‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hr
    have hE1 : Complex.exp (↑(y 1) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    have hE1' : Complex.exp (↑(y' 1) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    have hv : evenCoordsToComplex y * (Complex.exp (↑(y 1) * Complex.I))⁻¹ / R ≠ 0 :=
      div_ne_zero (mul_ne_zero hy0 (inv_ne_zero hE1)) hr
    have hv' : evenCoordsToComplex y' * (Complex.exp (↑(y' 1) * Complex.I))⁻¹ / R ≠ 0 :=
      div_ne_zero (mul_ne_zero hq (inv_ne_zero hE1')) hr
    have h2' := congrArg (fun c : Circle => (c : ℂ)) h2
    simp only [Circle.coe_inv, coe_phase_eq_div_norm hv, Circle.coe_exp] at h2'
    rw [coe_phase_eq_div_norm hv] at h3
    have hq0 : evenCoordsToComplex y' / evenCoordsToComplex y ≠ 0 := div_ne_zero hq hy0
    have hm := sqrtRatioPhase_sq hq0
    have hpz : evenCoordsToComplex (logChartToAdaptedChart (-1) (evenCoordsToComplex y) (evenCoordsToComplex x) x y y') = evenCoordsToComplex x * sqrtRatioPhase (evenCoordsToComplex y) y' := evenCoordsToComplex_logChartToAdaptedChart _ _ _ _ _ _
    have hph1 : (logChartToAdaptedChart (-1) (evenCoordsToComplex y) (evenCoordsToComplex x) x y y') 1 = x 1 + (y' 1 - y 1) - (Complex.arg (evenCoordsToComplex y' / evenCoordsToComplex y)) := by
      simp [logChartToAdaptedChart, logRatio, Complex.log_im]; ring
    have hph3 : (logChartToAdaptedChart (-1) (evenCoordsToComplex y) (evenCoordsToComplex x) x y y') 3 = x 3 + (y' 3 - y 3) := rfl
    have hea := exp_arg_mul_I_eq_div_norm hq0
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hph3, show x 3 + (y' 3 - y 3) = y' 3 + (x 3 - y 3) by ring, Circle.exp_add, Circle.exp_sub, ← h1,
        div_self', mul_one]
    · apply Circle.ext
      rw [Circle.coe_inv, coe_phase_eq_div_norm hv', Circle.coe_exp, hph1]
      push_cast
      rw [sub_mul, add_mul, sub_mul, Complex.exp_sub, Complex.exp_add, Complex.exp_sub, ← h2', hea]
      simp only [norm_div, norm_mul, norm_inv, Complex.norm_exp_ofReal_mul_I, mul_one, inv_one]
      push_cast
      field_simp
    · rw [hpz, coe_phase_eq_div_norm hv', show (evenCoordsToComplex x * sqrtRatioPhase (evenCoordsToComplex y) y' / ↑invTubeRadius) ^ 2 = (evenCoordsToComplex x / ↑invTubeRadius) ^ 2 * sqrtRatioPhase (evenCoordsToComplex y) y' ^ 2 by ring,
        ← h3, hm, exp_three_mul_mul_I, exp_three_mul_mul_I]
      simp only [norm_div, norm_mul, norm_inv, Complex.norm_exp_ofReal_mul_I, mul_one, inv_one]
      push_cast
      field_simp

end FillingChartTransition
end MonopoleEquations
