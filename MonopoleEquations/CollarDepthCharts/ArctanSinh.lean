import MonopoleEquations.CollarDepthCharts.DepthAndGeometricChartDefs
open scoped ContDiff Topology Real
open Set Filter
noncomputable section
namespace MonopoleEquations.SmoothBumpPrimitive
open MonopoleEquations.BubbleGluing

lemma hasDerivAt_arctanSinh (h : ℝ) :
    HasDerivAt TubeModelGeometry.arctanSinh (1 / (1 + Real.sinh h ^ 2) * Real.cosh h) h :=
  (Real.hasDerivAt_sinh h).arctan

lemma one_div_one_add_sinh_sq_mul_cosh_pos (h : ℝ) : 0 < 1 / (1 + Real.sinh h ^ 2) * Real.cosh h := by
  have := Real.cosh_pos h
  positivity

lemma one_div_one_add_sinh_sq_mul_cosh_le_one (h : ℝ) : 1 / (1 + Real.sinh h ^ 2) * Real.cosh h ≤ 1 := by
  rw [one_div_mul_eq_div, div_le_one (by positivity)]
  have h1 := Real.one_le_cosh h
  have h2 := Real.cosh_sq h
  nlinarith

lemma contDiff_arctanSinh : ContDiff ℝ ∞ TubeModelGeometry.arctanSinh := by
  unfold TubeModelGeometry.arctanSinh
  exact Real.contDiff_arctan.comp Real.contDiff_sinh

lemma arctanSinh_neg (h : ℝ) : TubeModelGeometry.arctanSinh (-h) = -TubeModelGeometry.arctanSinh h := by
  simp [TubeModelGeometry.arctanSinh, Real.sinh_neg, Real.arctan_neg]

lemma arctanSinh_strictMono : StrictMono TubeModelGeometry.arctanSinh := Real.arctan_strictMono.comp Real.sinh_strictMono

lemma arctanSinh_le_self {x : ℝ} (hx : 0 ≤ x) : TubeModelGeometry.arctanSinh x ≤ x := by
  have hm : Monotone fun y => y - TubeModelGeometry.arctanSinh y := by
    refine monotone_of_deriv_nonneg (fun y => (differentiableAt_id.sub (hasDerivAt_arctanSinh y).differentiableAt))
      fun y => ?_
    have hd : HasDerivAt (fun y => y - TubeModelGeometry.arctanSinh y) (1 - 1 / (1 + Real.sinh y ^ 2) * Real.cosh y) y :=
      (hasDerivAt_id' y).sub (hasDerivAt_arctanSinh y)
    rw [hd.deriv]
    linarith [one_div_one_add_sinh_sq_mul_cosh_le_one y]
  have := hm hx
  simp only [TubeModelGeometry.arctanSinh, Real.sinh_zero, Real.arctan_zero, sub_zero] at this
  simp only [TubeModelGeometry.arctanSinh]; linarith

lemma abs_arctanSinh_le_abs (x : ℝ) : |TubeModelGeometry.arctanSinh x| ≤ |x| := by
  rcases le_total 0 x with hx | hx
  · have : 0 ≤ TubeModelGeometry.arctanSinh x := by
      have := arctanSinh_strictMono.monotone hx
      simpa [TubeModelGeometry.arctanSinh] using this
    rw [abs_of_nonneg this, abs_of_nonneg hx]; exact arctanSinh_le_self hx
  · have h1 := arctanSinh_le_self (neg_nonneg.2 hx)
    have : TubeModelGeometry.arctanSinh x ≤ 0 := by
      have := arctanSinh_strictMono.monotone hx
      simpa [TubeModelGeometry.arctanSinh] using this
    rw [arctanSinh_neg] at h1
    rw [abs_of_nonpos this, abs_of_nonpos hx]; exact h1

lemma exp_eleven_lt : Real.exp 11 < 59875 := by
  have h : Real.exp 11 = Real.exp 1 ^ 11 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h]
  calc Real.exp 1 ^ 11 < (2.7182818286 : ℝ) ^ 11 :=
        pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)
    _ < 59875 := by norm_num

lemma sinh_eleven_lt : Real.sinh 11 < 29938 := by
  rw [Real.sinh_eq]
  have := exp_eleven_lt
  have := Real.exp_pos (-11)
  linarith

lemma arctanSinh_eleven_le : TubeModelGeometry.arctanSinh 11 ≤ π / 2 - π / 10 ^ 5 := by
  set z : ℝ := 1 / 29938 with hz
  have hz0 : 0 < z := by norm_num [hz]
  have h1 : TubeModelGeometry.arctanSinh 11 ≤ Real.arctan 29938 := Real.arctan_le_arctan_iff.2 sinh_eleven_lt.le
  have h2 : Real.arctan 29938 = π / 2 - Real.arctan z := by
    rw [hz, one_div, Real.arctan_inv_of_pos (by norm_num)]; ring
  have h3 : z / Real.sqrt (1 + z ^ 2) ≤ Real.arctan z := by
    rw [← Real.sin_arctan]; exact Real.sin_le (Real.arctan_nonneg.2 hz0.le)
  have h4 : Real.sqrt (1 + z ^ 2) ≤ 1 + z ^ 2 :=
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq_nonneg z]⟩
  have h5 : z / (1 + z ^ 2) ≤ z / Real.sqrt (1 + z ^ 2) :=
    div_le_div_of_nonneg_left hz0.le (Real.sqrt_pos.2 (by positivity)) h4
  have h6 : π / 10 ^ 5 ≤ z / (1 + z ^ 2) := by
    rw [le_div_iff₀ (by positivity), hz]
    have := Real.pi_lt_d2
    norm_num
    nlinarith
  linarith

lemma abs_arctanSinh_le_of_abs_le_eleven {h : ℝ} (hh : |h| ≤ 11) : |TubeModelGeometry.arctanSinh h| ≤ π / 2 - π / 10 ^ 5 := by
  rw [abs_le] at hh ⊢
  constructor
  · have := arctanSinh_strictMono.monotone (show -h ≤ 11 by linarith)
    rw [arctanSinh_neg] at this; linarith [arctanSinh_eleven_le]
  · exact (arctanSinh_strictMono.monotone hh.2).trans arctanSinh_eleven_le

lemma arctanSinh_le_of_lt_eleven {h : ℝ} (hh : h < 11) : TubeModelGeometry.arctanSinh h ≤ π / 2 - π / 10 ^ 5 :=
  (arctanSinh_strictMono.monotone hh.le).trans arctanSinh_eleven_le

end MonopoleEquations.SmoothBumpPrimitive
