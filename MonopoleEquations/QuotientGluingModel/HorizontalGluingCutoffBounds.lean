import MonopoleEquations.QuotientGluingModel.QuotientModelGluedPairs
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
open scoped ComplexConjugate Real
open Set Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.HorizontalGluingFamily
open MonopoleEquations.BubbleGluing

theorem smoothCutoff_mem_Icc (t : ℝ) : 0 ≤ smoothCutoff t ∧ smoothCutoff t ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem cutoffNearOne_mem_Icc (k : Parameters) (w : ℂ) : 0 ≤ k.cutoffNearOne w ∧ k.cutoffNearOne w ≤ 1 := smoothCutoff_mem_Icc _

theorem norm_cutoffOneSub_le (w : ℂ) : ‖cutoffOneSub w‖ ≤ 1 + ‖w‖ := by
  unfold cutoffOneSub
  obtain ⟨a0, a1⟩ := smoothCutoff_mem_Icc (16 / normSq w)
  obtain ⟨b0, b1⟩ := smoothCutoff_mem_Icc (16 * normSq w)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  nlinarith [norm_nonneg w]

theorem norm_horizontalCoefficient_le (k : Parameters) (w : ℂ) : ‖horizontalCoefficient k w‖ ≤ 1 + 2 * ‖w‖ := by
  unfold horizontalCoefficient
  obtain ⟨c0, c1⟩ := cutoffNearOne_mem_Icc k w
  have h1 : ‖(1 - (k.cutoffNearOne w : ℂ)) * cutoffOneSub w‖ ≤ (1 - k.cutoffNearOne w) * (1 + ‖w‖) := by
    rw [norm_mul, ← ofReal_one, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith)]
    exact mul_le_mul_of_nonneg_left (norm_cutoffOneSub_le w) (by linarith)
  have h2 : ‖(k.cutoffNearOne w : ℂ) * (1 - 2 * w)‖ ≤ k.cutoffNearOne w * (1 + 2 * ‖w‖) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg c0]
    refine mul_le_mul_of_nonneg_left ?_ c0
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_mul, Complex.norm_ofNat]
  refine (norm_add_le _ _).trans ?_
  nlinarith [norm_nonneg w]

theorem norm_horizontalZCoord_le_of_isSmall (k : Parameters) (hs : k.IsSmall (1 / 1000)) (p : ComplexTwoSpace) (hp : p ∈ horizontalTubeDomain k) :
    ‖horizontalZCoord k p‖ ≤ 1 / 100 := by
  obtain ⟨hc0, hc1, -, hE⟩ := hs
  obtain ⟨hν0, hνd, -, -⟩ := hp
  have hdel : tubeRadius k < 1 / 1000 * k.cutoffRadius ^ 4 := hE
  have hc4 : k.cutoffRadius ^ 4 ≤ 1 := by
    have : k.cutoffRadius ≤ 1 := by linarith
    exact pow_le_one₀ hc0.le this
  have hd : tubeRadius k < 1 / 1000 := by nlinarith
  have hM1 : 1 ≤ max 1 ‖p.2‖ := le_max_left _ _
  have hMw : ‖p.2‖ ≤ max 1 ‖p.2‖ := le_max_right _ _
  have hνp : 0 ≤ ‖p.1‖ := norm_nonneg _
  have hνle : ‖p.1‖ ≤ tubeRadius k := by nlinarith
  have hνw : ‖p.1‖ * ‖p.2‖ ≤ tubeRadius k := by nlinarith
  have hB := norm_horizontalCoefficient_le k p.2
  have hνB : ‖p.1 * horizontalCoefficient k p.2‖ ≤ 3 * tubeRadius k := by
    rw [norm_mul]
    have : ‖p.1‖ * ‖horizontalCoefficient k p.2‖ ≤ ‖p.1‖ * (1 + 2 * ‖p.2‖) := mul_le_mul_of_nonneg_left hB hνp
    nlinarith
  have hden : 1 ≤ ‖2 - p.1 * horizontalCoefficient k p.2‖ := by
    have := norm_sub_norm_le (2 : ℂ) (p.1 * horizontalCoefficient k p.2)
    simp only [Complex.norm_ofNat] at this; linarith
  show ‖4 * p.2 * p.1 / (2 - p.1 * horizontalCoefficient k p.2)‖ ≤ 1 / 100
  rw [norm_div, div_le_iff₀ (by linarith), norm_mul, norm_mul, Complex.norm_ofNat]
  nlinarith [norm_nonneg p.2]

theorem norm_one_sub_mul_div_two_sub_one_le (χ : ℝ) (hχ : 0 ≤ χ ∧ χ ≤ 1) (z : ℂ) (hz : ‖z‖ ≤ 1 / 100) :
    ‖(1 - (χ : ℂ) * z / 2) - 1‖ ≤ 1 / 100 := by
  rw [show (1 - (χ : ℂ) * z / 2) - 1 = -((χ : ℂ) * z / 2) by ring, norm_neg, norm_div, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hχ.1, Complex.norm_ofNat]
  nlinarith [norm_nonneg z]

theorem re_mul_pos_of_norm_sub_one_le (F F' : ℂ) (hF : ‖F - 1‖ ≤ 1 / 100) (hF' : ‖F' - 1‖ ≤ 1 / 100) :
    0 < (F * F').re := by
  have h1 := Complex.abs_re_le_norm (F - 1)
  have h2 := Complex.abs_im_le_norm (F - 1)
  have h3 := Complex.abs_re_le_norm (F' - 1)
  have h4 := Complex.abs_im_le_norm (F' - 1)
  simp only [sub_re, one_re, sub_im, one_im, sub_zero] at h1 h2 h3 h4
  have a1 := abs_le.1 (h1.trans hF); have a2 := abs_le.1 (h2.trans hF)
  have a3 := abs_le.1 (h3.trans hF'); have a4 := abs_le.1 (h4.trans hF')
  rw [mul_re]
  nlinarith

theorem neg_div_mem_slitPlane_of_norm_sub_one_le (w F F' : ℂ) (hw : w ≠ 0) (hF : ‖F - 1‖ ≤ 1 / 100) (hF' : ‖F' - 1‖ ≤ 1 / 100) :
    -(-(conj w * F')⁻¹) / (w * F) ∈ slitPlane := by
  have hF0 : F ≠ 0 := by
    intro h; rw [h, zero_sub, norm_neg, norm_one] at hF; norm_num at hF
  have hF0' : F' ≠ 0 := by
    intro h; rw [h, zero_sub, norm_neg, norm_one] at hF'; norm_num at hF'
  have hcw : conj w ≠ 0 := by simpa using hw
  have e : -(-(conj w * F')⁻¹) / (w * F) = ((normSq w : ℂ) * (F * F'))⁻¹ := by
    rw [neg_neg, ← Complex.mul_conj]
    field_simp
  rw [e]
  refine mem_slitPlane_iff.2 (Or.inl ?_)
  rw [inv_re]
  have hG : (normSq w : ℂ) * (F * F') ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (Complex.normSq_pos.2 hw).ne') (mul_ne_zero hF0 hF0')
  refine div_pos ?_ (Complex.normSq_pos.2 hG)
  rw [re_ofReal_mul]
  exact mul_pos (Complex.normSq_pos.2 hw) (re_mul_pos_of_norm_sub_one_le F F' hF hF')

theorem phase_eq_exp_pi_add_arg_mul (x y : ℂ) (hx : x ≠ 0) (hy : y ≠ 0) :
    phase y = Circle.exp (π + arg (-y / x)) * phase x := by
  have e : ∀ z : ℂ, z ≠ 0 → exp (arg z * I) = z / (‖z‖ : ℂ) := fun z hz => by
    rw [eq_div_iff (by exact_mod_cast norm_ne_zero_iff.2 hz), mul_comm]
    exact norm_mul_exp_arg_mul_I z
  have hq : -y / x ≠ 0 := div_ne_zero (neg_ne_zero.2 hy) hx
  apply Circle.ext
  simp only [phase, Circle.coe_mul, Circle.coe_exp]
  push_cast
  rw [add_mul, Complex.exp_add, exp_pi_mul_I, e y hy, e _ hq, e x hx, norm_div, norm_neg]
  have : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hx
  have : (‖y‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hy
  push_cast
  field_simp

end MonopoleEquations.HorizontalGluingFamily
