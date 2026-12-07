import MonopoleEquations.RadialAndCylinderGauges.BranchedFrameRegularity
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace BranchedFrameRegularity
open PlanarFieldEquations

section
variable {U : Set ℂ} {c : ℂ → FieldSpace}
theorem contDiffOn_fst_apply (hc : ContDiffOn ℝ ∞ c U) (i : Fin 4) : ContDiffOn ℝ ∞ (fun z => (c z).fst i) U :=
  (contDiffOn_piLp 2).1 ((orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn hc) i
theorem contDiffOn_snd_apply (hc : ContDiffOn ℝ ∞ c U) : ContDiffOn ℝ ∞ (fun z => (c z).snd) U :=
  (orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn hc
theorem contDiffOn_potentialRe {m : WarpedMetric} (hσ : ContDiffOn ℝ ∞ m.logConformalFactor U) (hc : ContDiffOn ℝ ∞ c U) : ContDiffOn ℝ ∞ (potentialRe m c) U :=
  hσ.exp.smul (contDiffOn_fst_apply hc 0)
theorem contDiffOn_potentialIm {m : WarpedMetric} (hσ : ContDiffOn ℝ ∞ m.logConformalFactor U) (hc : ContDiffOn ℝ ∞ c U) : ContDiffOn ℝ ∞ (potentialIm m c) U :=
  hσ.exp.smul (contDiffOn_fst_apply hc 2)
theorem contDiffOn_firstFiberPotential (hc : ContDiffOn ℝ ∞ c U) : ContDiffOn ℝ ∞ (firstFiberPotential c) U := contDiffOn_fst_apply hc 1
theorem contDiffOn_secondFiberPotential (hc : ContDiffOn ℝ ∞ c U) : ContDiffOn ℝ ∞ (secondFiberPotential c) U := contDiffOn_fst_apply hc 3
theorem contDiffOn_spinorField (hc : ContDiffOn ℝ ∞ c U) : ContDiffOn ℝ ∞ (spinorField c) U := contDiffOn_snd_apply hc
end

theorem exp_mem_puncturedPlane (w : ℂ) : Complex.exp w ∈ puncturedPlane := Complex.exp_ne_zero w
theorem expTwoThirds_mem_puncturedPlane (w : ℂ) : expTwoThirds w ∈ puncturedPlane := Complex.exp_ne_zero _

theorem contDiff_quaternionExpJ_comp {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ fun w => quaternionExpJ (f w) := by
  have e : (fun w => quaternionExpJ (f w)) = fun w => Real.cos (f w) • (1 : ℍ) + Real.sin (f w) • imaginaryUnits 1 := by
    funext w; exact SymmetryGroupAction.quaternionExpJ_eq_cos_add_sin _
  rw [e]
  exact (hf.cos.smul contDiff_const).add (hf.sin.smul contDiff_const)

theorem eq_smul_of_polarComponents_eq_zero {V : Type} [AddCommGroup V] [Module ℝ V] (a b P Q : V) (x y : ℝ) (he0 : x ^ 2 + y ^ 2 ≠ 0)
    (hP : P = (2 / 3 : ℝ) • (x • a + y • b)) (hQ : Q = (2 / 3 : ℝ) • (-y • a + x • b)) (hP0 : P = 0) :
    a = (-(3 / 2) * y / (x ^ 2 + y ^ 2)) • Q ∧ b = ((3 / 2) * x / (x ^ 2 + y ^ 2)) • Q := by
  have h2 : x • a + y • b = 0 := by
    rw [hP0] at hP
    exact (smul_eq_zero.1 hP.symm).resolve_left (by norm_num)
  subst hQ
  constructor
  · apply smul_right_injective V he0
    simp only [smul_smul]
    rw [show (x ^ 2 + y ^ 2) * (-(3 / 2) * y / (x ^ 2 + y ^ 2) * (2 / 3)) = -y by field_simp]
    linear_combination (norm := module) x • h2
  · apply smul_right_injective V he0
    simp only [smul_smul]
    rw [show (x ^ 2 + y ^ 2) * (3 / 2 * x / (x ^ 2 + y ^ 2) * (2 / 3)) = x by field_simp]
    linear_combination (norm := module) y • h2

theorem expTwoThirds_re (w : ℂ) : (expTwoThirds w).re = Real.exp (2 / 3 * w.re) * Real.cos (2 / 3 * w.im) := by
  simp [expTwoThirds, Complex.exp_re]
theorem expTwoThirds_im (w : ℂ) : (expTwoThirds w).im = Real.exp (2 / 3 * w.re) * Real.sin (2 / 3 * w.im) := by
  simp [expTwoThirds, Complex.exp_im]
theorem expTwoThirds_re_sq_add_im_sq (w : ℂ) : (expTwoThirds w).re ^ 2 + (expTwoThirds w).im ^ 2 = Real.exp (2 / 3 * w.re) ^ 2 := by
  rw [expTwoThirds_re, expTwoThirds_im]
  linear_combination Real.exp (2 / 3 * w.re) ^ 2 * Real.cos_sq_add_sin_sq (2 / 3 * w.im)

theorem expTwoThirds_im_div_normSq (w : ℂ) : -(3 / 2) * (expTwoThirds w).im / ((expTwoThirds w).re ^ 2 + (expTwoThirds w).im ^ 2) =
    -(3 / 2) * (Real.exp (-(2 / 3) * w.re) * Real.sin (2 / 3 * w.im)) := by
  rw [expTwoThirds_re_sq_add_im_sq, expTwoThirds_im, show -(2 / 3) * w.re = -(2 / 3 * w.re) by ring, Real.exp_neg]
  field_simp
theorem expTwoThirds_re_div_normSq (w : ℂ) : (3 / 2) * (expTwoThirds w).re / ((expTwoThirds w).re ^ 2 + (expTwoThirds w).im ^ 2) =
    (3 / 2) * (Real.exp (-(2 / 3) * w.re) * Real.cos (2 / 3 * w.im)) := by
  rw [expTwoThirds_re_sq_add_im_sq, expTwoThirds_re, show -(2 / 3) * w.re = -(2 / 3 * w.re) by ring, Real.exp_neg]
  field_simp

theorem expTwoThirds_three_halves_mul (w : ℂ) : expTwoThirds (((3 / 2 : ℝ) : ℂ) * w) = Complex.exp w := by
  simp only [expTwoThirds]; congr 1; push_cast; ring

end BranchedFrameRegularity
end MonopoleEquations
