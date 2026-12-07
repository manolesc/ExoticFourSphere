import MonopoleEquations.RadialAndCylinderGauges.FactorwiseUnitaryNormalization
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace GaugeInterpolation
open PlanarFieldEquations

def transitionPoint (K : ℝ) : ℝ := -10 * (2 * |K| + 1)
def transitionCutoff (K s : ℝ) : ℝ := Real.smoothTransition (2 * (transitionPoint K - s))
open Classical in
def interpolatedGauge (K : ℝ) (gT : ℂ → GaugeAmbientAlgebra 2 2) (w : ℂ) : GaugeAmbientAlgebra 2 2 := if w.re < -1 then 1 + transitionCutoff K w.re • (gT w - 1) else 1
def normalizedInterpolatedGauge (K : ℝ) (gT : ℂ → GaugeAmbientAlgebra 2 2) (w : ℂ) : GaugeAmbientAlgebra 2 2 := factorwiseNormalize (interpolatedGauge K gT w)

theorem transitionPoint_le_neg_ten (K : ℝ) : transitionPoint K ≤ -10 := by
  unfold transitionPoint; have := abs_nonneg K; nlinarith

theorem transitionCutoff_eq_zero_of_transitionPoint_le {K s : ℝ} (h : transitionPoint K ≤ s) : transitionCutoff K s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem transitionCutoff_eq_one_of_le_transitionPoint_sub {K s : ℝ} (h : s ≤ transitionPoint K - 1 / 2) : transitionCutoff K s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem contDiff_transitionCutoff_re (K : ℝ) : ContDiff ℝ ∞ (fun w : ℂ => transitionCutoff K w.re) := by
  have hr : ContDiff ℝ ∞ (fun w : ℂ => w.re) := Complex.reCLM.contDiff
  exact Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub hr))

theorem abs_mul_exp_neg_lt_half (K : ℝ) : |K| * Real.exp (-(2 * |K| + 1)) < 1 / 2 := by
  have h1 := Real.add_one_le_exp (2 * |K| + 1)
  have h2 := Real.exp_pos (2 * |K| + 1)
  have h3 := abs_nonneg K
  rw [Real.exp_neg]
  have : |K| * (Real.exp (2 * |K| + 1))⁻¹ = |K| / Real.exp (2 * |K| + 1) := by ring
  rw [this, div_lt_iff₀ h2]
  nlinarith

section
variable {K : ℝ} {gT : ℂ → GaugeAmbientAlgebra 2 2}

theorem interpolatedGauge_eq_one_of_transitionPoint_le {w : ℂ} (h : transitionPoint K ≤ w.re) : interpolatedGauge K gT w = 1 := by
  unfold interpolatedGauge; split_ifs
  · rw [transitionCutoff_eq_zero_of_transitionPoint_le h, zero_smul, add_zero]
  · rfl

theorem interpolatedGauge_eq_of_le_transitionPoint_sub {w : ℂ} (h : w.re ≤ transitionPoint K - 1 / 2) : interpolatedGauge K gT w = gT w := by
  have h' : w.re < -1 := by linarith [transitionPoint_le_neg_ten K]
  unfold interpolatedGauge; rw [if_pos h', transitionCutoff_eq_one_of_le_transitionPoint_sub h, one_smul]; abel

theorem norm_interpolatedGauge_sub_one_lt_half (hK : ∀ w : ℂ, w.re ≤ -2 → ‖gT w - 1‖ ≤ K * Real.exp (1 / 10 * w.re)) (w : ℂ) :
    ‖interpolatedGauge K gT w - 1‖ < 1 / 2 := by
  by_cases hs : transitionPoint K ≤ w.re
  · rw [interpolatedGauge_eq_one_of_transitionPoint_le hs, sub_self, norm_zero]; norm_num
  push Not at hs
  have hw : w.re < -1 := by linarith [transitionPoint_le_neg_ten K]
  have hb0 : 0 ≤ transitionCutoff K w.re := Real.smoothTransition.nonneg _
  have hb1 : transitionCutoff K w.re ≤ 1 := Real.smoothTransition.le_one _
  unfold interpolatedGauge; rw [if_pos hw, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb0]
  have h1 := hK w (by linarith [transitionPoint_le_neg_ten K])
  have h2 : Real.exp (1 / 10 * w.re) ≤ Real.exp (-(2 * |K| + 1)) := by
    apply Real.exp_le_exp.2; unfold transitionPoint at hs; linarith
  have h3 : K * Real.exp (1 / 10 * w.re) ≤ |K| * Real.exp (-(2 * |K| + 1)) := by
    have := Real.exp_pos (1 / 10 * w.re)
    calc K * Real.exp (1 / 10 * w.re) ≤ |K| * Real.exp (1 / 10 * w.re) :=
          mul_le_mul_of_nonneg_right (le_abs_self K) this.le
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (abs_nonneg K)
  have h4 := abs_mul_exp_neg_lt_half K
  have h5 : 0 ≤ ‖gT w - 1‖ := norm_nonneg _
  nlinarith

theorem contDiff_interpolatedGauge (hgT : IsSmoothUnitaryGauge {w | w.re < -1} gT) : ContDiff ℝ ∞ (interpolatedGauge K gT) := by
  have hU : IsOpen {w : ℂ | w.re < -1} := isOpen_lt Complex.continuous_re continuous_const
  rw [contDiff_iff_contDiffAt]
  intro w
  by_cases h : w.re < -1
  · have hF : ContDiffOn ℝ ∞ (fun w => 1 + transitionCutoff K w.re • (gT w - 1)) {w | w.re < -1} :=
      contDiffOn_const.add ((contDiff_transitionCutoff_re K).contDiffOn.smul (hgT.contDiffOn.sub contDiffOn_const))
    refine (hF.contDiffAt (hU.mem_nhds h)).congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds h] with v hv
    unfold interpolatedGauge; rw [if_pos hv]
  · push Not at h
    have hV : IsOpen {w : ℂ | transitionPoint K < w.re} := isOpen_lt continuous_const Complex.continuous_re
    have hw : w ∈ {w : ℂ | transitionPoint K < w.re} := by show transitionPoint K < w.re; linarith [transitionPoint_le_neg_ten K]
    refine (contDiffAt_const (c := (1 : GaugeAmbientAlgebra 2 2))).congr_of_eventuallyEq ?_
    filter_upwards [hV.mem_nhds hw] with v hv
    exact interpolatedGauge_eq_one_of_transitionPoint_le (le_of_lt hv)

variable (hK : ∀ w : ℂ, w.re ≤ -2 → ‖gT w - 1‖ ≤ K * Real.exp (1 / 10 * w.re))
include hK

theorem norm_interpolatedGauge_sub_one_lt_one (w : ℂ) : ‖interpolatedGauge K gT w - 1‖ < 1 := (norm_interpolatedGauge_sub_one_lt_half hK w).trans (by norm_num)

theorem contDiff_normalizedInterpolatedGauge (hgT : IsSmoothUnitaryGauge {w | w.re < -1} gT) : ContDiff ℝ ∞ (normalizedInterpolatedGauge K gT) := by
  rw [contDiff_iff_contDiffAt]
  intro w
  exact (contDiffAt_factorwiseNormalize (norm_interpolatedGauge_sub_one_lt_one hK w)).comp w ((contDiff_interpolatedGauge hgT).contDiffAt)

theorem normalizedInterpolatedGauge_isSmoothUnitaryGauge (hgT : IsSmoothUnitaryGauge {w | w.re < -1} gT) : IsSmoothUnitaryGauge Set.univ (normalizedInterpolatedGauge K gT) :=
  ⟨(contDiff_normalizedInterpolatedGauge hK hgT).contDiffOn, fun w _ => factorwiseNormalize_mem_unitary (norm_interpolatedGauge_sub_one_lt_one hK w)⟩

end

theorem normalizedInterpolatedGauge_eq_one_of_transitionPoint_le {K : ℝ} {gT : ℂ → GaugeAmbientAlgebra 2 2} {w : ℂ} (h : transitionPoint K ≤ w.re) : normalizedInterpolatedGauge K gT w = 1 := by
  unfold normalizedInterpolatedGauge; rw [interpolatedGauge_eq_one_of_transitionPoint_le h, factorwiseNormalize_one]

theorem normalizedInterpolatedGauge_eq_of_le_transitionPoint_sub {K : ℝ} {gT : ℂ → GaugeAmbientAlgebra 2 2} (hgT : IsSmoothUnitaryGauge {w | w.re < -1} gT) {w : ℂ} (h : w.re ≤ transitionPoint K - 1 / 2) :
    normalizedInterpolatedGauge K gT w = gT w := by
  have h' : w.re < -1 := by linarith [transitionPoint_le_neg_ten K]
  unfold normalizedInterpolatedGauge; rw [interpolatedGauge_eq_of_le_transitionPoint_sub h, factorwiseNormalize_of_mem_unitary (hgT.mem_unitary w h')]

theorem normalizedInterpolatedGauge_mul_imaginaryUnitGauge_eq {K : ℝ} {gT : ℂ → GaugeAmbientAlgebra 2 2}
    (hper : ∀ w : ℂ, w.re < -1 → gT w * star imaginaryUnitGauge = star imaginaryUnitGauge * gT (w + ↑Real.pi * Complex.I))
    (hcen : ∀ g, imaginaryUnitGauge * imaginaryUnitGauge * g = g * (imaginaryUnitGauge * imaginaryUnitGauge)) (w : ℂ) :
    normalizedInterpolatedGauge K gT w * imaginaryUnitGauge = imaginaryUnitGauge * normalizedInterpolatedGauge K gT (w + ↑Real.pi * Complex.I) := by
  have hns : imaginaryUnitGauge * star imaginaryUnitGauge = 1 := Unitary.mul_star_self_of_mem imaginaryUnitGauge_mem_unitary
  have hH : interpolatedGauge K gT (w + ↑Real.pi * Complex.I) = imaginaryUnitGauge * interpolatedGauge K gT w * star imaginaryUnitGauge := by
    have hre : (w + ↑Real.pi * Complex.I).re = w.re := by simp
    unfold interpolatedGauge; rw [hre]
    split_ifs with h
    · have hg : gT (w + ↑Real.pi * Complex.I) = imaginaryUnitGauge * gT w * star imaginaryUnitGauge := by
        rw [mul_assoc, hper w h, ← mul_assoc, hns, one_mul]
      rw [hg]
      simp only [mul_add, add_mul, mul_sub, sub_mul, mul_one, mul_smul_comm, smul_mul_assoc, hns]
    · rw [mul_one, hns]
  have hG : normalizedInterpolatedGauge K gT (w + ↑Real.pi * Complex.I) = imaginaryUnitGauge * normalizedInterpolatedGauge K gT w * star imaginaryUnitGauge := by
    unfold normalizedInterpolatedGauge; rw [hH, factorwiseNormalize_unitary_mul_mul imaginaryUnitGauge_mem_unitary (Unitary.star_mem imaginaryUnitGauge_mem_unitary)]
  rw [hG]
  set X := normalizedInterpolatedGauge K gT w
  calc X * imaginaryUnitGauge = X * imaginaryUnitGauge * (imaginaryUnitGauge * star imaginaryUnitGauge) := by rw [hns, mul_one]
    _ = X * (imaginaryUnitGauge * imaginaryUnitGauge) * star imaginaryUnitGauge := by simp only [mul_assoc]
    _ = imaginaryUnitGauge * imaginaryUnitGauge * X * star imaginaryUnitGauge := by rw [hcen]
    _ = imaginaryUnitGauge * (imaginaryUnitGauge * X * star imaginaryUnitGauge) := by simp only [mul_assoc]

end GaugeInterpolation
end MonopoleEquations
