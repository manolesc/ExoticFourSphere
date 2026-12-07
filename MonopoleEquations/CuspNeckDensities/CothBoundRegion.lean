import MonopoleEquations.CuspNeckDensities.ParametrizedBaseCharts
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.ThickCothRegionCharts
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

def openCothBoundRegion (a : ℝ) : Set ℂ :=
  {x | |x.re| < a + 1 ∧ |x.im| < π + 1 ∧ Real.exp (-(a + 1)) * ‖exp x + 1‖ < 2 * ‖exp x - 1‖}
def closedCothBoundRegion (a : ℝ) : Set ℂ :=
  {x | |x.re| ≤ a ∧ |x.im| ≤ π ∧ Real.exp (-a) * ‖exp x + 1‖ ≤ 2 * ‖exp x - 1‖}

theorem isOpen_openCothBoundRegion (a : ℝ) : IsOpen (openCothBoundRegion a) := by
  have h1 : IsOpen {x : ℂ | |x.re| < a + 1} := isOpen_lt (by fun_prop) continuous_const
  have h2 : IsOpen {x : ℂ | |x.im| < π + 1} := isOpen_lt (by fun_prop) continuous_const
  have h3 : IsOpen {x : ℂ | Real.exp (-(a + 1)) * ‖exp x + 1‖ < 2 * ‖exp x - 1‖} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  exact h1.inter (h2.inter h3)

theorem isCompact_closedCothBoundRegion (a : ℝ) : IsCompact (closedCothBoundRegion a) := by
  have h1 : IsClosed {x : ℂ | |x.re| ≤ a} := isClosed_le (by fun_prop) continuous_const
  have h2 : IsClosed {x : ℂ | |x.im| ≤ π} := isClosed_le (by fun_prop) continuous_const
  have h3 : IsClosed {x : ℂ | Real.exp (-a) * ‖exp x + 1‖ ≤ 2 * ‖exp x - 1‖} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have hc : IsClosed (closedCothBoundRegion a) := h1.inter (h2.inter h3)
  refine Metric.isCompact_of_isClosed_isBounded hc ?_
  refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := |a| + π)).subset fun x hx => ?_
  rw [mem_closedBall_zero_iff]
  have := Complex.norm_le_abs_re_add_abs_im x
  have := le_abs_self a
  linarith [hx.1, hx.2.1]

theorem closedCothBoundRegion_subset (a : ℝ) : closedCothBoundRegion a ⊆ openCothBoundRegion a := by
  intro x hx
  refine ⟨by linarith [hx.1], by linarith [hx.2.1], ?_⟩
  rcases (norm_nonneg (exp x + 1)).eq_or_lt with h | h
  · rw [← h, mul_zero]
    have : exp x = -1 := by
      have := norm_eq_zero.1 h.symm; linear_combination this
    rw [this]; norm_num
  · refine lt_of_lt_of_le ?_ hx.2.2
    have : Real.exp (-(a + 1)) < Real.exp (-a) := Real.exp_lt_exp.2 (by linarith)
    exact mul_lt_mul_of_pos_right this h

theorem norm_localCoordAtOne (w : ℂ) : ‖localCoordAtOne w‖ = 2 * ‖w - 1‖ / ‖w + 1‖ := by
  unfold localCoordAtOne; rw [norm_div, norm_mul]; norm_num

theorem exp_ne_one_of_ne_zero_of_abs_im_le {x : ℂ} (h0 : x ≠ 0) (him : |x.im| ≤ π) : exp x ≠ 1 := by
  intro h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
  have h1 : x.im = n * (2 * π) := by rw [hn]; simp
  have hpi := Real.pi_pos
  have : n = 0 := by
    by_contra hn0
    have h2 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
    rw [h1, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at him
    nlinarith
  apply h0; rw [hn, this]; simp

theorem mem_closedCothBoundRegion {a : ℝ} {x : ℂ} (h1 : |x.re| ≤ a) (h2 : |x.im| ≤ π) (h0 : x ≠ 0) (h3 : -a ≤ logNorm (localCoordAtOne (exp x))) :
    x ∈ closedCothBoundRegion a := by
  refine ⟨h1, h2, ?_⟩
  rcases (norm_nonneg (exp x + 1)).eq_or_lt with h | h
  · rw [← h, mul_zero]; positivity
  · have hne : 0 < ‖exp x - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 (exp_ne_one_of_ne_zero_of_abs_im_le h0 h2))
    have hX : 0 < ‖localCoordAtOne (exp x)‖ := by rw [norm_localCoordAtOne]; positivity
    have := (Real.le_log_iff_exp_le hX).1 h3
    rw [norm_localCoordAtOne, le_div_iff₀ h] at this
    exact this

theorem exp_ne_one_of_mem_openCothBoundRegion {a : ℝ} {x : ℂ} (hx : x ∈ openCothBoundRegion a) : exp x ≠ 1 := by
  intro h
  have := hx.2.2
  rw [h] at this
  simp only [sub_self, norm_zero, mul_zero] at this
  have h2 : 0 ≤ Real.exp (-(a + 1)) * ‖(1 : ℂ) + 1‖ := by positivity
  linarith

theorem exp_neg_lt_norm_localCoordAtOne_of_mem {a : ℝ} {x : ℂ} (hx : x ∈ openCothBoundRegion a) (h : exp x ≠ -1) : Real.exp (-(a + 1)) < ‖localCoordAtOne (exp x)‖ := by
  have h1 : 0 < ‖exp x + 1‖ := norm_pos_iff.2 (fun e => h (by linear_combination e))
  rw [norm_localCoordAtOne, lt_div_iff₀ h1]; exact hx.2.2

theorem neg_lt_logNorm_localCoordAtOne_of_mem {a : ℝ} (ha : 0 ≤ a) {x : ℂ} (hx : x ∈ openCothBoundRegion a) : -(a + 1) < logNorm (localCoordAtOne (exp x)) := by
  by_cases h : exp x = -1
  · rw [h]; simp [localCoordAtOne, logNorm]; linarith
  · have h1 := exp_neg_lt_norm_localCoordAtOne_of_mem hx h
    exact (Real.lt_log_iff_exp_lt (lt_trans (Real.exp_pos _) h1)).2 h1

theorem exp_ne_neg_one_of_norm_lt_one {y : ℂ} (h : ‖y‖ < 1) : exp y ≠ -1 := by
  intro e
  rw [← Complex.exp_pi_mul_I] at e
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 e
  have h1 : y.im = π * (2 * n + 1) := by rw [hn]; simp; ring
  have h2 : (1 : ℝ) ≤ |(2 * (n : ℝ) + 1)| := by
    have : (2 * n + 1 : ℤ) ≠ 0 := by omega
    exact_mod_cast Int.one_le_abs this
  have h3 := Complex.abs_im_le_norm y
  rw [h1, abs_mul, abs_of_pos Real.pi_pos] at h3
  nlinarith [Real.pi_gt_three]

theorem realLatticeIndex_eq_zero_of_mem {a l : ℝ} {x : ℂ} (hx : x ∈ openCothBoundRegion a) (hl : 4 * (a + 1) ≤ l) (ha : 0 ≤ a) : realLatticeIndex l x = 0 := by
  unfold realLatticeIndex
  have hl0 : 0 < l := by linarith
  have h := abs_lt.1 hx.1
  rw [round_eq_zero_iff]
  constructor
  · rw [le_div_iff₀ hl0]; linarith
  · rw [div_lt_iff₀ hl0]; linarith

theorem latticeReduce_eq_of_mem {a l : ℝ} {x : ℂ} (hx : x ∈ openCothBoundRegion a) (hl : 4 * (a + 1) ≤ l) (ha : 0 ≤ a) :
    latticeReduce l x = x - rectangularLatticePoint l 0 (imagLatticeIndex x) ∧ rectangularLatticePoint l 0 (imagLatticeIndex x) = imagLatticeIndex x * (2 * π * I) ∧ exp (latticeReduce l x) = exp x := by
  have h1 : latticeReduce l x = x - rectangularLatticePoint l 0 (imagLatticeIndex x) := by unfold latticeReduce; rw [realLatticeIndex_eq_zero_of_mem hx hl ha]
  have h2 : rectangularLatticePoint l 0 (imagLatticeIndex x) = imagLatticeIndex x * (2 * π * I) := by simp [rectangularLatticePoint]
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]

end MonopoleEquations.ThickCothRegionCharts
