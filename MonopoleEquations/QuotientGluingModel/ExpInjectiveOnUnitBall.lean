import MonopoleEquations.QuotientGluingModel.DepthLatticeIdentities
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient

noncomputable section
namespace MonopoleEquations.ExtendedCoverInjectivity
open MonopoleEquations.BubbleGluing FourManifoldQuotient.LogNormEstimates

theorem exp_add_one_ne_zero_of_norm_lt_one {z : ℂ} (h : ‖z‖ < 1) : exp z + 1 ≠ 0 := by
  intro e
  have e' : exp z = exp (π * I) := by rw [Complex.exp_pi_mul_I]; linear_combination e
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 e'
  have him := congrArg Complex.im hn
  simp at him
  have hb := lt_of_le_of_lt (Complex.abs_im_le_norm z) h
  rw [him, abs_lt] at hb
  have := Real.two_le_pi
  rcases le_or_gt 0 n with hn0 | hn0
  · have : (0 : ℝ) ≤ n := by exact_mod_cast hn0
    nlinarith
  · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn0
    nlinarith

theorem eq_of_exp_eq_of_norm_lt_one {z z' : ℂ} (h : ‖z‖ < 1) (h' : ‖z'‖ < 1) (e : exp z = exp z') : z = z' := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 e
  have him := congrArg Complex.im hn
  simp at him
  have h1 := lt_of_le_of_lt (Complex.abs_im_le_norm z) h
  have h2 := lt_of_le_of_lt (Complex.abs_im_le_norm z') h'
  rw [abs_lt] at h1 h2
  have := Real.two_le_pi
  have hn0 : n = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hn0 | hn0
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn0
      nlinarith
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hn0
      nlinarith
  subst hn0; simpa using hn

end MonopoleEquations.ExtendedCoverInjectivity
