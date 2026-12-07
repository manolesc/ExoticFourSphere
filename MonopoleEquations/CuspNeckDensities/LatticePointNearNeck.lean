import MonopoleEquations.CuspNeckDensities.LatticeNeckDensitySmoothness
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex
noncomputable section
namespace MonopoleEquations.LatticeNeckDensityPositivity
open MonopoleEquations.SurfaceDegenerationHypotheses

lemma abs_im_sub_round_mul_two_pi_le_pi (X : ℂ) : |X.im - (round (X.im / (2 * π)) : ℝ) * (2 * π)| ≤ π := by
  have h := abs_sub_round (X.im / (2 * π))
  have hp : 0 < 2 * π := by positivity
  have : X.im - (round (X.im / (2 * π)) : ℝ) * (2 * π) = (2 * π) * (X.im / (2 * π) - round (X.im / (2 * π))) := by
    field_simp
  rw [this, abs_mul, abs_of_pos hp]
  nlinarith

lemma latticePoint_ofReal_add_two_pi_I_re (a c : ℝ) (m : ℤ × ℤ) : (latticePoint (a : ℂ) ((c : ℂ) + 2 * π * I) m).re = m.1 * a + m.2 * c := by
  simp [latticePoint]

lemma latticePoint_ofReal_add_two_pi_I_im (a c : ℝ) (m : ℤ × ℤ) : (latticePoint (a : ℂ) ((c : ℂ) + 2 * π * I) m).im = m.2 * (2 * π) := by
  simp [latticePoint]

lemma abs_sub_one_le_norm_and_norm_le_of_re_eq_add (z : ℂ) (d δ : ℝ) (hre : z.re = δ + d) (hδ : |δ| ≤ 1) (him : |z.im| ≤ π) :
    |d| - 1 ≤ ‖z‖ ∧ ‖z‖ ≤ |d| + 1 + π := by
  have h1 := Complex.abs_re_le_norm z
  have h2 := Complex.norm_le_abs_re_add_abs_im z
  have h3 : |z.re| ≤ |δ| + |d| := by rw [hre]; exact abs_add_le _ _
  have h4 : |d| - |δ| ≤ |z.re| := by
    have := abs_sub_abs_le_abs_sub d (-δ); rw [abs_neg] at this
    have e : d - -δ = z.re := by rw [hre]; ring
    rw [e] at this; linarith
  constructor <;> linarith

lemma exists_norm_sub_latticePoint_le_half_add_pi {a c q : ℝ} (ha : 0 < a) (X : ℂ) :
    ∃ m : ℤ × ℤ, ‖X - (q : ℂ) - latticePoint (a : ℂ) ((c : ℂ) + 2 * π * I) m‖ ≤ a / 2 + π := by
  set m2 : ℤ := round (X.im / (2 * π))
  set t : ℝ := (X.re - q - m2 * c) / a
  refine ⟨(round t, m2), ?_⟩
  set z := X - (q : ℂ) - latticePoint (a : ℂ) ((c : ℂ) + 2 * π * I) (round t, m2)
  have hre : z.re = a * (t - round t) := by
    simp only [z, sub_re, latticePoint_ofReal_add_two_pi_I_re, ofReal_re, t]; field_simp; ring
  have him : z.im = X.im - (m2 : ℝ) * (2 * π) := by
    simp only [z, sub_im, latticePoint_ofReal_add_two_pi_I_im, ofReal_im]; ring
  have h1 : |z.re| ≤ a / 2 := by
    rw [hre, abs_mul, abs_of_pos ha]; have := abs_sub_round t; nlinarith
  have h2 : |z.im| ≤ π := by rw [him]; exact abs_im_sub_round_mul_two_pi_le_pi X
  linarith [Complex.norm_le_abs_re_add_abs_im z]

lemma exists_norm_sub_latticePoint_near_neck_middle {per pr : ℝ} (X : ℂ) (n : ℤ) (hn : |X.re - per / 2 - n * per| ≤ 1) :
    ∃ m : ℤ × ℤ,
      (|per / 2 - pr| - 1 ≤ ‖X - (pr : ℂ) - latticePoint ((2 * per : ℝ) : ℂ) ((per : ℂ) + 2 * π * I) m‖ ∧
        ‖X - (pr : ℂ) - latticePoint ((2 * per : ℝ) : ℂ) ((per : ℂ) + 2 * π * I) m‖ ≤ |per / 2 - pr| + 1 + π) ∨
      (|per / 2 - pr| - 1 ≤ ‖X + (pr : ℂ) - latticePoint ((2 * per : ℝ) : ℂ) ((per : ℂ) + 2 * π * I) m‖ ∧
        ‖X + (pr : ℂ) - latticePoint ((2 * per : ℝ) : ℂ) ((per : ℂ) + 2 * π * I) m‖ ≤ |per / 2 - pr| + 1 + π) := by
  set m2 : ℤ := round (X.im / (2 * π))
  have hi := abs_im_sub_round_mul_two_pi_le_pi X
  rcases Int.even_or_odd' (n - m2) with ⟨t, ht | ht⟩
  · refine ⟨(t, m2), Or.inl ?_⟩
    have htr : (n : ℝ) = 2 * t + m2 := by
      have : n = 2 * t + m2 := by omega
      rw [this]; push_cast; ring
    apply abs_sub_one_le_norm_and_norm_le_of_re_eq_add _ (per / 2 - pr) (X.re - per / 2 - n * per) _ hn
    · simp only [sub_im, latticePoint_ofReal_add_two_pi_I_im, ofReal_im]; simpa using hi
    · simp only [sub_re, latticePoint_ofReal_add_two_pi_I_re, ofReal_re]; rw [htr]; ring
  · refine ⟨(t + 1, m2), Or.inr ?_⟩
    have htr : (n : ℝ) + 1 = 2 * (t + 1 : ℤ) + m2 := by
      have : n + 1 = 2 * (t + 1) + m2 := by omega
      exact_mod_cast this
    have hab : |per / 2 - pr| = |-(per / 2 - pr)| := (abs_neg _).symm
    rw [hab]
    apply abs_sub_one_le_norm_and_norm_le_of_re_eq_add _ (-(per / 2 - pr)) (X.re - per / 2 - n * per) _ hn
    · simp only [sub_im, add_im, latticePoint_ofReal_add_two_pi_I_im, ofReal_im]; simpa using hi
    · simp only [sub_re, add_re, latticePoint_ofReal_add_two_pi_I_re, ofReal_re]
      linear_combination per * htr

end MonopoleEquations.LatticeNeckDensityPositivity
