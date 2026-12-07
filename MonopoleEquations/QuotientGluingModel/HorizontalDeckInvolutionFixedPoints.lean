import MonopoleEquations.QuotientGluingModel.InvolutionMiddlePieceFixedPoints
open scoped ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing
namespace InvolutionFixedPoints

variable {g : GluingData}

theorem neg_inv_conj_ne_self {z : ℂ} (hz : z ≠ 0) : -(conj z)⁻¹ ≠ z := by
  intro h
  have hc : conj z ≠ 0 := by simpa using hz
  have e : (normSq z : ℂ) = -1 := by
    calc (normSq z : ℂ) = z * conj z := (mul_conj z).symm
      _ = -(conj z)⁻¹ * conj z := by rw [h]
      _ = -1 := by field_simp
  have := congrArg re e
  simp at this
  linarith [normSq_nonneg z]

theorem inv_conj_eq_self_of_norm_eq_one {z : ℂ} (h : ‖z‖ = 1) : (conj z)⁻¹ = z := by
  apply inv_eq_of_mul_eq_one_left
  rw [mul_conj, Complex.normSq_eq_norm_sq, h]; simp

theorem norm_eq_one_of_inv_conj_eq_self {z : ℂ} (hz : z ≠ 0) (h : (conj z)⁻¹ = z) : ‖z‖ = 1 := by
  have := congrArg norm h
  rw [norm_inv, Complex.norm_conj] at this
  have hp : 0 < ‖z‖ := norm_pos_iff.2 hz
  field_simp at this
  nlinarith

theorem angularTwist_add_int_mul_two_pi (θ : ℝ) (n : ℤ) : g.twists.angularTwist (θ + n * (2 * π)) = g.twists.angularTwist θ + n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have := g.twists.angularTwist_add_two_pi (θ + n * (2 * π))
    push_cast at ih ⊢
    rw [show θ + (n + 1) * (2 * π) = θ + n * (2 * π) + 2 * π by ring, this, ih]; ring
  | pred n ih =>
    have := g.twists.angularTwist_add_two_pi (θ + (-(n : ℝ) - 1) * (2 * π))
    rw [show θ + (-(n : ℝ) - 1) * (2 * π) + 2 * π = θ + (-(n : ℤ) : ℤ) * (2 * π) by push_cast; ring,
      ih] at this
    push_cast at this ⊢
    linarith

theorem areaTwist_add_int (x : ℝ) (n : ℤ) : g.twists.areaTwist (x + n) = g.twists.areaTwist x + n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have := g.twists.areaTwist_add_one (x + n)
    push_cast at ih ⊢
    rw [← add_assoc, this, ih]; ring
  | pred n ih =>
    have := g.twists.areaTwist_add_one (x + (-(n : ℝ) - 1))
    rw [show x + (-(n : ℝ) - 1) + 1 = x + ((-(n : ℤ) : ℤ) : ℝ) by push_cast; ring, ih] at this
    push_cast at this ⊢
    linarith

theorem areaCoord_add_int_mul_depth (s : ℝ) (n : ℤ) : g.areaCoord (s + n * g.depth) = g.areaCoord s + n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have := g.areaCoord_add_depth (s + n * g.depth)
    push_cast at ih ⊢
    rw [show s + (n + 1) * g.depth = s + n * g.depth + g.depth by ring, this, ih]; ring
  | pred n ih =>
    have := g.areaCoord_add_depth (s + (-(n : ℝ) - 1) * g.depth)
    rw [show s + (-(n : ℝ) - 1) * g.depth + g.depth = s + (-(n : ℤ) : ℤ) * g.depth by push_cast; ring,
      ih] at this
    push_cast at this ⊢
    linarith

theorem re_eq_and_exists_int_of_exp_eq {a b c d : ℝ} (h : exp ((a : ℂ) + b * I) = exp ((c : ℂ) + d * I)) :
    a = c ∧ ∃ m : ℤ, b = d + m * (2 * π) := by
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have hre := congrArg Complex.re hm
  have him := congrArg Complex.im hm
  simp at hre him
  exact ⟨hre, m, by linarith⟩

theorem exists_int_eq_of_horizontalDeckFoldRel {p p' : ComplexTwoSpace} {s θ : ℝ} (n : ℤ) (hf : g.HorizontalDeckFoldRel p p')
    (hp : p.2 = exp ((s : ℂ) + θ * I)) (hp' : p'.2 = p.2 * exp (((n : ℝ) * g.depth : ℝ) : ℂ)) :
    ∃ j : ℤ, 2 * g.areaCoord s + g.twists.angularTwist θ = j := by
  obtain ⟨s1, s1', θ1, j, e1, e2, e3, -⟩ := hf
  obtain ⟨hs1, m, hθ1⟩ := re_eq_and_exists_int_of_exp_eq (e1.symm.trans hp)
  have h2 : exp ((s1' : ℂ) + θ1 * I) = exp (((s + n * g.depth : ℝ) : ℂ) + θ * I) := by
    rw [← e2, hp', hp, ← Complex.exp_add]
    congr 1; push_cast; ring
  obtain ⟨hs1', -⟩ := re_eq_and_exists_int_of_exp_eq h2
  rw [hs1, hs1', hθ1, angularTwist_add_int_mul_two_pi, areaCoord_add_int_mul_depth] at e3
  refine ⟨j - m - n, ?_⟩
  push_cast
  linarith

theorem horizontalDeckFoldRel_self_of_eq_int {N : ℂ} (hN : ‖N‖ = 1) {s θ : ℝ} {j : ℤ}
    (hj : 2 * g.areaCoord s + g.twists.angularTwist θ = j) :
    g.HorizontalDeckFoldRel (N, exp ((s : ℂ) + θ * I)) (N, exp ((s : ℂ) + θ * I)) := by
  have hS : g.areaCoord s = -g.areaCoord s - g.twists.angularTwist θ + j := by linarith
  refine ⟨s, s, θ, j, rfl, rfl, hS, ?_⟩
  have hx : -g.areaCoord s - g.twists.angularTwist θ = g.areaCoord s + ((-j : ℤ) : ℝ) := by push_cast; linarith
  have hbe : g.twists.areaTwist (-g.areaCoord s - g.twists.angularTwist θ) - g.twists.areaTwist (g.areaCoord s) = -(j : ℝ) := by
    rw [hx, areaTwist_add_int]; push_cast; ring
  show N = (-1) ^ j * exp (-π * (g.twists.areaTwist (-g.areaCoord s - g.twists.angularTwist θ) - g.twists.areaTwist (g.areaCoord s) : ℝ) * I) / conj N
  rw [hbe]
  have hE : exp (-π * ((-(j : ℝ)) : ℝ) * I) = (-1) ^ j := by
    rw [show -(π : ℂ) * ((-(j : ℝ) : ℝ) : ℂ) * I = (j : ℂ) * (π * I) by push_cast; ring,
      Complex.exp_int_mul, Complex.exp_pi_mul_I]
  rw [hE, ← mul_zpow, show ((-1 : ℂ) * -1) = 1 by norm_num, one_zpow, one_div,
    inv_conj_eq_self_of_norm_eq_one hN]

end InvolutionFixedPoints
end MonopoleEquations.BubbleGluing
