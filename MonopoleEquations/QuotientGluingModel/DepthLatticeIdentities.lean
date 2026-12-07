import MonopoleEquations.QuotientGluingModel.ExtendedCoverGluingInjectivity
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient

noncomputable section
namespace MonopoleEquations.ExtendedCoverInjectivity
open MonopoleEquations.BubbleGluing FourManifoldQuotient.LogNormEstimates

variable (g : GluingData)

theorem hundred_le_heightUnit (hP : g.CutoffProfileProperties) : 100 ≤ g.heightUnit := by unfold GluingData.heightUnit; linarith [hP.depth_ge]

theorem expNegDepth_pos : 0 < g.expNegDepth := Real.exp_pos _
theorem expNegDepth_ofReal_ne_zero : (g.expNegDepth : ℂ) ≠ 0 := by exact_mod_cast (expNegDepth_pos g).ne'

theorem logNorm_expNegDepth : logNorm (g.expNegDepth : ℂ) = -g.depth := by
  rw [logNorm, GluingData.expNegDepth, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.log_exp]

theorem abs_logNorm_lt_one_of_norm_sub_one_lt {w : ℂ} (h : ‖w - 1‖ < 1 / 4) : |logNorm w| < 1 := by
  obtain ⟨h1, h2⟩ := one_sub_lt_norm_and_norm_lt_one_add h
  have hp : 0 < ‖w‖ := by linarith
  have a1 := Real.log_le_sub_one_of_pos hp
  have a2 := Real.one_sub_inv_le_log_of_pos hp
  have : ‖w‖⁻¹ < 4 / 3 := by
    rw [inv_lt_comm₀ hp (by norm_num)]; norm_num; linarith
  unfold logNorm; rw [abs_lt]; constructor <;> linarith

theorem areaTwist_areaCoord_eq_zero_of_abs_lt_one {s : ℝ} (h : |s| < 1) : g.twists.areaTwist (g.areaCoord s) = 0 :=
  g.twists.areaTwist_eq_zero _ (g.abs_areaCoord_le_of_abs_le_one s h.le)

theorem add_one_ne_zero_of_localCoordAtOne_ne_zero {w : ℂ} (h : localCoordAtOne w ≠ 0) : w + 1 ≠ 0 := by
  intro e; apply h; simp [localCoordAtOne, e]

theorem eq_of_localCoordAtOne_eq {w w' : ℂ} (h : localCoordAtOne w = localCoordAtOne w') (hw : w + 1 ≠ 0) (hw' : w' + 1 ≠ 0) : w = w' := by
  unfold localCoordAtOne at h; rw [div_eq_div_iff hw hw'] at h; linear_combination h / 4

theorem localCoordAtOne_horizontalNegBaseCoord {ζ : ℂ} (h0 : ζ ≠ 0) (h1 : 2 * conj ζ + (g.expNegDepth : ℂ) ^ 2 ≠ 0) :
    localCoordAtOne (g.horizontalNegBaseCoord ζ) = -(g.expNegDepth : ℂ) ^ 2 / conj ζ := by
  have hc : conj ζ ≠ 0 := by simpa using h0
  have e1 : g.horizontalNegBaseCoord ζ - 1 = -2 * (g.expNegDepth : ℂ) ^ 2 / (2 * conj ζ + (g.expNegDepth : ℂ) ^ 2) := by
    unfold GluingData.horizontalNegBaseCoord; field_simp; ring
  have e2 : g.horizontalNegBaseCoord ζ + 1 = 4 * conj ζ / (2 * conj ζ + (g.expNegDepth : ℂ) ^ 2) := by
    unfold GluingData.horizontalNegBaseCoord; field_simp; ring
  unfold localCoordAtOne; rw [e1, e2]; field_simp; ring

theorem two_mul_conj_add_expNegDepth_sq_ne_zero {ζ : ℂ} (h : g.horizontalNegBaseCoord ζ ≠ 0) : 2 * conj ζ + (g.expNegDepth : ℂ) ^ 2 ≠ 0 := by
  intro e; apply h; unfold GluingData.horizontalNegBaseCoord; rw [e, div_zero]

theorem horizontalNegBaseCoord_zero : g.horizontalNegBaseCoord 0 = -1 := by
  have := expNegDepth_ofReal_ne_zero g
  unfold GluingData.horizontalNegBaseCoord; simp; field_simp

theorem eq_of_horizontalNegBaseCoord_eq {ζ ζ' : ℂ} (h : g.horizontalNegBaseCoord ζ = g.horizontalNegBaseCoord ζ') (h0 : g.horizontalNegBaseCoord ζ ≠ 0) : ζ = ζ' := by
  have d1 := two_mul_conj_add_expNegDepth_sq_ne_zero g h0
  have d2 := two_mul_conj_add_expNegDepth_sq_ne_zero g (h ▸ h0)
  unfold GluingData.horizontalNegBaseCoord at h; rw [div_eq_div_iff d1 d2] at h
  have hq : (4 : ℂ) * (g.expNegDepth : ℂ) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ (expNegDepth_ofReal_ne_zero g))
  have : conj ζ = conj ζ' := by
    have e : 4 * (g.expNegDepth : ℂ) ^ 2 * (conj ζ - conj ζ') = 0 := by linear_combination h
    rcases mul_eq_zero.1 e with h' | h'
    · exact absurd h' hq
    · exact sub_eq_zero.1 h'
  simpa using congrArg conj this

theorem torusLattice_add (j k j' k' : ℤ) : g.torusLattice j k + g.torusLattice j' k' = g.torusLattice (j + j') (k + k') := by
  unfold GluingData.torusLattice; push_cast; ring

theorem areaCoord_add_int_mul_depth (x : ℝ) (n : ℤ) : g.areaCoord (x + n * g.depth) = g.areaCoord x + n := by
  refine Int.induction_on n (by simp) (fun i ih => ?_) (fun i ih => ?_)
  · have := g.areaCoord_add_depth (x + ((i : ℤ) : ℝ) * g.depth)
    push_cast at ih this ⊢
    rw [show x + ((i : ℝ) + 1) * g.depth = x + i * g.depth + g.depth by ring, this, ih]; ring
  · have := g.areaCoord_add_depth (x + ((-(i : ℤ) - 1 : ℤ) : ℝ) * g.depth)
    push_cast at ih this ⊢
    rw [show x + (-(i : ℝ) - 1) * g.depth + g.depth = x + -(i : ℝ) * g.depth by ring, ih] at this
    linear_combination -this

theorem areaTwist_add_int (x : ℝ) (n : ℤ) : g.twists.areaTwist (x + n) = g.twists.areaTwist x + n := by
  refine Int.induction_on n (by simp) (fun i ih => ?_) (fun i ih => ?_)
  · have := g.twists.areaTwist_add_one (x + ((i : ℤ) : ℝ)); push_cast at ih this ⊢
    rw [← add_assoc, this, ih]; ring
  · have := g.twists.areaTwist_add_one (x + ((-(i : ℤ) - 1 : ℤ) : ℝ)); push_cast at ih this ⊢
    rw [show x + (-(i : ℝ) - 1) + 1 = x + -(i : ℝ) by ring, ih] at this
    linear_combination -this

theorem exp_pi_mul_add_int_mul_I (β : ℝ) (n : ℤ) :
    exp (π * ((β + n : ℝ) : ℂ) * I) = (-1) ^ n * exp (π * (β : ℂ) * I) := by
  rw [show (π : ℂ) * ((β + n : ℝ) : ℂ) * I = π * (β : ℂ) * I + n * (π * I) by push_cast; ring,
    Complex.exp_add, mul_comm, Complex.exp_int_mul, Complex.exp_pi_mul_I]

end MonopoleEquations.ExtendedCoverInjectivity
