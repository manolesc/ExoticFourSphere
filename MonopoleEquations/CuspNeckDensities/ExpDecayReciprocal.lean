import MonopoleEquations.CuspNeckDensities.ParametrizedBaseCharts
open scoped ContDiff Topology Real Polynomial
open Metric Set Filter
noncomputable section
namespace MonopoleEquations.ThickCothRegionCharts

def expDecayReciprocal (a A τ : ℝ) : ℝ := (2 * a * Real.exp (-τ - 1) + 2 * A)⁻¹
def expDecayReciprocalInv (a A σ : ℝ) : ℝ := -1 - Real.log ((σ⁻¹ - 2 * A) / (2 * a))

variable {a A : ℝ}

theorem lt_expDecayReciprocal_denominator (ha : 0 < a) (_hA : 0 < A) (τ : ℝ) : 2 * A < 2 * a * Real.exp (-τ - 1) + 2 * A := by
  have := Real.exp_pos (-τ - 1); nlinarith [mul_pos ha this]

theorem expDecayReciprocal_pos (ha : 0 < a) (hA : 0 < A) (τ : ℝ) : 0 < expDecayReciprocal a A τ :=
  inv_pos.2 (by linarith [lt_expDecayReciprocal_denominator ha hA τ])

theorem expDecayReciprocal_le_inv (ha : 0 < a) (hA : 0 < A) (τ : ℝ) : expDecayReciprocal a A τ ≤ (2 * A)⁻¹ :=
  inv_anti₀ (by linarith) (lt_expDecayReciprocal_denominator ha hA τ).le

theorem expDecayReciprocalInv_expDecayReciprocal (ha : 0 < a) (τ : ℝ) : expDecayReciprocalInv a A (expDecayReciprocal a A τ) = τ := by
  unfold expDecayReciprocalInv expDecayReciprocal
  rw [inv_inv]
  have : (2 * a * Real.exp (-τ - 1) + 2 * A - 2 * A) / (2 * a) = Real.exp (-τ - 1) := by field_simp; ring
  rw [this, Real.log_exp]; ring

theorem expDecayReciprocal_le_of_le (ha : 0 < a) (hA : 0 < A) {τ τ' : ℝ} (h : τ ≤ τ') : expDecayReciprocal a A τ ≤ expDecayReciprocal a A τ' := by
  unfold expDecayReciprocal
  apply inv_anti₀ (by linarith [lt_expDecayReciprocal_denominator ha hA τ'])
  have : Real.exp (-τ' - 1) ≤ Real.exp (-τ - 1) := Real.exp_le_exp.2 (by linarith)
  nlinarith

theorem contDiff_expDecayReciprocal (ha : 0 < a) (hA : 0 < A) : ContDiff ℝ ∞ (expDecayReciprocal a A) := by
  unfold expDecayReciprocal
  apply ContDiff.inv (by fun_prop)
  intro τ; linarith [lt_expDecayReciprocal_denominator ha hA τ]

theorem hasDerivAt_expDecayReciprocal (ha : 0 < a) (hA : 0 < A) (τ : ℝ) :
    HasDerivAt (expDecayReciprocal a A) (expDecayReciprocal a A τ - 2 * A * expDecayReciprocal a A τ ^ 2) τ := by
  have hd : 2 * a * Real.exp (-τ - 1) + 2 * A ≠ 0 := by linarith [lt_expDecayReciprocal_denominator ha hA τ]
  have h1 : HasDerivAt (fun τ : ℝ => 2 * a * Real.exp (-τ - 1) + 2 * A) (2 * a * (Real.exp (-τ - 1) * (-1))) τ := by
    have h0 : HasDerivAt (fun τ : ℝ => -τ - 1) (-1) τ := ((hasDerivAt_id τ).neg).sub_const 1
    exact ((h0.exp).const_mul (2 * a)).add_const (2 * A)
  have h2 := h1.inv hd
  have e : expDecayReciprocal a A τ - 2 * A * expDecayReciprocal a A τ ^ 2 =
      -(2 * a * (Real.exp (-τ - 1) * (-1))) / (2 * a * Real.exp (-τ - 1) + 2 * A) ^ 2 := by
    unfold expDecayReciprocal
    field_simp
    ring
  rw [e]
  exact h2

noncomputable def iteratedDerivPolynomial (A : ℝ) : ℕ → ℝ[X]
  | 0 => Polynomial.X
  | n + 1 => Polynomial.derivative (iteratedDerivPolynomial A n) * (Polynomial.X - Polynomial.C (2 * A) * Polynomial.X ^ 2)

theorem iteratedDeriv_expDecayReciprocal (ha : 0 < a) (hA : 0 < A) (n : ℕ) :
    iteratedDeriv n (expDecayReciprocal a A) = fun τ => (iteratedDerivPolynomial A n).eval (expDecayReciprocal a A τ) := by
  induction n with
  | zero => simp [iteratedDerivPolynomial]
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    ext τ
    have h := ((iteratedDerivPolynomial A n).hasDerivAt (expDecayReciprocal a A τ)).comp τ (hasDerivAt_expDecayReciprocal ha hA τ)
    rw [show (fun τ => (iteratedDerivPolynomial A n).eval (expDecayReciprocal a A τ)) = (fun x => (iteratedDerivPolynomial A n).eval x) ∘ expDecayReciprocal a A from rfl, h.deriv]
    simp [iteratedDerivPolynomial]

theorem exists_norm_iteratedFDeriv_expDecayReciprocal_le (ha : 0 < a) (hA : 0 < A) (N : ℕ) : ∃ K : ℝ, ∀ j ≤ N, ∀ τ, ‖iteratedFDeriv ℝ j (expDecayReciprocal a A) τ‖ ≤ K := by
  induction N with
  | zero =>
    refine ⟨(2 * A)⁻¹, fun j hj τ => ?_⟩
    obtain rfl : j = 0 := by omega
    rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (expDecayReciprocal_pos ha hA τ).le]
    exact expDecayReciprocal_le_inv ha hA τ
  | succ N ih =>
    obtain ⟨K, hK⟩ := ih
    obtain ⟨K', hK'⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := (2 * A)⁻¹)).exists_bound_of_continuousOn
      (f := fun x => (iteratedDerivPolynomial A (N + 1)).eval x) (iteratedDerivPolynomial A (N + 1)).continuous.continuousOn
    refine ⟨max K K', fun j hj τ => ?_⟩
    rcases Nat.lt_or_ge j (N + 1) with h | h
    · exact (hK j (by omega) τ).trans (le_max_left _ _)
    · obtain rfl : j = N + 1 := by omega
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_expDecayReciprocal ha hA]
      exact (hK' _ ⟨(expDecayReciprocal_pos ha hA τ).le, expDecayReciprocal_le_inv ha hA τ⟩).trans (le_max_right _ _)

end MonopoleEquations.ThickCothRegionCharts
