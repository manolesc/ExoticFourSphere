import MonopoleEquations.ConnectionsAndCurvature.AtlasCovarianceContinuity
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace CutoffEnergyDensityEstimate

section
theorem two_mul_mul_le_mul_sq_add_sq_div {a b δ : ℝ} (hδ : 0 < δ) : 2 * a * b ≤ δ * a ^ 2 + b ^ 2 / δ := by
  have h : 0 ≤ (δ * a - b) ^ 2 / δ := div_nonneg (sq_nonneg _) hδ.le
  have e : (δ * a - b) ^ 2 / δ = δ * a ^ 2 - 2 * a * b + b ^ 2 / δ := by
    field_simp; ring
  linarith

theorem neg_sub_le_of_forall_pos_pointwise_bound {z dz Bn Ψn κn ex k δ R X : ℝ} (hδ : 0 < δ) (hdz : 0 ≤ dz) (hB : 0 ≤ Bn)
    (hΨ : 0 ≤ Ψn) (hκ : 0 ≤ κn) (hex : 0 ≤ ex) (hk : ex ≤ k)
    (hR : -R ≤ ex * (4 * |z| * dz * Bn * Ψn))
    (hX : -X ≤ ex * (z ^ 2 * (4 * κn ^ 2 * Ψn ^ 2 + 16 * κn * Bn * Ψn))) :
    -R - X ≤ k * (2 * δ * (z ^ 2 * Bn ^ 2) + (4 + 64 / δ) * ((dz ^ 2 + z ^ 2 * κn ^ 2) * Ψn ^ 2)) := by
  have hz2 : |z| ^ 2 = z ^ 2 := sq_abs z
  have Y1 := two_mul_mul_le_mul_sq_add_sq_div (a := |z| * Bn) (b := 2 * dz * Ψn) hδ
  have Y2 := two_mul_mul_le_mul_sq_add_sq_div (a := |z| * Bn) (b := 8 * |z| * κn * Ψn) hδ
  have e1 : 2 * (|z| * Bn) * (2 * dz * Ψn) = 4 * |z| * dz * Bn * Ψn := by ring
  have e2 : 2 * (|z| * Bn) * (8 * |z| * κn * Ψn) = z ^ 2 * (16 * κn * Bn * Ψn) := by
    rw [← hz2]; ring
  have e3 : δ * (|z| * Bn) ^ 2 = δ * (z ^ 2 * Bn ^ 2) := by rw [mul_pow, hz2]
  have e4 : (2 * dz * Ψn) ^ 2 / δ = 4 / δ * (dz ^ 2 * Ψn ^ 2) := by ring
  have e5 : (8 * |z| * κn * Ψn) ^ 2 / δ = 64 / δ * (z ^ 2 * κn ^ 2 * Ψn ^ 2) := by
    rw [← hz2]; ring
  rw [e1, e3, e4] at Y1
  rw [e2, e3, e5] at Y2
  have hd : 0 ≤ 4 / δ := by positivity
  have hd' : 0 ≤ 64 / δ := by positivity
  have T0 : 0 ≤ 2 * δ * (z ^ 2 * Bn ^ 2) + (4 + 64 / δ) * ((dz ^ 2 + z ^ 2 * κn ^ 2) * Ψn ^ 2) := by
    positivity
  have S : 4 * |z| * dz * Bn * Ψn + z ^ 2 * (4 * κn ^ 2 * Ψn ^ 2 + 16 * κn * Bn * Ψn) ≤
      2 * δ * (z ^ 2 * Bn ^ 2) + (4 + 64 / δ) * ((dz ^ 2 + z ^ 2 * κn ^ 2) * Ψn ^ 2) := by
    have h1 : 4 / δ * (dz ^ 2 * Ψn ^ 2) ≤ (4 + 64 / δ) * (dz ^ 2 * Ψn ^ 2) :=
      mul_le_mul_of_nonneg_right (by
        have : 4 / δ ≤ 64 / δ := div_le_div_of_nonneg_right (by norm_num) hδ.le
        linarith) (by positivity)
    have h2 : 0 ≤ 4 / δ * (z ^ 2 * κn ^ 2 * Ψn ^ 2) := by positivity
    nlinarith
  have := mul_le_mul_of_nonneg_left S hex
  have := mul_le_mul_of_nonneg_right hk T0
  nlinarith

theorem neg_sub_sub_le_neg_quarter_add {z dz Bn Ψn κn R E0 : ℝ} (hdz : 0 ≤ dz) (hB : 0 ≤ Bn) (hΨ : 0 ≤ Ψn) (hκ : 0 ≤ κn)
    (hR : |R| ≤ 2 * |z| * dz * Bn * Ψn) (hE : |E0| ≤ 8 * z ^ 2 * κn * Bn * Ψn) :
    -R - E0 - 1 / 2 * (z ^ 2 * Bn ^ 2) ≤
      -(1 / 4) * (z ^ 2 * Bn ^ 2) + 128 * ((dz ^ 2 + z ^ 2 * κn ^ 2) * Ψn ^ 2) := by
  have hz2 : |z| ^ 2 = z ^ 2 := sq_abs z
  have h8 : (0 : ℝ) < 1 / 8 := by norm_num
  have Y1 := two_mul_mul_le_mul_sq_add_sq_div (a := |z| * Bn) (b := dz * Ψn) h8
  have Y2 := two_mul_mul_le_mul_sq_add_sq_div (a := |z| * Bn) (b := 4 * |z| * κn * Ψn) h8
  have e1 : 2 * (|z| * Bn) * (dz * Ψn) = 2 * |z| * dz * Bn * Ψn := by ring
  have e2 : 2 * (|z| * Bn) * (4 * |z| * κn * Ψn) = 8 * z ^ 2 * κn * Bn * Ψn := by
    rw [← hz2]; ring
  have e3 : 1 / 8 * (|z| * Bn) ^ 2 = 1 / 8 * (z ^ 2 * Bn ^ 2) := by rw [mul_pow, hz2]
  have e4 : (dz * Ψn) ^ 2 / (1 / 8) = 8 * (dz ^ 2 * Ψn ^ 2) := by ring
  have e5 : (4 * |z| * κn * Ψn) ^ 2 / (1 / 8) = 128 * (z ^ 2 * κn ^ 2 * Ψn ^ 2) := by
    rw [← hz2]; ring
  rw [e1, e3, e4] at Y1
  rw [e2, e3, e5] at Y2
  have a1 := neg_abs_le R
  have a2 := neg_abs_le E0
  have : 0 ≤ dz ^ 2 * Ψn ^ 2 := by positivity
  nlinarith

theorem le_mul_add_of_forall_pos_le {IW IB IQ E ε : ℝ} (hE : 1 ≤ E) (hB : 0 ≤ IB) (hQ : 0 ≤ IQ) (hε : 0 < ε)
    (h : ∀ δ, 0 < δ → IW ≤ E * (2 * δ * IB + (4 + 64 / δ) * IQ)) :
    IW ≤ ε * IB + 128 * (1 + ε⁻¹) * E ^ 2 * IQ := by
  have hE0 : 0 < E := by linarith
  have h1 := h (ε / (2 * E)) (by positivity)
  have e : E * (2 * (ε / (2 * E)) * IB + (4 + 64 / (ε / (2 * E))) * IQ) =
      ε * IB + (4 * E + 128 * E ^ 2 / ε) * IQ := by
    field_simp; ring
  rw [e] at h1
  have h2 : 4 * E + 128 * E ^ 2 / ε ≤ 128 * (1 + ε⁻¹) * E ^ 2 := by
    have : 128 * (1 + ε⁻¹) * E ^ 2 = 128 * E ^ 2 + 128 * E ^ 2 / ε := by
      field_simp
    rw [this]; nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h2 hQ]
end

end CutoffEnergyDensityEstimate
end MonopoleEquations
