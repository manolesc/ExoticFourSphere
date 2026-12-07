import FourManifoldQuotient.EtaleQuotientGluing.GluedClosedManifold

open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex

noncomputable section
namespace FourManifoldQuotient.LogNormEstimates

lemma logNorm_mul {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) : logNorm (a * b) = logNorm a + logNorm b := by
  simp only [logNorm, norm_mul]
  exact Real.log_mul (norm_ne_zero_iff.2 ha) (norm_ne_zero_iff.2 hb)

lemma logNorm_inv (a : ℂ) : logNorm a⁻¹ = -logNorm a := by simp [logNorm]

lemma norm_sub_one_le_of_norm_localCoordAtOne_le {w : ℂ} (h : ‖localCoordAtOne w‖ ≤ 1 / 2) (h0 : localCoordAtOne w ≠ 0) : ‖w - 1‖ ≤ 2 * ‖localCoordAtOne w‖ := by
  have hw : w + 1 ≠ 0 := by
    intro e; apply h0; simp [localCoordAtOne, e]
  have e : 2 * (w - 1) = localCoordAtOne w * ((w - 1) + 2) := by
    unfold localCoordAtOne; field_simp; ring
  have e2 : 2 * ‖w - 1‖ ≤ ‖localCoordAtOne w‖ * (‖w - 1‖ + 2) := by
    have : ‖2 * (w - 1)‖ = 2 * ‖w - 1‖ := by simp
    rw [← this, e, norm_mul]
    gcongr
    simpa using norm_add_le (w - 1) 2
  have := norm_nonneg (w - 1); have := norm_nonneg (localCoordAtOne w)
  nlinarith

lemma one_sub_lt_norm_and_norm_lt_one_add {w : ℂ} {c : ℝ} (h : ‖w - 1‖ < c) : 1 - c < ‖w‖ ∧ ‖w‖ < 1 + c := by
  have := abs_norm_sub_norm_le w 1
  rw [norm_one] at this
  constructor <;> linarith [abs_lt.1 (lt_of_le_of_lt this h)]

end FourManifoldQuotient.LogNormEstimates
