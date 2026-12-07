import FourManifoldQuotient.EtaleQuotientGluing.TubeFaces

open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex

noncomputable section
namespace FourManifoldQuotient
namespace LocalCoordAtOneNorm

lemma logNorm_exp (s θ : ℝ) : logNorm (exp (s + θ * I)) = s := by
  unfold logNorm; rw [Complex.norm_exp]; simp

lemma norm_localCoordAtOne_conj_inv {w : ℂ} (hw : w ≠ 0) : ‖localCoordAtOne (conj w)⁻¹‖ = ‖localCoordAtOne w‖ := by
  have hz : conj w ≠ 0 := by simpa using hw
  have h1 : localCoordAtOne (conj w)⁻¹ = -localCoordAtOne (conj w) := by
    unfold localCoordAtOne
    by_cases h : conj w + 1 = 0
    · have : conj w = -1 := by linear_combination h
      rw [this]; norm_num
    · have h' : (conj w)⁻¹ + 1 ≠ 0 := by
        intro h''; apply h
        have := congrArg (· * conj w) h''
        simp only [add_mul, inv_mul_cancel₀ hz, one_mul, zero_mul] at this
        linear_combination this
      rw [eq_neg_iff_add_eq_zero, div_add_div _ _ h' h, div_eq_zero_iff]; left
      linear_combination 4 * mul_inv_cancel₀ hz
  have h2 : localCoordAtOne (conj w) = conj (localCoordAtOne w) := by simp [localCoordAtOne, map_div₀, map_ofNat]
  rw [h1, norm_neg, h2, Complex.norm_conj]

end LocalCoordAtOneNorm
end FourManifoldQuotient
