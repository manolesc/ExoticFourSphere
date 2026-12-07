import FourManifoldQuotient.TubeShearCutoffs.CutoffShearAndTubeProperties

open scoped Manifold ContDiff Topology
open Set Metric Complex

noncomputable section
namespace FourManifoldQuotient
namespace HorizontalTubeCorners

lemma pair_eq_deckInvolution_iff {x x' z z' : ℂ} (hz' : 2 - z' ≠ 0) :
    ((x, 2 / (2 - z)) : ComplexTwoSpace) = deckInvolution (x', 2 / (2 - z')) ↔ x = x' ∧ 2 * x + z' = 2 - z := by
  simp only [deckInvolution, Prod.mk.injEq]
  constructor
  · rintro ⟨rfl, h⟩
    refine ⟨rfl, ?_⟩
    have e : (1 + x) * (2 / (2 - z')) - 1 = (2 * x + z') / (2 - z') := by
      field_simp; ring
    rw [e, div_div_div_cancel_right₀ hz'] at h
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_right_inj' two_ne_zero, inv_inj] at h
    exact h.symm
  · rintro ⟨rfl, h⟩
    refine ⟨rfl, ?_⟩
    have e : (1 + x) * (2 / (2 - z')) - 1 = (2 * x + z') / (2 - z') := by
      field_simp; ring
    rw [e, div_div_div_cancel_right₀ hz', h]

end HorizontalTubeCorners
end FourManifoldQuotient
