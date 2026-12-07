import MonopoleEquations.ThinTubeGluing.DeformationOperatorProperties
import MonopoleEquations.ConnectionsAndCurvature.LeftRightMulDoubleCover
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Set
noncomputable section
namespace MonopoleEquations.ScrewLatticeSymmetry
open PlanarFieldEquations DeckPeriodicTubeSolutions

@[simp] theorem quaternionExpJ_re (a : ℝ) : (quaternionExpJ a).re = Real.cos a := rfl
@[simp] theorem quaternionExpJ_imI (a : ℝ) : (quaternionExpJ a).imI = 0 := rfl
@[simp] theorem quaternionExpJ_imJ (a : ℝ) : (quaternionExpJ a).imJ = Real.sin a := rfl
@[simp] theorem quaternionExpJ_imK (a : ℝ) : (quaternionExpJ a).imK = 0 := rfl

theorem norm_quaternionExpJ (a : ℝ) : ‖quaternionExpJ a‖ = 1 := by
  have h : ‖quaternionExpJ a‖ * ‖quaternionExpJ a‖ = 1 := by
    rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    simp [Real.cos_sq_add_sin_sq]
  have := norm_nonneg (quaternionExpJ a)
  rcases mul_self_eq_one_iff.1 h with h | h
  · exact h
  · linarith

theorem leftRightMulCLM_quaternionExpJ_half_apply (a : ℝ) (v : RealFourSpace) :
    leftRightMulCLM (star (quaternionExpJ (-a / 2))) (star (quaternionExpJ (a / 2))) v = WithLp.toLp 2
      ![Real.cos a * v 0 - Real.sin a * v 2, v 1,
        Real.sin a * v 0 + Real.cos a * v 2, v 3] := by
  obtain ⟨b, rfl⟩ : ∃ b, a = 2 * b := ⟨a / 2, by ring⟩
  have h1 : -(2 * b) / 2 = -b := by ring
  have h2 : 2 * b / 2 = b := by ring
  rw [h1, h2, Real.cos_two_mul', Real.sin_two_mul]
  ext i
  fin_cases i <;>
  simp [leftRightMulCLM, leftRightMulMatrix, quaternionCoords, quaternionBasis, quaternionMk, Fin.sum_univ_four, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul] <;>
  first | ring1 | linear_combination (v.ofLp 1) * Real.cos_sq_add_sin_sq b |
    linear_combination (v.ofLp 3) * Real.cos_sq_add_sin_sq b

theorem complexCoord_ofCoords (u : ℂ) (δ μ : ℝ) : planeComplexCoord (ofCoords u δ μ) = u := by
  apply Complex.ext <;> simp [planeComplexCoord, ofCoords]

theorem screwMotion_apply (L : DeckLattice) (x : RealFourSpace) :
    L.screwMotion x = leftRightMulCLM (star (quaternionExpJ (-thirdTurnAngle / 2))) (star (quaternionExpJ (thirdTurnAngle / 2))) x + WithLp.toLp 2 ![0, L.screwShift, 0, 0] := by
  rw [leftRightMulCLM_quaternionExpJ_half_apply]
  have hc : cubeRootOfUnity.re = Real.cos thirdTurnAngle := by rw [cubeRootOfUnity, Complex.exp_ofReal_mul_I_re]; rfl
  have hs : cubeRootOfUnity.im = Real.sin thirdTurnAngle := by rw [cubeRootOfUnity, Complex.exp_ofReal_mul_I_im]; rfl
  ext i
  fin_cases i <;> simp [DeckLattice.screwMotion, DeckLattice.deckTransform, ofCoords, planeComplexCoord, Complex.mul_re, Complex.mul_im, hc, hs] <;> ring

theorem translation_apply (L : DeckLattice) (x : RealFourSpace) : L.translation x = x + WithLp.toLp 2 ![0, 0, 0, L.translationPeriod] := by
  ext i
  fin_cases i <;> simp [DeckLattice.translation, DeckLattice.deckTransform, ofCoords, planeComplexCoord]

end MonopoleEquations.ScrewLatticeSymmetry
