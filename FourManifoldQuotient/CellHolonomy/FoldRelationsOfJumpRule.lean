import FourManifoldQuotient.CellHolonomy.ArcAroundNegOne
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

open Set unitInterval

namespace FourManifoldQuotient
namespace FoldJumpHolonomy

variable {G : Type} [Group G]

theorem foldJump_add_two_pi (ε : ℝ) (h : ℂ × Circle × ℝ → G) (w : ℂ) (a : ℝ) :
    foldJump ε h w (a + 2 * Real.pi) = foldJump ε h w a := by
  simp only [foldJump, tubePoint]
  rw [show a + 2 * Real.pi + Real.pi = (a + Real.pi) + 2 * Real.pi by ring,
    Circle.exp_add_two_pi, Circle.exp_add_two_pi]

theorem tubePoint_pi_add_pi (ε : ℝ) (w : ℂ) : tubePoint ε w (Real.pi + Real.pi) = tubePoint ε w 0 := by
  simp only [tubePoint]
  rw [show Real.pi + Real.pi = 0 + 2 * Real.pi by ring, Circle.exp_add_two_pi]

theorem lowerIntervalCorrection_of_im_neg (α β : G) {z : ℂ} (h : z.im < 0) : lowerIntervalCorrection α β z = 1 := by simp [lowerIntervalCorrection, h]
theorem lowerIntervalCorrection_neg_three (α β : G) : lowerIntervalCorrection α β (-3) = α⁻¹ := by norm_num [lowerIntervalCorrection]
theorem lowerIntervalCorrection_zero (α β : G) : lowerIntervalCorrection α β 0 = 1 := by simp [lowerIntervalCorrection]
theorem lowerIntervalCorrection_three (α β : G) : lowerIntervalCorrection α β 3 = β := by norm_num [lowerIntervalCorrection]

theorem neg_three_mem_midFaceBaseRegion : (-3 : ℂ) ∈ midFaceBaseRegion := by apply mem_midFaceBaseRegion_of_sq_bounds <;> simp <;> norm_num

theorem foldRelations_of_foldJumpRule {K : Holonomy ↥(pantsTube verticalTubeRadius) G} {α β μ : G} (hK : IsPantsTable K α β μ) {ε c : ℝ}
    {h : ℂ × Circle × ℝ → G} (hJ : FoldJumpRule K ε c h) (hε0 : 0 < ε) (hε : ε < 1 / 10)
    (hc : c < 1) :
    FoldRelations (foldJump ε h (-3) 0) α β μ ∧ ∀ w : ℂ, ‖w + 1‖ = 2 → w.re ≤ c →
      (foldJump ε h w 0 = foldJump ε h (-3) 0 ∨ foldJump ε h w 0 = α⁻¹ * foldJump ε h (-3) 0 * α) := by
  have hp := Real.pi_pos
  have hU : ∀ b : ℝ, (b = -3 ∨ b = 0 ∨ b = 3) →
      foldJump ε h ((b : ℝ) : ℂ) 0 = foldJump ε h (((2 : ℝ) : ℂ) * Complex.I) 0 := by
    intro b hb
    have := pow_angleTurns_add_pi_eq_of_im_nonneg hK hJ hε0 hε hc (complexSegment (((2 : ℝ) : ℂ) * Complex.I) (b : ℂ)) 0 0
      (fun t => Or.inl (complexSegment_mem_midFaceBaseRegion 2 b (Or.inl rfl) hb t)) (complexSegment_two_mul_I_im_nonneg b)
    rw [complexSegment_zero, complexSegment_one, angleTurns_realSegment_self, angleTurns_realSegment_self] at this
    simp only [zpow_zero, mul_one] at this
    exact (inv_mul_eq_one.mp this.symm).symm
  have hneg : ((((-2 : ℝ) : ℂ)) * Complex.I).im < 0 := by simp
  have hL : ∀ b : ℝ, (b = -3 ∨ b = 0 ∨ b = 3) →
      (lowerIntervalCorrection α β (conjFractionalLinear (b : ℂ))) = (foldJump ε h (((-2 : ℝ) : ℂ) * Complex.I) 0)⁻¹ *
        lowerIntervalCorrection α β (b : ℂ) * foldJump ε h (b : ℂ) 0 := by
    intro b hb
    have := pow_angleTurns_add_pi_eq_of_im_nonpos hK hJ hε0 hε hc (complexSegment (((-2 : ℝ) : ℂ) * Complex.I) (b : ℂ)) 0 0
      (fun t => Or.inl (complexSegment_mem_midFaceBaseRegion (-2) b (Or.inr rfl) hb t)) (complexSegment_neg_two_mul_I_im_nonpos b)
    rw [complexSegment_zero, complexSegment_one, angleTurns_realSegment_self, angleTurns_realSegment_self, lowerIntervalCorrection_of_im_neg α β hneg,
      lowerIntervalCorrection_of_im_neg α β (conjFractionalLinear_im_neg hneg)] at this
    simpa [mul_assoc] using this
  have e3 : (((-3 : ℝ) : ℂ)) = -3 := by push_cast; ring
  have e0 : (((0 : ℝ) : ℂ)) = 0 := by simp
  have e3' : (((3 : ℝ) : ℂ)) = 3 := by push_cast; ring
  set j := foldJump ε h (-3) 0 with hj
  set L := foldJump ε h (((-2 : ℝ) : ℂ) * Complex.I) 0
  have hUm3 := hU (-3) (Or.inl rfl)
  have hU0 := hU 0 (Or.inr (Or.inl rfl))
  have hU3 := hU 3 (Or.inr (Or.inr rfl))
  rw [e3] at hUm3
  rw [e0] at hU0
  rw [e3'] at hU3
  have j0 : foldJump ε h 0 0 = j := by rw [hU0, ← hUm3]
  have j3 : foldJump ε h 3 0 = j := by rw [hU3, ← hUm3]
  have hLm3 := hL (-3) (Or.inl rfl)
  have hL0 := hL 0 (Or.inr (Or.inl rfl))
  have hL3 := hL 3 (Or.inr (Or.inr rfl))
  rw [e3, conjFractionalLinear_neg_three, lowerIntervalCorrection_neg_three, ← hj] at hLm3
  rw [e0, conjFractionalLinear_zero, lowerIntervalCorrection_three, lowerIntervalCorrection_zero, j0, mul_one] at hL0
  rw [e3', conjFractionalLinear_three, lowerIntervalCorrection_three, lowerIntervalCorrection_zero, j3] at hL3
  have hLi : L⁻¹ = β * j⁻¹ := eq_mul_inv_of_mul_eq hL0.symm
  rw [hLi] at hLm3 hL3
  have hconst : ∀ t : I, IsFoldBase c ((ContinuousMap.const I (-3 : ℂ)) t) := fun t => Or.inl neg_three_mem_midFaceBaseRegion
  have hconst' : ∀ t : I, 0 ≤ ((ContinuousMap.const I (-3 : ℂ)) t).im := fun t => by simp
  have hμ := pow_angleTurns_add_pi_eq_of_im_nonneg hK hJ hε0 hε hc (ContinuousMap.const I (-3 : ℂ)) 0 (2 * Real.pi) hconst hconst'
  rw [ContinuousMap.const_apply, ContinuousMap.const_apply, angleTurns_realSegment, angleTurns_realSegment,
    floor_div_two_pi_eq_of_mem_Ico ((2 * Real.pi) + Real.pi) 1 (by push_cast; linarith) (by push_cast; linarith),
    floor_div_two_pi_eq_of_mem_Ico (0 + Real.pi) 0 (by push_cast; linarith) (by push_cast; linarith),
    floor_div_two_pi_eq_of_mem_Ico (2 * Real.pi) 1 (by push_cast; linarith) (by push_cast; linarith),
    floor_div_two_pi_eq_of_mem_Ico 0 0 (by push_cast; linarith) (by push_cast; linarith),
    show (2 * Real.pi) = 0 + 2 * Real.pi by ring, foldJump_add_two_pi, ← hj] at hμ
  simp only [sub_zero, zpow_one] at hμ
  have hjj := pow_angleTurns_add_pi_eq_of_im_nonneg hK hJ hε0 hε hc (ContinuousMap.const I (-3 : ℂ)) 0 Real.pi hconst hconst'
  rw [ContinuousMap.const_apply, ContinuousMap.const_apply, angleTurns_realSegment, angleTurns_realSegment,
    floor_div_two_pi_eq_of_mem_Ico (Real.pi + Real.pi) 1 (by push_cast; linarith) (by push_cast; linarith),
    floor_div_two_pi_eq_of_mem_Ico (0 + Real.pi) 0 (by push_cast; linarith) (by push_cast; linarith),
    floor_div_two_pi_eq_of_mem_Ico Real.pi 0 (by push_cast; linarith) (by push_cast; linarith),
    floor_div_two_pi_eq_of_mem_Ico 0 0 (by push_cast; linarith) (by push_cast; linarith), ← hj] at hjj
  have hjpi : foldJump ε h (-3) Real.pi = j⁻¹ := by
    rw [hj]; simp only [foldJump, conjFractionalLinear_neg_three, tubePoint_pi_add_pi, zero_add, mul_inv_rev, inv_inv]
  rw [hjpi] at hjj
  simp only [sub_zero, zpow_one, zpow_zero, mul_one] at hjj
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · calc j⁻¹ * α * j = (β⁻¹ * (β * j⁻¹ * α⁻¹ * j))⁻¹ := by group
      _ = α * β := by rw [← hLm3]; group
  · calc j⁻¹ * β * j = β⁻¹ * (β * j⁻¹ * β * j) := by group
      _ = β⁻¹ := by
        have : β * j⁻¹ * β * j = 1 := by simpa [mul_assoc] using hL3.symm
        rw [this, mul_one]
  · exact hμ.symm
  · rw [hjj, mul_inv_rev, inv_inv]
  · intro w hw hre
    by_cases him : 0 ≤ w.im
    · left
      have := pow_angleTurns_add_pi_eq_of_im_nonneg hK hJ hε0 hε hc (arcAroundNegOne Real.pi (Complex.arg (w + 1))) 0 0
        (fun t => Or.inr ⟨norm_arcAroundNegOne_add_one _ _ t, (arcAroundNegOne_pi_im_nonneg_and_re_le hw him t).2.trans hre⟩) (fun t => (arcAroundNegOne_pi_im_nonneg_and_re_le hw him t).1)
      rw [arcAroundNegOne_zero_eq_neg_three _ _ (Or.inl rfl), arcAroundNegOne_arg_one _ hw, angleTurns_realSegment_self, angleTurns_realSegment_self] at this
      simp only [zpow_zero, mul_one] at this
      exact (inv_mul_eq_one.mp this.symm).symm
    · right
      push Not at him
      have := pow_angleTurns_add_pi_eq_of_im_nonpos hK hJ hε0 hε hc (arcAroundNegOne (-Real.pi) (Complex.arg (w + 1))) 0 0
        (fun t => Or.inr ⟨norm_arcAroundNegOne_add_one _ _ t, (arcAroundNegOne_neg_pi_im_nonpos_and_re_le hw him t).2.trans hre⟩)
        (fun t => (arcAroundNegOne_neg_pi_im_nonpos_and_re_le hw him t).1)
      rw [arcAroundNegOne_zero_eq_neg_three _ _ (Or.inr rfl), arcAroundNegOne_arg_one _ hw, angleTurns_realSegment_self, angleTurns_realSegment_self, conjFractionalLinear_neg_three,
        conjFractionalLinear_eq_self_of_norm_add_one_eq_two hw, lowerIntervalCorrection_neg_three, lowerIntervalCorrection_of_im_neg α β him, ← hj] at this
      simp only [zpow_zero, mul_one, inv_inv] at this
      calc foldJump ε h w 0 = α⁻¹ * (j * (j⁻¹ * α * foldJump ε h w 0)) := by group
        _ = α⁻¹ * j * α := by rw [← this]; group

end FoldJumpHolonomy
end FourManifoldQuotient
