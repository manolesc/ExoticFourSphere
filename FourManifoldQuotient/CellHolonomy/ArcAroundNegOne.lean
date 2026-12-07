import FourManifoldQuotient.CellHolonomy.FoldJumpPaths

open Set unitInterval

namespace FourManifoldQuotient
namespace FoldJumpHolonomy

theorem complexSegment_mem_midFaceBaseRegion (s b : ℝ) (hs : s = 2 ∨ s = -2) (hb : b = -3 ∨ b = 0 ∨ b = 3) (t : I) :
    complexSegment ((s : ℂ) * Complex.I) (b : ℂ) t ∈ midFaceBaseRegion := by
  have h0 := t.2.1
  have h1 := t.2.2
  have hre : (complexSegment ((s : ℂ) * Complex.I) (b : ℂ) t).re = t * b := by rw [complexSegment_re]; simp
  have him : (complexSegment ((s : ℂ) * Complex.I) (b : ℂ) t).im = s * (1 - t) := by rw [complexSegment_im]; simp; ring
  apply mem_midFaceBaseRegion_of_sq_bounds <;> rw [hre, him] <;>
    rcases hs with rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    nlinarith [sq_nonneg (13 * (t : ℝ) - 7), sq_nonneg (13 * (t : ℝ) - 1), sq_nonneg ((t : ℝ))]

theorem complexSegment_two_mul_I_im_nonneg (b : ℝ) (t : I) : 0 ≤ (complexSegment ((2 : ℝ) * Complex.I) (b : ℂ) t).im := by
  rw [complexSegment_im]; simp; nlinarith [t.2.2]

theorem complexSegment_neg_two_mul_I_im_nonpos (b : ℝ) (t : I) : (complexSegment ((-2 : ℝ) * Complex.I) (b : ℂ) t).im ≤ 0 := by
  rw [complexSegment_im]; simp; nlinarith [t.2.2]

theorem floor_div_two_pi_eq_of_mem_Ico (x : ℝ) (n : ℤ) (h1 : (n : ℝ) * (2 * Real.pi) ≤ x) (h2 : x < ((n : ℝ) + 1) * (2 * Real.pi)) :
    ⌊x / (2 * Real.pi)⌋ = n := by
  have hp : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
  rw [Int.floor_eq_iff]
  constructor
  · rw [le_div_iff₀ hp]; exact h1
  · rw [div_lt_iff₀ hp]; exact h2

theorem angleTurns_realSegment_self (a : ℝ) : angleTurns (realSegment a a) = 0 := by rw [angleTurns_realSegment]; simp

noncomputable def arcAroundNegOne (φ0 φ1 : ℝ) : C(I, ℂ) :=
  ⟨fun t => -1 + 2 * Complex.exp (((φ0 + (t : ℝ) * (φ1 - φ0) : ℝ) : ℂ) * Complex.I), by fun_prop⟩

theorem arcAroundNegOne_re (φ0 φ1 : ℝ) (t : I) :
    (arcAroundNegOne φ0 φ1 t).re = -1 + 2 * Real.cos (φ0 + t * (φ1 - φ0)) := by
  simp only [arcAroundNegOne, ContinuousMap.coe_mk]
  rw [Complex.add_re, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  simp

theorem arcAroundNegOne_im (φ0 φ1 : ℝ) (t : I) :
    (arcAroundNegOne φ0 φ1 t).im = 2 * Real.sin (φ0 + t * (φ1 - φ0)) := by
  simp only [arcAroundNegOne, ContinuousMap.coe_mk]
  rw [Complex.add_im, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  simp

theorem norm_arcAroundNegOne_add_one (φ0 φ1 : ℝ) (t : I) : ‖arcAroundNegOne φ0 φ1 t + 1‖ = 2 := by
  simp only [arcAroundNegOne, ContinuousMap.coe_mk]
  rw [show -1 + 2 * Complex.exp (((φ0 + (t : ℝ) * (φ1 - φ0) : ℝ) : ℂ) * Complex.I) + 1 =
    2 * Complex.exp (((φ0 + (t : ℝ) * (φ1 - φ0) : ℝ) : ℂ) * Complex.I) by ring, norm_mul,
    Complex.norm_exp_ofReal_mul_I]
  simp

theorem arcAroundNegOne_zero_eq_neg_three (φ0 φ1 : ℝ) (h : φ0 = Real.pi ∨ φ0 = -Real.pi) : arcAroundNegOne φ0 φ1 0 = -3 := by
  apply Complex.ext
  · rw [arcAroundNegOne_re]; rcases h with rfl | rfl <;> simp <;> norm_num
  · rw [arcAroundNegOne_im]; rcases h with rfl | rfl <;> simp

theorem arcAroundNegOne_arg_one {w : ℂ} (φ0 : ℝ) (hw : ‖w + 1‖ = 2) : arcAroundNegOne φ0 (Complex.arg (w + 1)) 1 = w := by
  simp only [arcAroundNegOne, ContinuousMap.coe_mk]
  have := Complex.norm_mul_exp_arg_mul_I (w + 1)
  rw [hw] at this
  simp only [Set.Icc.coe_one, one_mul, add_sub_cancel]
  push_cast at this ⊢
  linear_combination this

theorem arcAroundNegOne_pi_im_nonneg_and_re_le {w : ℂ} (hw : ‖w + 1‖ = 2) (him : 0 ≤ w.im) (t : I) :
    0 ≤ (arcAroundNegOne Real.pi (Complex.arg (w + 1)) t).im ∧
      (arcAroundNegOne Real.pi (Complex.arg (w + 1)) t).re ≤ w.re := by
  have h0 := t.2.1
  have h1 := t.2.2
  have ha0 : 0 ≤ Complex.arg (w + 1) := Complex.arg_nonneg_iff.mpr (by simpa using him)
  have hap := Complex.arg_le_pi (w + 1)
  have hl : Complex.arg (w + 1) ≤ Real.pi + t * (Complex.arg (w + 1) - Real.pi) := by nlinarith
  have hu : Real.pi + t * (Complex.arg (w + 1) - Real.pi) ≤ Real.pi := by nlinarith
  constructor
  · rw [arcAroundNegOne_im]
    have := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hu
    linarith
  · have e := congrArg Complex.re (arcAroundNegOne_arg_one Real.pi hw)
    rw [← e, arcAroundNegOne_re, arcAroundNegOne_re]
    have := Real.cos_le_cos_of_nonneg_of_le_pi ha0 hu hl
    simp only [Set.Icc.coe_one, one_mul, add_sub_cancel]
    linarith

theorem arcAroundNegOne_neg_pi_im_nonpos_and_re_le {w : ℂ} (hw : ‖w + 1‖ = 2) (him : w.im < 0) (t : I) :
    (arcAroundNegOne (-Real.pi) (Complex.arg (w + 1)) t).im ≤ 0 ∧
      (arcAroundNegOne (-Real.pi) (Complex.arg (w + 1)) t).re ≤ w.re := by
  have h0 := t.2.1
  have h1 := t.2.2
  have ha0 : Complex.arg (w + 1) < 0 := Complex.arg_neg_iff.mpr (by simpa using him)
  have hap := Complex.neg_pi_lt_arg (w + 1)
  have hl : -Real.pi + t * (Complex.arg (w + 1) - -Real.pi) ≤ Complex.arg (w + 1) := by nlinarith
  have hu : -Real.pi ≤ -Real.pi + t * (Complex.arg (w + 1) - -Real.pi) := by nlinarith
  constructor
  · rw [arcAroundNegOne_im]
    have := Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) hu
    linarith
  · have e := congrArg Complex.re (arcAroundNegOne_arg_one (-Real.pi) hw)
    rw [← e, arcAroundNegOne_re, arcAroundNegOne_re]
    have := Real.cos_le_cos_of_nonneg_of_le_pi (x := -Complex.arg (w + 1))
      (y := -(-Real.pi + t * (Complex.arg (w + 1) - -Real.pi))) (by linarith) (by linarith)
      (by linarith)
    rw [Real.cos_neg, Real.cos_neg] at this
    simp only [Set.Icc.coe_one, one_mul, add_sub_cancel]
    linarith

variable {G : Type} [Group G]

theorem pow_angleTurns_add_pi_eq_of_im_nonneg {K : Holonomy ↥(pantsTube verticalTubeRadius) G} {α β μ : G} (hK : IsPantsTable K α β μ) {ε c : ℝ}
    {h : ℂ × Circle × ℝ → G} (hJ : FoldJumpRule K ε c h)
    (hε0 : 0 < ε) (hε : ε < 1 / 10) (hc : c < 1) (w : C(I, ℂ)) (a b : ℝ)
    (hw : ∀ t, IsFoldBase c (w t)) (hup : ∀ t, 0 ≤ (w t).im) :
    μ ^ angleTurns (realSegment (a + Real.pi) (b + Real.pi)) =
      (foldJump ε h (w 0) a)⁻¹ * μ ^ angleTurns (realSegment a b) * foldJump ε h (w 1) b := by
  obtain ⟨x, y, x', y', δ, δ', hδ, hδ', -, -, -, -, key⟩ := exists_holonomy_fold_eq_foldJump_conj hJ hε0 hε hc w a b hw
  rw [hK.holonomy_eq_of_upperHalfPlane δ (realSegment a b) (fun t => by rw [hδ t]) (fun t => by rw [hδ t]; exact hup t),
    hK.holonomy_eq_of_upperHalfPlane δ' _ (fun t => by rw [hδ' t]) (fun t => by rw [hδ' t]; exact conjFractionalLinear_im_nonneg (hup t))] at key
  exact key

theorem pow_angleTurns_add_pi_eq_of_im_nonpos {K : Holonomy ↥(pantsTube verticalTubeRadius) G} {α β μ : G} (hK : IsPantsTable K α β μ) {ε c : ℝ}
    {h : ℂ × Circle × ℝ → G} (hJ : FoldJumpRule K ε c h)
    (hε0 : 0 < ε) (hε : ε < 1 / 10) (hc : c < 1) (w : C(I, ℂ)) (a b : ℝ)
    (hw : ∀ t, IsFoldBase c (w t)) (hlow : ∀ t, (w t).im ≤ 0) :
    (lowerIntervalCorrection α β (conjFractionalLinear (w 0)))⁻¹ * lowerIntervalCorrection α β (conjFractionalLinear (w 1)) * μ ^ angleTurns (realSegment (a + Real.pi) (b + Real.pi)) =
      (foldJump ε h (w 0) a)⁻¹ * ((lowerIntervalCorrection α β (w 0))⁻¹ * lowerIntervalCorrection α β (w 1) * μ ^ angleTurns (realSegment a b)) *
        foldJump ε h (w 1) b := by
  obtain ⟨x, y, x', y', δ, δ', hδ, hδ', hx, hy, hx', hy', key⟩ := exists_holonomy_fold_eq_foldJump_conj hJ hε0 hε hc w a b hw
  rw [hK.holonomy_eq_of_lowerHalfPlane δ (realSegment a b) (fun t => by rw [hδ t]) (fun t => by rw [hδ t]; exact hlow t),
    hK.holonomy_eq_of_lowerHalfPlane δ' _ (fun t => by rw [hδ' t]) (fun t => by rw [hδ' t]; exact conjFractionalLinear_im_nonpos (hlow t)),
    hx, hy, hx', hy'] at key
  exact key

end FoldJumpHolonomy
end FourManifoldQuotient
