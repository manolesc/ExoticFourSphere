import MonopoleEquations.ControlledCharts.CornerWeightedJetBound
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.CornerOverlapCorrection

theorem bounds_of_eq_zero_on_fixedPoints {ρ : RealFourSpace → ℝ} {Q : RealFourSpace →L[ℝ] RealFourSpace} (hQQ : ∀ v, Q (Q v) = Q v) (hQn : ∀ v, ‖Q v‖ ≤ ‖v‖)
    {y : RealFourSpace} {δ C : ℝ} (hcd : ∀ x ∈ ball (0 : RealFourSpace) δ, ContDiffAt ℝ ∞ ρ x)
    (h0 : ∀ x ∈ ball (0 : RealFourSpace) δ, Q x = x → ρ x = 0)
    (hb1 : ∀ x ∈ ball (0 : RealFourSpace) δ, ‖fderiv ℝ ρ x‖ ≤ C) (hb2 : ∀ x ∈ ball (0 : RealFourSpace) δ, ‖fderiv ℝ (fderiv ℝ ρ) x‖ ≤ C)
    (hb3 : ∀ x ∈ ball (0 : RealFourSpace) δ, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ ρ)) x‖ ≤ C) (hy : y ∈ ball (0 : RealFourSpace) δ) :
    |ρ y| ≤ C * ‖y - Q y‖ ∧ (∀ w, |fderiv ℝ ρ y (Q w)| ≤ C * ‖y - Q y‖ * ‖w‖) ∧
      ∀ v w, |fderiv ℝ (fderiv ℝ ρ) y (Q v) (Q w)| ≤ C * ‖y - Q y‖ * ‖v‖ * ‖w‖ := by
  have d0 : ∀ x ∈ ball (0 : RealFourSpace) δ, DifferentiableAt ℝ ρ x := fun x hx =>
    (hcd x hx).differentiableAt (by simp)
  have d1 : ∀ x ∈ ball (0 : RealFourSpace) δ, DifferentiableAt ℝ (fderiv ℝ ρ) x := fun x hx =>
    (contDiffAt_fderiv (hcd x hx)).differentiableAt (by simp)
  have d2 : ∀ x ∈ ball (0 : RealFourSpace) δ, DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ ρ)) x := fun x hx =>
    (contDiffAt_fderiv_fderiv (hcd x hx)).differentiableAt (by simp)
  have z1 : ∀ x ∈ ball (0 : RealFourSpace) δ, Q x = x → ∀ w, fderiv ℝ ρ x (Q w) = 0 := fun x hx hx1 w =>
    fderiv_apply_eq_zero_of_eq_zero_on_fixedPoints hQQ isOpen_ball hx hx1 (d0 x hx) h0 w
  have z2 : ∀ x ∈ ball (0 : RealFourSpace) δ, Q x = x → ∀ v w, fderiv ℝ (fderiv ℝ ρ) x (Q v) (Q w) = 0 := by
    intro x hx hx1 v w
    have hg : HasFDerivAt (fun x => fderiv ℝ ρ x (Q w))
        ((fderiv ℝ (fderiv ℝ ρ) x).flip (Q w)) x := by
      have := (d1 x hx).hasFDerivAt.clm_apply (hasFDerivAt_const (Q w) x)
      simpa using this
    have := fderiv_apply_eq_zero_of_eq_zero_on_fixedPoints (f := fun x => fderiv ℝ ρ x (Q w)) hQQ isOpen_ball hx hx1
      hg.differentiableAt (fun x hx hx1 => z1 x hx hx1 w) v
    rw [hg.fderiv] at this; simpa using this
  obtain ⟨m0, hP⟩ := norm_sub_apply_proj_le_mul_and_mem_ball hQn d0 hb1 hy
  obtain ⟨m1, -⟩ := norm_sub_apply_proj_le_mul_and_mem_ball hQn d1 hb2 hy
  obtain ⟨m2, -⟩ := norm_sub_apply_proj_le_mul_and_mem_ball hQn d2 hb3 hy
  have hP1 : Q (Q y) = Q y := hQQ y
  refine ⟨?_, fun w => ?_, fun v w => ?_⟩
  · rw [h0 _ hP hP1, sub_zero, Real.norm_eq_abs] at m0; exact m0
  · have e : fderiv ℝ ρ y (Q w) = (fderiv ℝ ρ y - fderiv ℝ ρ (Q y)) (Q w) := by
      rw [ContinuousLinearMap.sub_apply, z1 _ hP hP1, sub_zero]
    rw [e, ← Real.norm_eq_abs]
    refine le_trans (ContinuousLinearMap.le_opNorm _ _) ?_
    exact mul_le_mul m1 (hQn w) (norm_nonneg _) (le_trans (norm_nonneg _) m1)
  · have e : fderiv ℝ (fderiv ℝ ρ) y (Q v) (Q w) =
        (fderiv ℝ (fderiv ℝ ρ) y - fderiv ℝ (fderiv ℝ ρ) (Q y)) (Q v) (Q w) := by
      rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.sub_apply, z2 _ hP hP1, sub_zero]
    rw [e, ← Real.norm_eq_abs]
    refine le_trans (ContinuousLinearMap.le_opNorm _ _) ?_
    refine le_trans (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)) ?_
    have h1 := hQn v; have h2 := hQn w
    have : 0 ≤ C * ‖y - Q y‖ := le_trans (norm_nonneg _) m2
    calc ‖fderiv ℝ (fderiv ℝ ρ) y - fderiv ℝ (fderiv ℝ ρ) (Q y)‖ * ‖Q v‖ * ‖Q w‖
        ≤ (C * ‖y - Q y‖) * ‖v‖ * ‖w‖ := by gcongr
      _ = _ := by ring

section
variable [Fact ComplexSecondDerivCalculus]

theorem scaledJetBound_of_eq_zero_on_fixedPoints {ρ : RealFourSpace → ℝ} {Q : RealFourSpace →L[ℝ] RealFourSpace} (hQQ : ∀ v, Q (Q v) = Q v) (hQn : ∀ v, ‖Q v‖ ≤ ‖v‖)
    {y : RealFourSpace} {δ C : ℝ} (hcd : ∀ x ∈ ball (0 : RealFourSpace) δ, ContDiffAt ℝ ∞ ρ x)
    (h0 : ∀ x ∈ ball (0 : RealFourSpace) δ, Q x = x → ρ x = 0)
    (hb1 : ∀ x ∈ ball (0 : RealFourSpace) δ, ‖fderiv ℝ ρ x‖ ≤ C) (hb2 : ∀ x ∈ ball (0 : RealFourSpace) δ, ‖fderiv ℝ (fderiv ℝ ρ) x‖ ≤ C)
    (hb3 : ∀ x ∈ ball (0 : RealFourSpace) δ, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ ρ)) x‖ ≤ C) (hy : y ∈ ball (0 : RealFourSpace) δ)
    {N : RealFourSpace → ℝ} {α τ : ℝ} (hα : ∀ v, ‖v - Q v‖ ≤ ‖y - Q y‖ * α * N v) (hτ : ∀ v, ‖Q v‖ ≤ τ * N v)
    (hN : ∀ v, N (complexStructure v) = N v) (hN0 : ∀ v, 0 ≤ N v) (hα0 : 0 ≤ α) (hτ0 : 0 ≤ τ)
    (hs1 : ‖y - Q y‖ ≤ 1) : ScaledJetBound ρ y N (α + τ) (C * ‖y - Q y‖) := by
  obtain ⟨hval, hderiv, hhess⟩ := bounds_of_eq_zero_on_fixedPoints hQQ hQn hcd h0 hb1 hb2 hb3 hy
  set s := ‖y - Q y‖ with hs
  have hs0 : 0 ≤ s := norm_nonneg _
  have hC : 0 ≤ C := le_trans (norm_nonneg _) (hb1 y hy)
  have sm : IsSmoothNear ρ y := by
    filter_upwards [isOpen_ball.mem_nhds hy] with x hx; exact hcd x hx
  have hd1 : ∀ v, |fderiv ℝ ρ y v| ≤ C * s * (α + τ) * N v := by
    intro v
    have e : fderiv ℝ ρ y v = fderiv ℝ ρ y (v - Q v) + fderiv ℝ ρ y (Q (Q v)) := by
      rw [hQQ, map_sub]; ring
    rw [e]
    have b1 : |fderiv ℝ ρ y (v - Q v)| ≤ C * ‖v - Q v‖ := by
      rw [← Real.norm_eq_abs]
      exact le_trans (ContinuousLinearMap.le_opNorm _ _) (mul_le_mul_of_nonneg_right (hb1 y hy) (norm_nonneg _))
    have b2 := hderiv (Q v)
    have n1 := hα v; have n2 := hτ v; have nn := hN0 v
    calc _ ≤ |fderiv ℝ ρ y (v - Q v)| + |fderiv ℝ ρ y (Q (Q v))| := abs_add_le _ _
      _ ≤ C * (s * α * N v) + C * s * (τ * N v) := by
          gcongr
          · exact le_trans b1 (by gcongr)
          · exact le_trans b2 (by gcongr)
      _ = _ := by ring
  have hd2 : ∀ v, |fderiv ℝ (fderiv ℝ ρ) y v v| ≤ C * s * (α + τ) ^ 2 * N v ^ 2 := by
    intro v
    set D := fderiv ℝ (fderiv ℝ ρ) y
    have e : D v v = D (v - Q v) v + D (Q v) (v - Q v) + D (Q (Q v)) (Q (Q v)) := by
      rw [hQQ]; simp only [map_sub, ContinuousLinearMap.sub_apply]; ring
    have nD : ‖D‖ ≤ C := hb2 y hy
    have b1 : |D (v - Q v) v| ≤ C * ‖v - Q v‖ * ‖v‖ := by
      rw [← Real.norm_eq_abs]
      calc ‖D (v - Q v) v‖ ≤ ‖D (v - Q v)‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖D‖ * ‖v - Q v‖ * ‖v‖ := by gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ C * ‖v - Q v‖ * ‖v‖ := by gcongr
    have b2 : |D (Q v) (v - Q v)| ≤ C * ‖Q v‖ * ‖v - Q v‖ := by
      rw [← Real.norm_eq_abs]
      calc ‖D (Q v) (v - Q v)‖ ≤ ‖D (Q v)‖ * ‖v - Q v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖D‖ * ‖Q v‖ * ‖v - Q v‖ := by gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ C * ‖Q v‖ * ‖v - Q v‖ := by gcongr
    have b3 := hhess (Q v) (Q v)
    have hvv : ‖v‖ ≤ ‖v - Q v‖ + ‖Q v‖ := by
      calc ‖v‖ = ‖(v - Q v) + Q v‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    set X := ‖v - Q v‖; set Y := ‖Q v‖; set n := N v
    have hX : X ≤ s * α * n := hα v
    have hY : Y ≤ τ * n := hτ v
    have hX0 : 0 ≤ X := norm_nonneg _
    have hY0 : 0 ≤ Y := norm_nonneg _
    have hn0 : 0 ≤ n := hN0 v
    have k1 : C * X * ‖v‖ + C * Y * X + C * s * Y * Y ≤ C * (X * X + 2 * X * Y + s * Y * Y) := by
      have : X * ‖v‖ ≤ X * (X + Y) := mul_le_mul_of_nonneg_left hvv hX0
      nlinarith [mul_nonneg hC hX0]
    have k2 : X * X + 2 * X * Y + s * Y * Y ≤ s * (α + τ) ^ 2 * n ^ 2 := by
      have a1 : X * X ≤ s * α * n * (s * α * n) := mul_le_mul hX hX hX0 (le_trans hX0 hX)
      have a1' : s * α * n * (s * α * n) ≤ s * (α * α * n * n) := by
        have : s * s ≤ s := by nlinarith
        have h2 : 0 ≤ α * α * n * n := by positivity
        nlinarith
      have a2 : X * Y ≤ s * α * n * (τ * n) := mul_le_mul hX hY hY0 (le_trans hX0 hX)
      have a3 : Y * Y ≤ τ * n * (τ * n) := mul_le_mul hY hY hY0 (le_trans hY0 hY)
      have a3' : s * (Y * Y) ≤ s * (τ * n * (τ * n)) := mul_le_mul_of_nonneg_left a3 hs0
      nlinarith
    rw [e]
    calc _ ≤ |D (v - Q v) v| + |D (Q v) (v - Q v)| + |D (Q (Q v)) (Q (Q v))| := by
          refine le_trans (abs_add_le _ _) ?_; gcongr; exact abs_add_le _ _
      _ ≤ C * X * ‖v‖ + C * Y * X + C * s * Y * Y := by gcongr
      _ ≤ C * (X * X + 2 * X * Y + s * Y * Y) := k1
      _ ≤ C * (s * (α + τ) ^ 2 * n ^ 2) := by gcongr
      _ = _ := by ring
  refine ⟨sm, hval, fun v => ?_, fun v => ?_⟩
  · exact (hd1 v).trans (le_of_eq (by ring))
  rw [(Fact.out : ComplexSecondDerivCalculus).inner_complexSecondDeriv_eq sm]
  have a := hd2 v; have b := hd2 (complexStructure v); rw [hN] at b
  rw [abs_div, abs_two]
  calc |fderiv ℝ (fderiv ℝ ρ) y v v + fderiv ℝ (fderiv ℝ ρ) y (complexStructure v) (complexStructure v)| / 2
      ≤ (|fderiv ℝ (fderiv ℝ ρ) y v v| + |fderiv ℝ (fderiv ℝ ρ) y (complexStructure v) (complexStructure v)|) / 2 := by
        gcongr; exact abs_add_le _ _
    _ ≤ (C * s * (α + τ) ^ 2 * N v ^ 2 + C * s * (α + τ) ^ 2 * N v ^ 2) / 2 := by gcongr
    _ = _ := by ring
end

end MonopoleEquations.CornerOverlapCorrection
