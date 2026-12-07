import MonopoleEquations.BubblingCompactness.AnnulusBarrierFunction
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace AnnulusBarrier

theorem mem_annulus_iff {z y : RealFourSpace} {a b : ℝ} : y ∈ annulus z a b ↔ a < ‖y - z‖ ∧ ‖y - z‖ < b := by
  simp only [annulus, mem_diff, mem_ball, mem_closedBall, dist_eq_norm, not_le]; exact and_comm

theorem mem_closedBall_diff_ball_iff {z y : RealFourSpace} {a b : ℝ} : y ∈ closedBall z b \ ball z a ↔ a ≤ ‖y - z‖ ∧ ‖y - z‖ ≤ b := by
  simp only [mem_diff, mem_ball, mem_closedBall, dist_eq_norm, not_lt]; exact and_comm

theorem barrier_pos {e : Frame} {z y : RealFourSpace} {A1 A2 A3 η α β : ℝ} (hq : 0 < frameDistSq e z y)
    (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2) (hA3 : 0 ≤ A3) (hη : 0 < η) :
    0 < barrier e z A1 A2 A3 η α β y := by
  unfold barrier
  have := mul_nonneg hA1 (Real.rpow_pos_of_pos hq (α / 2 - 1)).le
  have := mul_nonneg hA2 (Real.rpow_pos_of_pos hq (-(α / 2))).le
  have := mul_nonneg hA3 (Real.rpow_pos_of_pos hq (β / 2)).le
  have := mul_pos hη (Real.rpow_pos_of_pos hq (-(1 / 2 : ℝ)))
  linarith

theorem le_barrier_of_subsolution (hL : FrameSumSecondDerivRules) {e : Frame} {u : RealFourSpace → ℝ} {z : RealFourSpace}
    {a b K α β A1 A2 A3 η ε B : ℝ} (ha : 0 < a) (hab : a < b) (hα0 : 0 < α) (hα1 : α < 1)
    (hβ1 : α - 2 ≤ β) (hβ2 : β ≤ -α) (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2) (hA3 : 0 ≤ A3) (hη : 0 < η)
    (he : e.IsSmoothOn (ball z (2 * b))) (hFB : FrameBoundedOn e (ball z (2 * b)) 1 K)
    (hu : ContDiffOn ℝ ∞ u (annulus z (a / 2) (2 * b)))
    (hb : 128 * max K 1 ^ 4 * b ≤ α * (2 - α) / 2)
    (hε : ε * (2 * max K 1 ^ 2) ≤ α * (2 - α) / 2)
    (hsub : ∀ y ∈ annulus z a b, B * ‖y - z‖ ^ β ≤ u y → -(ε * u y / ‖y - z‖ ^ 2) ≤ frameSumSecondDeriv e u y)
    (hlow : ∀ y ∈ annulus z a b, B * ‖y - z‖ ^ β ≤ barrier e z A1 A2 A3 η α β y)
    (hbd1 : ∀ y, ‖y - z‖ = a → u y ≤ barrier e z A1 A2 A3 η α β y)
    (hbd2 : ∀ y, ‖y - z‖ = b → u y ≤ barrier e z A1 A2 A3 η α β y) :
    ∀ y ∈ annulus z a b, u y ≤ barrier e z A1 A2 A3 η α β y := by
  intro y1 hy1
  by_contra hlt
  push_neg at hlt
  set P := barrier e z A1 A2 A3 η α β with hPdef
  have hb2 : 0 < 2 * b := by linarith
  have hz : z ∈ ball z (2 * b) := mem_ball_self hb2
  have hT := he.isInvertible z hz
  set Acl := closedBall z b \ ball z a with hAcl
  have hq : ∀ y : RealFourSpace, 0 < ‖y - z‖ → 0 < frameDistSq e z y := fun y hy =>
    frameDistSq_pos hT (fun h => by rw [h, sub_self, norm_zero] at hy; exact lt_irrefl _ hy)
  set V := annulus z (a / 2) (2 * b) with hVdef
  have hVo : IsOpen V := isOpen_ball.sdiff isClosed_closedBall
  have hVb : V ⊆ ball z (2 * b) := diff_subset
  have hVq : ∀ y ∈ V, 0 < frameDistSq e z y := fun y hy => hq y (by
    have := (mem_annulus_iff.mp hy).1; linarith)
  have eV : e.IsSmoothOn V := ⟨hVo, he.contDiffOn.mono hVb, fun x hx => he.isInvertible x (hVb hx)⟩
  have hPc : ContDiffOn ℝ ∞ P V := contDiffOn_barrier e z hVq A1 A2 A3 η α β
  have hAV : Acl ⊆ V := fun y hy => by
    have := mem_closedBall_diff_ball_iff.mp hy; exact mem_annulus_iff.mpr ⟨by linarith, by linarith⟩
  have hPpos : ∀ y ∈ V, 0 < P y := fun y hy => barrier_pos (hVq y hy) hA1 hA2 hA3 hη
  set f : RealFourSpace → ℝ := fun y => u y / P y with hfdef
  have hcont : ContinuousOn f Acl :=
    (hu.continuousOn.mono hAV).div (hPc.continuousOn.mono hAV) (fun y hy => (hPpos y (hAV hy)).ne')
  have hcomp : IsCompact Acl := (isCompact_closedBall z b).diff isOpen_ball
  have hy1A : y1 ∈ Acl := by
    have := mem_annulus_iff.mp hy1; exact mem_closedBall_diff_ball_iff.mpr ⟨this.1.le, this.2.le⟩
  obtain ⟨y0, hy0, hmax⟩ := hcomp.exists_isMaxOn ⟨y1, hy1A⟩ hcont
  set m := f y0 with hmdef
  have hP1 := hPpos y1 (hAV hy1A)
  have hm1 : 1 < m := by
    have h1 : f y1 ≤ m := hmax hy1A
    have h2 : 1 < f y1 := by rw [hfdef]; dsimp only; rw [one_lt_div hP1]; exact hlt
    linarith
  have hP0 := hPpos y0 (hAV hy0)
  have hnot : ∀ y ∈ V, u y ≤ P y → f y ≤ 1 := fun y hy h => by
    rw [hfdef]; dsimp only; rw [div_le_one (hPpos y hy)]; exact h
  have hy0' := mem_closedBall_diff_ball_iff.mp hy0
  have hr0a : a < ‖y0 - z‖ := by
    rcases hy0'.1.lt_or_eq with h | h
    · exact h
    · exact absurd (hnot y0 (hAV hy0) (hbd1 y0 h.symm)) (by linarith)
  have hr0b : ‖y0 - z‖ < b := by
    rcases hy0'.2.lt_or_eq with h | h
    · exact h
    · exact absurd (hnot y0 (hAV hy0) (hbd2 y0 h)) (by linarith)
  have hy0ann : y0 ∈ annulus z a b := mem_annulus_iff.mpr ⟨hr0a, hr0b⟩
  have hu0 : u y0 = m * P y0 := by rw [hmdef, hfdef]; dsimp only; field_simp
  have hu0pos : 0 < u y0 := by rw [hu0]; exact mul_pos (by linarith) hP0
  have hlow0 : B * ‖y0 - z‖ ^ β ≤ u y0 := by
    have := hlow y0 hy0ann
    have : P y0 ≤ m * P y0 := by nlinarith
    linarith
  have hsub0 := hsub y0 hy0ann hlow0
  set h : RealFourSpace → ℝ := fun y => u y + (-m) * P y with hhdef
  have hloc : IsLocalMax h y0 := by
    have hAo : IsOpen (annulus z a b) := isOpen_ball.sdiff isClosed_closedBall
    refine Filter.eventually_of_mem (hAo.mem_nhds hy0ann) fun y hy => ?_
    have hyA : y ∈ Acl := by
      have := mem_annulus_iff.mp hy; exact mem_closedBall_diff_ball_iff.mpr ⟨this.1.le, this.2.le⟩
    have h1 : f y ≤ m := hmax hyA
    have hPy := hPpos y (hAV hyA)
    have h2 : u y ≤ m * P y := by
      rw [hfdef] at h1; dsimp only at h1; rwa [div_le_iff₀ hPy] at h1
    simp only [hhdef]
    rw [hu0]; linarith
  have hy0V := hAV hy0
  have hh : ContDiffOn ℝ ∞ h V := hu.add (contDiffOn_const.mul hPc)
  have hmaxL := ((hL e V eV).1 h hh y0 hy0V hloc).1
  rw [frameSumSecondDeriv_add hL eV hu (contDiffOn_const.mul hPc) hy0V, frameSumSecondDeriv_const_mul hL eV hPc (-m) hy0V] at hmaxL
  have hy0b : y0 ∈ ball z (2 * b) := hVb hy0V
  have hyz : y0 ≠ z := fun h => by rw [h, sub_self, norm_zero] at hr0a; linarith
  have hr : 128 * max K 1 ^ 4 * ‖y0 - z‖ ≤ α * (2 - α) / 2 := by
    have : 0 ≤ 128 * max K 1 ^ 4 := by positivity
    nlinarith
  have hPl := frameSumSecondDeriv_barrier_le hL hb2 he hFB hy0b hyz hα0 hα1 hβ1 hβ2 hA1 hA2 hA3 hη.le hr
  set Q := frameDistSq e z y0
  have hQ := hVq y0 hy0V
  set c0 := α * (2 - α) / 2
  have hc0 : 0 < c0 := by
    have : 0 < 2 - α := by linarith
    positivity
  have hL1 : frameSumSecondDeriv e u y0 ≤ -c0 * (u y0 / Q) := by
    have : m * frameSumSecondDeriv e P y0 ≤ m * (-c0 * (P y0 / Q)) :=
      mul_le_mul_of_nonneg_left hPl (by linarith)
    have e2 : m * (-c0 * (P y0 / Q)) = -c0 * (u y0 / Q) := by rw [hu0]; ring
    linarith
  have hbds := norm_coframe_frame_fderiv_le_max hFB hz
  have hQb := (norm_sub_sq_le_and_frameDistSq_le_mul hT hbds.1 hbds.2.1 y0).2
  set r := ‖y0 - z‖
  set K1 := max K 1
  have hr0 : 0 < r := by linarith
  have hK1 : 1 ≤ K1 := one_le_max_one K
  have hKr : 0 < K1 ^ 2 * r ^ 2 := by positivity
  have hX : u y0 / (K1 ^ 2 * r ^ 2) ≤ u y0 / Q := div_le_div_of_nonneg_left hu0pos.le hQ hQb
  set X := u y0 / (K1 ^ 2 * r ^ 2)
  have hXpos : 0 < X := div_pos hu0pos hKr
  have hW : ε * u y0 / r ^ 2 = ε * K1 ^ 2 * X := by
    simp only [X]; field_simp
  rw [hW] at hsub0
  have h3 : c0 * X ≤ ε * K1 ^ 2 * X := by nlinarith
  have h4 : ε * (2 * K1 ^ 2) * X ≤ c0 * X := mul_le_mul_of_nonneg_right hε hXpos.le
  nlinarith

end AnnulusBarrier
end MonopoleEquations
