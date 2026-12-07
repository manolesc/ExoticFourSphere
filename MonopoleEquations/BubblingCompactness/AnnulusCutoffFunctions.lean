import MonopoleEquations.BubblingCompactness.RescaledBumpJetIntegral
open scoped ContDiff Topology
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SpinorAnnulusEnergy

def outerBump : ContDiffBump (0 : RealFourSpace) := ⟨1, 3 / 2, by norm_num, by norm_num⟩

def innerBump : ContDiffBump (0 : RealFourSpace) := ⟨3 / 4, 1, by norm_num, by norm_num⟩

theorem contDiffBump_inv_smul_sub_eq_one (f : ContDiffBump (0 : RealFourSpace)) {c : ℝ} (hc : 0 < c) (z y : RealFourSpace)
    (h : ‖y - z‖ ≤ c * f.rIn) : f (c⁻¹ • (y - z)) = 1 :=
  f.one_of_mem_closedBall (by
    rw [mem_closedBall, dist_zero_right, norm_inv_smul_eq_div hc, div_le_iff₀ hc]; linarith)

theorem contDiffBump_inv_smul_sub_eq_zero (f : ContDiffBump (0 : RealFourSpace)) {c : ℝ} (hc : 0 < c) (z y : RealFourSpace)
    (h : c * f.rOut ≤ ‖y - z‖) : f (c⁻¹ • (y - z)) = 0 :=
  f.zero_of_le_dist (by rw [dist_zero_right, norm_inv_smul_eq_div hc, le_div_iff₀ hc]; linarith)

theorem tsupport_contDiffBump_subset_closedBall_two (f : ContDiffBump (0 : RealFourSpace)) (h : f.rOut ≤ 2) : tsupport f ⊆ closedBall 0 2 := by
  rw [f.tsupport_eq]; exact closedBall_subset_closedBall h

theorem exists_cutoff_annulus_integral_le : ∃ C0, 0 ≤ C0 ∧ ∀ (z : RealFourSpace) (a b : ℝ), 0 < a → 4 * a ≤ b → b ≤ 1 →
    ∃ χ : RealFourSpace → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ annulus z (a / 2) (2 * b) ∧
      (∀ y, 0 ≤ χ y ∧ χ y ≤ 1) ∧ (∀ y ∈ annulus z a b, χ y = 1) ∧
      ∫ y, (|χ y| + ‖fderiv ℝ χ y‖ + ‖fderiv ℝ (fderiv ℝ χ) y‖) ≤ C0 * b ^ 2 := by
  obtain ⟨C1, hC1, h1⟩ := exists_integral_rescaledBumpJetSum_le outerBump (outerBump.contDiff (n := ⊤)) (tsupport_contDiffBump_subset_closedBall_two outerBump (by norm_num [outerBump]))
  obtain ⟨C2, hC2, h2⟩ := exists_integral_rescaledBumpJetSum_le innerBump (innerBump.contDiff (n := ⊤)) (tsupport_contDiffBump_subset_closedBall_two innerBump (by norm_num [innerBump]))
  refine ⟨C1 + C2, by positivity, fun z a b ha hab hb1 => ?_⟩
  have hb : 0 < b := by linarith
  have ho1 : outerBump.rIn = 1 := rfl
  have ho2 : outerBump.rOut = 3 / 2 := rfl
  have hi1 : innerBump.rIn = 3 / 4 := rfl
  have hi2 : innerBump.rOut = 1 := rfl
  set h1f : RealFourSpace → ℝ := fun y => outerBump (b⁻¹ • (y - z)) with h1f_def
  set h0f : RealFourSpace → ℝ := fun y => innerBump (a⁻¹ • (y - z)) with h0f_def
  have aff : ∀ c : ℝ, ContDiff ℝ ∞ (fun y : RealFourSpace => c • (y - z)) :=
    fun c => (contDiff_id.sub contDiff_const).const_smul c
  have c1 : ContDiff ℝ ∞ h1f := (outerBump.contDiff (n := ⊤)).comp (aff b⁻¹)
  have c0 : ContDiff ℝ ∞ h0f := (innerBump.contDiff (n := ⊤)).comp (aff a⁻¹)
  refine ⟨fun y => h1f y - h0f y, c1.sub c0, ?_⟩
  have nb : ∀ y : RealFourSpace, ‖y - z‖ = dist y z := fun y => (dist_eq_norm y z).symm
  set S := closedBall z (3 * b / 2) \ ball z (3 * a / 4) with hS
  have hSc : IsClosed S := isClosed_closedBall.sdiff isOpen_ball
  have hsupp : Function.support (fun y => h1f y - h0f y) ⊆ S := by
    intro y hy
    rw [Function.mem_support] at hy
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall]
      by_contra hc
      rw [not_le] at hc
      apply hy
      rw [h1f_def, h0f_def]
      simp only
      rw [contDiffBump_inv_smul_sub_eq_zero outerBump hb z y (by rw [ho2, nb]; linarith),
        contDiffBump_inv_smul_sub_eq_zero innerBump ha z y (by rw [hi2, nb]; linarith)]
      simp
    · rw [mem_ball]
      intro hc
      apply hy
      rw [h1f_def, h0f_def]
      simp only
      rw [contDiffBump_inv_smul_sub_eq_one outerBump hb z y (by rw [ho1, nb]; linarith),
        contDiffBump_inv_smul_sub_eq_one innerBump ha z y (by rw [hi1, nb]; linarith)]
      simp
  have hts : tsupport (fun y => h1f y - h0f y) ⊆ S := closure_minimal hsupp hSc
  have hSann : S ⊆ annulus z (a / 2) (2 * b) := by
    intro y ⟨hy1, hy2⟩
    rw [mem_closedBall] at hy1
    rw [mem_ball, not_lt] at hy2
    refine ⟨?_, ?_⟩
    · rw [mem_ball]; linarith
    · rw [mem_closedBall, not_le]; linarith
  refine ⟨(isCompact_closedBall z (3 * b / 2)).of_isClosed_subset (isClosed_tsupport _)
    (hts.trans sdiff_subset), hts.trans hSann, ?_, ?_, ?_⟩
  · intro y
    have u1 : h1f y ≤ 1 := outerBump.le_one
    have u0 : 0 ≤ h0f y := innerBump.nonneg
    refine ⟨?_, by linarith⟩
    by_cases hy : ‖y - z‖ < a
    · have : h1f y = 1 := contDiffBump_inv_smul_sub_eq_one outerBump hb z y (by rw [ho1]; linarith)
      have : h0f y ≤ 1 := innerBump.le_one
      linarith
    · have : h0f y = 0 := contDiffBump_inv_smul_sub_eq_zero innerBump ha z y (by rw [hi2]; linarith)
      have : 0 ≤ h1f y := outerBump.nonneg
      linarith
  · intro y ⟨hy1, hy2⟩
    rw [mem_ball, ← nb] at hy1
    rw [mem_closedBall, not_le, ← nb] at hy2
    show h1f y - h0f y = 1
    have : h1f y = 1 := contDiffBump_inv_smul_sub_eq_one outerBump hb z y (by rw [ho1]; linarith)
    have : h0f y = 0 := contDiffBump_inv_smul_sub_eq_zero innerBump ha z y (by rw [hi2]; linarith)
    linarith
  · obtain ⟨I1, J1⟩ := h1 z b hb hb1
    obtain ⟨I0, J0⟩ := h2 z a ha (by linarith)
    have dd : fderiv ℝ (fun y => h1f y - h0f y) = fun y => fderiv ℝ h1f y - fderiv ℝ h0f y :=
      funext fun y => fderiv_sub (c1.differentiable (by simp) y) (c0.differentiable (by simp) y)
    have e1 : ContDiff ℝ ∞ (fderiv ℝ h1f) := c1.fderiv_right (by exact_mod_cast le_top)
    have e0 : ContDiff ℝ ∞ (fderiv ℝ h0f) := c0.fderiv_right (by exact_mod_cast le_top)
    have dd2 : ∀ y, fderiv ℝ (fderiv ℝ (fun y => h1f y - h0f y)) y =
        fderiv ℝ (fderiv ℝ h1f) y - fderiv ℝ (fderiv ℝ h0f) y := by
      intro y
      rw [dd]
      exact fderiv_sub (e1.differentiable (by simp) y) (e0.differentiable (by simp) y)
    have hpt : ∀ y, |h1f y - h0f y| + ‖fderiv ℝ (fun y => h1f y - h0f y) y‖ +
        ‖fderiv ℝ (fderiv ℝ (fun y => h1f y - h0f y)) y‖ ≤ rescaledBumpJetSum outerBump b z y + rescaledBumpJetSum innerBump a z y := by
      intro y
      rw [dd2, dd]
      simp only [rescaledBumpJetSum]
      have := abs_sub (h1f y) (h0f y)
      have := norm_sub_le (fderiv ℝ h1f y) (fderiv ℝ h0f y)
      have := norm_sub_le (fderiv ℝ (fderiv ℝ h1f) y) (fderiv ℝ (fderiv ℝ h0f) y)
      linarith
    calc ∫ y, (|h1f y - h0f y| + ‖fderiv ℝ (fun y => h1f y - h0f y) y‖ +
          ‖fderiv ℝ (fderiv ℝ (fun y => h1f y - h0f y)) y‖)
        ≤ ∫ y, (rescaledBumpJetSum outerBump b z y + rescaledBumpJetSum innerBump a z y) :=
          integral_mono_of_nonneg (Eventually.of_forall fun y => by positivity) (I1.add I0)
            (Eventually.of_forall hpt)
      _ = (∫ y, rescaledBumpJetSum outerBump b z y) + ∫ y, rescaledBumpJetSum innerBump a z y := integral_add I1 I0
      _ ≤ C1 * b ^ 2 + C2 * a ^ 2 := add_le_add J1 J0
      _ ≤ (C1 + C2) * b ^ 2 := by
          have : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha.le (by linarith) 2
          nlinarith

end SpinorAnnulusEnergy
end MonopoleEquations
