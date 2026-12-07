import MonopoleEquations.ThinTubeGluing.FieldEquationsInChart
open scoped ContDiff Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace BranchedChartPullback
open PlanarFieldEquations DeckPeriodicTubeSolutions

variable {x₀ : RealFourSpace}

def integralTargetBox (x₀ : RealFourSpace) : Set RealFourSpace := {x : RealFourSpace | |x 1 - x₀ 1| ≤ 1 / baseCoshRe x₀ ∧ |x 3 - x₀ 3| ≤ 1 / baseCoshIm x₀ ∧
  threeHalvesRadius x₀ - 1 ≤ threeHalvesRadius x ∧ threeHalvesRadius x ≤ threeHalvesRadius x₀ + 1}

lemma image_pulledChart_ball_subset_integralTargetBox (hx : 3 ≤ threeHalvesRadius x₀) {r : ℝ} (hr : r < 1) : pulledChart x₀ '' ball 0 r ⊆ integralTargetBox x₀ := by
  rintro _ ⟨y, hy, rfl⟩
  have hy1 : y ∈ ball (0 : RealFourSpace) 1 := ball_subset_ball hr.le hy
  have hp : 0 < baseCoshRe x₀ := Real.cosh_pos _
  have hq : 0 < baseCoshIm x₀ := Real.cosh_pos _
  have h1 := abs_apply_lt_one_of_mem_ball hy1 1
  have h3 := abs_apply_lt_one_of_mem_ball hy1 3
  have hz := norm_translatedCylinderPoint_mem_Ioo (x₀ := x₀) hy1
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [pulledChart, ofCoords_apply_one, add_sub_cancel_left, abs_div, abs_of_pos hp]
    exact div_le_div_of_nonneg_right h1.le hp.le
  · simp only [pulledChart, ofCoords_apply_three, add_sub_cancel_left, abs_div, abs_of_pos hq]
    exact div_le_div_of_nonneg_right h3.le hq.le
  · rw [threeHalvesRadius_pulledChart hx hy1]; linarith
  · rw [threeHalvesRadius_pulledChart hx hy1]; linarith

lemma integralTargetBox_subset (hx : 3 ≤ threeHalvesRadius x₀) {ρ : ℝ} (hρ : threeHalvesRadius x₀ + 1 < ρ) : integralTargetBox x₀ ⊆ {x | 1 < threeHalvesRadius x ∧ threeHalvesRadius x < ρ} := by
  rintro x ⟨-, -, h1, h2⟩; exact ⟨by linarith, by linarith⟩

lemma continuous_coord (i : Fin 4) : Continuous fun x : RealFourSpace => x i :=
  (EuclideanSpace.proj i : RealFourSpace →L[ℝ] ℝ).continuous

lemma isCompact_integralTargetBox [Fact CoverCoordinateDeckProperties] (x₀ : RealFourSpace) : IsCompact (integralTargetBox x₀) := by
  have hC : CoverCoordinateDeckProperties := Fact.out
  have hsR : Continuous threeHalvesRadius := hC.2.2.2.1
  have hcl : IsClosed (integralTargetBox x₀) :=
    (isClosed_le (((continuous_coord 1).sub continuous_const).abs) continuous_const).inter
      ((isClosed_le (((continuous_coord 3).sub continuous_const).abs) continuous_const).inter
        ((isClosed_le continuous_const hsR).inter (isClosed_le hsR continuous_const)))
  have hp : 1 ≤ baseCoshRe x₀ := Real.one_le_cosh _
  have hq : 1 ≤ baseCoshIm x₀ := Real.one_le_cosh _
  set S := threeHalvesRadius x₀ + 1
  set M := max 1 S + |x₀ 1| + |x₀ 3| + 1 with hM
  refine (isCompact_closedBall (0 : RealFourSpace) (2 * M)).of_isClosed_subset hcl ?_
  rintro x ⟨h1, h3, -, h2⟩
  have hR := (hC.2.2.2.2.2.1 x).1
  have hpz : ‖planeComplexCoord x‖ ≤ max 1 S := by
    by_contra hc
    rw [not_le] at hc
    have hg1 : 1 ≤ ‖planeComplexCoord x‖ := le_trans (le_max_left _ _) hc.le
    have := Real.self_le_rpow_of_one_le hg1 (by norm_num : (1 : ℝ) ≤ 3 / 2)
    have : S < ‖planeComplexCoord x‖ := lt_of_le_of_lt (le_max_right _ _) hc
    linarith
  have hx0 : |x 0| ≤ ‖planeComplexCoord x‖ := Complex.abs_re_le_norm (planeComplexCoord x)
  have hx2 : |x 2| ≤ ‖planeComplexCoord x‖ := Complex.abs_im_le_norm (planeComplexCoord x)
  have hi1 : 1 / baseCoshRe x₀ ≤ 1 := by rw [div_le_one (by linarith)]; exact hp
  have hi3 : 1 / baseCoshIm x₀ ≤ 1 := by rw [div_le_one (by linarith)]; exact hq
  have hx1 : |x 1| ≤ M := by
    have := abs_sub_abs_le_abs_sub (x 1) (x₀ 1)
    have := abs_nonneg (x₀ 3); have := le_max_left 1 S; linarith
  have hx3 : |x 3| ≤ M := by
    have := abs_sub_abs_le_abs_sub (x 3) (x₀ 3)
    have := abs_nonneg (x₀ 1); have := le_max_left 1 S; linarith
  have hM0 : |x 0| ≤ M := by have := abs_nonneg (x₀ 1); have := abs_nonneg (x₀ 3); linarith
  have hx₂ : |x 2| ≤ M := by have := abs_nonneg (x₀ 1); have := abs_nonneg (x₀ 3); linarith
  have hMp : 0 ≤ M := le_trans (abs_nonneg _) hM0
  rw [mem_closedBall_zero_iff]
  have hsq : ‖x‖ ^ 2 ≤ (2 * M) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [Real.norm_eq_abs, sq_abs]
    have a0 := sq_le_sq' (neg_le_of_abs_le hM0) (le_of_abs_le hM0)
    have a1 := sq_le_sq' (neg_le_of_abs_le hx1) (le_of_abs_le hx1)
    have a2 := sq_le_sq' (neg_le_of_abs_le hx₂) (le_of_abs_le hx₂)
    have a3 := sq_le_sq' (neg_le_of_abs_le hx3) (le_of_abs_le hx3)
    nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by linarith) two_ne_zero).1 hsq

lemma volumeDensity_complexCoordFrame_eq [Fact CoverCoordinateDeckProperties] [Fact FrameChangeActionProperties] (hx : 3 ≤ threeHalvesRadius x₀) {ρ : ℝ} (hρ : threeHalvesRadius x₀ + 1 < ρ) {y : RealFourSpace}
    (hy : y ∈ ball (0 : RealFourSpace) 1) : (complexCoordFrame x₀).volumeDensity y = |(chartFDeriv x₀ y).det| * branchedCoverMetric.volumeDensity (planeComplexCoord (pulledChart x₀ y)) := by
  have htr := isTransition_pulledChart hx hρ
  rw [(Fact.out : LocalIsometryNaturality).volumeDensity_eq htr.isLocalIsometry y hy, (hasFDerivAt_pulledChart hx hy).fderiv,
    (((Fact.out : CoverCoordinateDeckProperties).2.1) _).1]

theorem integrableOn_and_integral_pulledChart_le [Fact CoverCoordinateDeckProperties] [Fact FrameChangeActionProperties] {ρ : ℝ} (hx : 3 ≤ threeHalvesRadius x₀) (hρ : threeHalvesRadius x₀ + 1 < ρ) (u : RealFourSpace → ℝ)
    (hu : ContinuousOn u {x | 1 < threeHalvesRadius x ∧ threeHalvesRadius x < ρ}) (hu0 : ∀ x, 0 ≤ u x) {r : ℝ} (hr : r < 1) :
    IntegrableOn (fun y => u (pulledChart x₀ y) * (complexCoordFrame x₀).volumeDensity y) (ball (0 : RealFourSpace) r) ∧
      (∫ y in ball (0 : RealFourSpace) r, u (pulledChart x₀ y) * (complexCoordFrame x₀).volumeDensity y) ≤ ∫ x in {x : RealFourSpace | |x 1 - x₀ 1| ≤ 1 / baseCoshRe x₀ ∧
        |x 3 - x₀ 3| ≤ 1 / baseCoshIm x₀ ∧ threeHalvesRadius x₀ - 1 ≤ threeHalvesRadius x ∧ threeHalvesRadius x ≤ threeHalvesRadius x₀ + 1}, u x * branchedCoverMetric.volumeDensity (planeComplexCoord x) := by
  have hC : CoverCoordinateDeckProperties := Fact.out
  set g : RealFourSpace → ℝ := fun x => u x * branchedCoverMetric.volumeDensity (planeComplexCoord x) with hg
  have hs : MeasurableSet (ball (0 : RealFourSpace) r) := measurableSet_ball
  have hsub1 : ball (0 : RealFourSpace) r ⊆ ball 0 1 := ball_subset_ball hr.le
  have hf' : ∀ y ∈ ball (0 : RealFourSpace) r, HasFDerivWithinAt (pulledChart x₀) (chartFDeriv x₀ y) (ball 0 r) y :=
    fun y hy => (hasFDerivAt_pulledChart hx (hsub1 hy)).hasFDerivWithinAt
  have hinj : InjOn (pulledChart x₀) (ball 0 r) := fun y hy y' hy' e => pulledChart_inj hx (hsub1 hy) (hsub1 hy') e
  have hgc : ContinuousOn g (integralTargetBox x₀) := (hu.mono (integralTargetBox_subset hx hρ)).mul hC.2.2.1.continuousOn
  have hgi : IntegrableOn g (integralTargetBox x₀) := hgc.integrableOn_compact (isCompact_integralTargetBox x₀)
  have heq : EqOn (fun y => u (pulledChart x₀ y) * (complexCoordFrame x₀).volumeDensity y) (fun y => |(chartFDeriv x₀ y).det| • g (pulledChart x₀ y))
      (ball 0 r) := by
    intro y hy; simp only [hg, smul_eq_mul]; rw [volumeDensity_complexCoordFrame_eq hx hρ (hsub1 hy)]; ring
  have hint : IntegrableOn (fun y => |(chartFDeriv x₀ y).det| • g (pulledChart x₀ y)) (ball 0 r) :=
    (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hs hf' hinj g).1
      (hgi.mono_set (image_pulledChart_ball_subset_integralTargetBox hx hr))
  refine ⟨hint.congr_fun heq.symm hs, ?_⟩
  rw [setIntegral_congr_fun hs heq, ← integral_image_eq_integral_abs_det_fderiv_smul volume hs hf' hinj g]
  change _ ≤ ∫ x in integralTargetBox x₀, g x
  exact setIntegral_mono_set hgi (Eventually.of_forall fun x => mul_nonneg (hu0 x) (hC.2.1 (x := x)).2.le)
    (image_pulledChart_ball_subset_integralTargetBox hx hr).eventuallyLE
end BranchedChartPullback
end MonopoleEquations
