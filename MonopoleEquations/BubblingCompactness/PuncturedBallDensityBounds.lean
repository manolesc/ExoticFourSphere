import MonopoleEquations.BubblingCompactness.PuncturedBallRpowDensityBound
import MonopoleEquations.BubblingCompactness.PuncturedBallDensityBoundInduction
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace PuncturedBallDensityBounds

theorem exists_radius_forall_le_of_jetDensityInequalities [Fact RemovablePointSingularitySqNorm] [Fact GradientInteriorEstimate] (C : ℕ → ℝ → ℝ) (e : Frame) (j : ℕ → RealFourSpace → ℝ)
    (R δ K ρ : ℝ) (hR : 0 < R) (hδ : 0 < δ) (hρ : 0 < ρ) (he : e.IsSmoothOn (ball 0 R))
    (hB : ∀ N, ∃ κ, JetDensityInequalities C N e (ball 0 R \ {0}) κ j)
    (hj0 : ∀ y ∈ ball (0 : RealFourSpace) ρ \ {0}, j 0 y ≤ K * ‖y‖ ^ (δ - 4)) :
    ∀ k : ℕ, ∃ ρ', 0 < ρ' ∧ ∃ M, ∀ i ≤ k, ∀ y ∈ ball (0 : RealFourSpace) ρ' \ {0}, j i y ≤ M := by
  intro k
  induction k with
  | zero =>
    obtain ⟨κ, hκ⟩ := hB 0
    obtain ⟨ρ', hρ', M, hM⟩ := exists_bound_near_zero_of_le_norm_rpow C e j R δ K ρ κ hR hδ hρ he hκ hj0
    exact ⟨ρ', hρ', M, fun i hi y hy => by rw [Nat.le_zero.1 hi]; exact hM y hy⟩
  | succ k ih =>
    obtain ⟨ρ1, hρ1, M1, hM1⟩ := ih
    obtain ⟨κ, hκ⟩ := hB (k + 1)
    obtain ⟨ρ2, hρ2, M₂, hM₂⟩ := exists_bound_succ_of_bound C e j R hR he k κ hκ ρ1 hρ1 M1 hM1
    refine ⟨min ρ1 ρ2, lt_min hρ1 hρ2, max M1 M₂, fun i hi y hy => ?_⟩
    rcases Nat.lt_or_ge i (k + 1) with h | h
    · exact (hM1 i (by omega) y (sdiff_subset_sdiff_left (ball_subset_ball (min_le_left _ _)) hy)).trans
        (le_max_left _ _)
    · have : i = k + 1 := by omega
      subst this
      exact (hM₂ y (sdiff_subset_sdiff_left (ball_subset_ball (min_le_right _ _)) hy)).trans
        (le_max_right _ _)

theorem forall_radius_lt_exists_le_of_jetDensityInequalities [Fact RemovablePointSingularitySqNorm] [Fact GradientInteriorEstimate] (C : ℕ → ℝ → ℝ) (e : Frame) (j : ℕ → RealFourSpace → ℝ)
    (R δ K ρ : ℝ) (hR : 0 < R) (hδ : 0 < δ) (hρ : 0 < ρ) (he : e.IsSmoothOn (ball 0 R))
    (hB : ∀ N, ∃ κ, JetDensityInequalities C N e (ball 0 R \ {0}) κ j)
    (hj0 : ∀ y ∈ ball (0 : RealFourSpace) ρ \ {0}, j 0 y ≤ K * ‖y‖ ^ (δ - 4)) :
    ∀ R' < R, ∀ k, ∃ M, ∀ y ∈ ball (0 : RealFourSpace) R' \ {0}, j k y ≤ M := by
  intro R' hR' k
  obtain ⟨ρ0, hρ0, M0, hM0⟩ := exists_radius_forall_le_of_jetDensityInequalities C e j R δ K ρ hR hδ hρ he hB hj0 k
  obtain ⟨κ, hκ⟩ := hB 0
  set S := closedBall (0 : RealFourSpace) R' \ ball 0 ρ0 with hSdef
  have hSc : IsCompact S := (isCompact_closedBall 0 R').diff isOpen_ball
  have hSsub : S ⊆ ball 0 R \ {0} := by
    rintro y ⟨hy1, hy2⟩
    have h1 : ‖y‖ ≤ R' := mem_closedBall_zero_iff.1 hy1
    have h2 : ¬ ‖y‖ < ρ0 := fun h => hy2 (mem_ball_zero_iff.2 h)
    refine ⟨mem_ball_zero_iff.2 (by linarith), fun h0 => ?_⟩
    rw [mem_singleton_iff.1 h0, norm_zero] at h2
    exact h2 hρ0
  obtain ⟨M1, hM1⟩ := hSc.exists_bound_of_continuousOn
    ((hκ.contDiffOn k).continuousOn.mono hSsub)
  refine ⟨max M0 M1, fun y hy => ?_⟩
  by_cases hyρ : ‖y‖ < ρ0
  · exact (hM0 k le_rfl y ⟨mem_ball_zero_iff.2 hyρ, hy.2⟩).trans (le_max_left _ _)
  · have hyS : y ∈ S := ⟨ball_subset_closedBall hy.1, fun h => hyρ (mem_ball_zero_iff.1 h)⟩
    exact (le_abs_self _).trans ((hM1 y hyS).trans (le_max_right _ _))

theorem preimage_add_right_ball_center (z : RealFourSpace) (R : ℝ) :
    (fun y => y + z) ⁻¹' ball z R = ball (0 : RealFourSpace) R := by
  ext y
  simp [dist_eq_norm]

end PuncturedBallDensityBounds

open PuncturedBallDensityBounds in
theorem puncturedJetDensityBounded [Fact RemovablePointSingularitySqNorm] [Fact GradientInteriorEstimate] : PuncturedJetDensityBounded := by
  intro C e j z R δ K ρ hδ hρ he hB hj0 R' hR' k
  rcases le_or_gt R 0 with hR | hR
  · refine ⟨0, fun y hy => ?_⟩
    have h1 : dist y z < R' := hy.1
    have h2 := dist_nonneg (x := y) (y := z)
    linarith
  have he' : (translateFrame z e).IsSmoothOn (ball 0 R) := by
    rw [← preimage_add_right_ball_center z R]; exact isSmoothOn_translateFrame z e _ he
  have hB' : ∀ N, ∃ κ, JetDensityInequalities C N (translateFrame z e) (ball 0 R \ {0}) κ (fun k y => j k (y + z)) := by
    intro N
    obtain ⟨κ, hκ⟩ := hB N
    refine ⟨κ, ?_⟩
    rw [← preimage_add_ball_diff_singleton z R]
    exact jetDensityInequalities_translateFrame C N z e _ κ j hκ
  have hj0' : ∀ y ∈ ball (0 : RealFourSpace) ρ \ {0}, (fun k y => j k (y + z)) 0 y ≤ K * ‖y‖ ^ (δ - 4) := by
    intro y hy
    rw [← preimage_add_ball_diff_singleton z ρ] at hy
    have h := hj0 (y + z) hy
    simpa using h
  obtain ⟨M, hM⟩ := forall_radius_lt_exists_le_of_jetDensityInequalities C (translateFrame z e) (fun k y => j k (y + z)) R δ K ρ hR hδ hρ he' hB' hj0'
    R' hR' k
  refine ⟨M, fun y hy => ?_⟩
  have hy' : y - z ∈ ball (0 : RealFourSpace) R' \ {0} := by
    rw [← preimage_add_ball_diff_singleton z R']
    show y - z + z ∈ ball z R' \ {z}
    simpa using hy
  have h := hM (y - z) hy'
  simpa using h

instance instFactPuncturedJetDensityBounded [Fact RemovablePointSingularitySqNorm] [Fact GradientInteriorEstimate] :
    Fact PuncturedJetDensityBounded := ⟨puncturedJetDensityBounded⟩

end MonopoleEquations
