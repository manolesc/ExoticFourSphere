import MonopoleEquations.BubblingCompactness.PuncturedLimitRpowDecay
open scoped ContDiff Topology
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations

theorem jetBoundedNearIsolatedPoint_holds [Fact AnnulusIntegralSmall] [Fact AnnulusJetDecay] [Fact JetInequalitiesRestrictLocalLimit] [Fact PuncturedJetDensityBounded] :
    JetBoundedNearIsolatedPoint := by
  intro ι l C e j j' z R e' ε₁ C₁ θ hR hε₁ hθ hBF hj hH R' hR' k
  obtain ⟨δ, K, ρ, hδ, hρ, hdec⟩ := PuncturedLimitDecay.exists_rpow_decay_of_holeFillingInequality hR hε₁ hθ hBF hj hH
  obtain ⟨ρz, hρz, hBz, -⟩ := hBF.locally_jetDensityInequalities_energy_bounded z (mem_ball_self hR)
  have hρ0 : 0 < min ρz R := lt_min hρz hR
  have hBS : ∀ N, ∃ κ, JetDensityInequalities C N e' (ball z (min ρz R) \ {z}) κ j' := by
    intro N
    obtain ⟨κ, hκ⟩ := hBz N
    refine ⟨κ, PuncturedLimitDecay.jetDensityInequalities_limit_punctured (min_le_right _ _) hBF.limitFrame_isSmoothOn hBF.frame_tendstoSmoothLocally hj ?_⟩
    filter_upwards [hκ] with n hn
    exact ((Fact.out : JetInequalitiesRestrictLocalLimit) C N κ (e n) (j n) (ball z ρz)).1 hn _
      (ball_subset_ball (min_le_left _ _)) isOpen_ball N le_rfl κ le_rfl
  obtain ⟨M1, hM1⟩ := (Fact.out : PuncturedJetDensityBounded) C e' j' z (min ρz R) δ K ρ hδ hρ
    (PuncturedLimitDecay.isSmoothOn_mono hBF.limitFrame_isSmoothOn (ball_subset_ball (min_le_right _ _)) isOpen_ball) hBS hdec
    (min ρz R / 2) (by linarith) k
  have hKc : IsCompact (closedBall z R' ∩ {y | min ρz R / 2 ≤ dist y z}) :=
    (isCompact_closedBall z R').inter_right
      (isClosed_le continuous_const (continuous_id.dist continuous_const))
  have hKsub : closedBall z R' ∩ {y | min ρz R / 2 ≤ dist y z} ⊆ ball z R \ {z} := by
    intro y hy
    refine ⟨closedBall_subset_ball hR' hy.1, fun h => ?_⟩
    rw [mem_singleton_iff] at h
    have h2 : min ρz R / 2 ≤ dist y z := hy.2
    rw [h, dist_self] at h2
    linarith
  obtain ⟨M₂, hM₂⟩ := hKc.exists_bound_of_continuousOn ((hj k).contDiffOn.continuousOn.mono hKsub)
  refine ⟨max M1 M₂ + 1, fun y hy => ?_⟩
  have hb : j' k y ≤ max M1 M₂ := by
    by_cases h : dist y z < min ρz R / 2
    · exact (hM1 y ⟨h, hy.2⟩).trans (le_max_left _ _)
    · have h3 := hM₂ y ⟨ball_subset_closedBall hy.1, le_of_not_gt h⟩
      rw [Real.norm_eq_abs] at h3
      exact ((le_abs_self _).trans h3).trans (le_max_right _ _)
  have hy' : y ∈ ball z R \ {z} := ⟨ball_subset_ball hR'.le hy.1, hy.2⟩
  filter_upwards [((hj k).tendsto hy').eventually
    (gt_mem_nhds (show j' k y < max M1 M₂ + 1 by linarith))] with n hn
  exact hn.le

instance instFactPuncturedExtension
    [Fact AnnulusIntegralSmall] [Fact AnnulusJetDecay] [Fact JetInequalitiesRestrictLocalLimit] [Fact PuncturedJetDensityBounded] : Fact JetBoundedNearIsolatedPoint :=
  ⟨jetBoundedNearIsolatedPoint_holds⟩

end MonopoleEquations
