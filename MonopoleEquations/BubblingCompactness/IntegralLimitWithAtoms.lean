import MonopoleEquations.BubblingCompactness.FieldStrengthContinuityBallBumps
open scoped ContDiff Topology
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace IntegralLimitAtoms

theorem sum_ballBump_eq_one {r : ℝ} (hr : 0 < r) {S : Finset RealFourSpace}
    (hsep : ∀ z ∈ S, ∀ w ∈ S, z ≠ w → 6 * r ≤ dist z w) {z : RealFourSpace} (hz : z ∈ S) {y : RealFourSpace}
    (hy : dist y z < r) : ∑ w ∈ S, ballBump r w y = 1 := by
  rw [Finset.sum_eq_single z]
  · exact ballBump_eq_one hr hy.le
  · intro w hw hwz
    apply ballBump_eq_zero hr
    have h1 := hsep z hz w hw (Ne.symm hwz)
    have h2 := dist_triangle z y w
    rw [dist_comm z y] at h2
    linarith
  · intro h; exact absurd hz h

theorem ballBump_eq_zero_of_not_mem_closedBall {r : ℝ} (hr : 0 < r) {z y : RealFourSpace} (hy : y ∉ closedBall z (2 * r)) :
    ballBump r z y = 0 := by
  apply ballBump_eq_zero hr
  rw [mem_closedBall, not_le] at hy; exact hy.le

theorem tendsto_integral_mul_add_sum_atoms {ι : Type} (l : Ultrafilter ι) {U : Set RealFourSpace} (hU : IsOpen U) (S : Finset RealFourSpace) {r : ℝ}
    (hr : 0 < r) (hSU : ∀ z ∈ S, ball z (3 * r) ⊆ U)
    (hsep : ∀ z ∈ S, ∀ w ∈ S, z ≠ w → 6 * r ≤ dist z w)
    (u : ι → RealFourSpace → ℝ) (v c : RealFourSpace → ℝ) (hv : ContinuousOn v U)
    (hloc : ∀ z ∈ S, ∀ᶠ n in (l : Filter ι), ContinuousOn (u n) (ball z (3 * r)))
    (hatom : ∀ z ∈ S, ∀ φ : RealFourSpace → ℝ, ContinuousOn φ (ball z (3 * r)) → ∀ K ⊆ ball z (3 * r),
      IsCompact K → (∀ y ∈ ball z (3 * r) \ K, φ y = 0) →
      Tendsto (fun n => ∫ y in ball z (3 * r), φ y * u n y) (l : Filter ι)
        (𝓝 ((∫ y in ball z (3 * r), φ y * v y) + c z * φ z)))
    (hreg : ∀ K ⊆ U \ ↑S, IsCompact K → TendstoUniformlyOn u v (l : Filter ι) K ∧
      ∀ᶠ n in (l : Filter ι), ∃ O, IsOpen O ∧ K ⊆ O ∧ ContinuousOn (u n) O)
    (φ : RealFourSpace → ℝ) (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ U) :
    Tendsto (fun n => ∫ y, φ y * u n y) (l : Filter ι)
      (𝓝 ((∫ y, φ y * v y) + ∑ z ∈ S, c z * φ z)) := by
  classical
  set ψ : RealFourSpace → ℝ := fun y => (1 - ∑ z ∈ S, ballBump r z y) * φ y with hψdef
  have hψc : Continuous ψ :=
    (continuous_const.sub (continuous_finsetSum _ fun z _ => continuous_ballBump r z)).mul hφ
  set K' : Set RealFourSpace := tsupport φ ∩ (⋃ z ∈ S, ball z r)ᶜ with hK'
  have hK'c : IsCompact K' :=
    hφc.isCompact.inter_right (isOpen_biUnion fun z _ => isOpen_ball).isClosed_compl
  have hψ0 : ∀ y ∉ K', ψ y = 0 := by
    intro y hy
    simp only [hK', mem_inter_iff, not_and_or, mem_compl_iff, not_not, mem_iUnion] at hy
    rcases hy with hy | ⟨z, hz, hyz⟩
    · simp [hψdef, image_eq_zero_of_notMem_tsupport hy]
    · simp [hψdef, sum_ballBump_eq_one hr hsep hz (mem_ball.1 hyz)]
  have hK'S : K' ⊆ U \ ↑S := by
    intro y hy
    refine ⟨hφU hy.1, fun hyS => hy.2 ?_⟩
    exact mem_iUnion₂.2 ⟨y, hyS, mem_ball_self hr⟩
  obtain ⟨hunif, hcont⟩ := hreg K' hK'S hK'c
  have hUS : IsOpen (U \ ↑S) := hU.sdiff S.finite_toSet.isClosed
  have hsub : ∀ z : RealFourSpace, closedBall z (2 * r) ⊆ ball z (3 * r) := fun z =>
    closedBall_subset_ball (by linarith)
  have hIz : ∀ z ∈ S, ∀ᶠ n in (l : Filter ι),
      Integrable (fun y => (ballBump r z y * φ y) * u n y) := by
    intro z hz
    filter_upwards [hloc z hz] with n hn
    refine integrable_of_continuousOn_of_eq_zero_off_compact isOpen_ball (isCompact_closedBall z (2 * r)) (hsub z) ?_ ?_
    · exact ((continuous_ballBump r z).mul hφ).continuousOn.mul hn
    · intro y hy; simp [ballBump_eq_zero_of_not_mem_closedBall hr hy]
  have hIz0 : ∀ z ∈ S, Integrable (fun y => (ballBump r z y * φ y) * v y) := by
    intro z hz
    refine integrable_of_continuousOn_of_eq_zero_off_compact isOpen_ball (isCompact_closedBall z (2 * r)) (hsub z) ?_ ?_
    · exact ((continuous_ballBump r z).mul hφ).continuousOn.mul (hv.mono (hSU z hz))
    · intro y hy; simp [ballBump_eq_zero_of_not_mem_closedBall hr hy]
  have hIψ : ∀ᶠ n in (l : Filter ι), Integrable (fun y => ψ y * u n y) := by
    filter_upwards [hcont] with n hn
    obtain ⟨O, hO, hKO, hnO⟩ := hn
    exact integrable_of_continuousOn_of_eq_zero_off_compact hO hK'c hKO (hψc.continuousOn.mul hnO) fun y hy => by simp [hψ0 y hy]
  have hIψ0 : Integrable (fun y => ψ y * v y) :=
    integrable_of_continuousOn_of_eq_zero_off_compact hUS hK'c hK'S (hψc.continuousOn.mul (hv.mono sdiff_subset))
      fun y hy => by simp [hψ0 y hy]
  have hLz : ∀ z ∈ S, Tendsto (fun n => ∫ y, (ballBump r z y * φ y) * u n y) (l : Filter ι)
      (𝓝 ((∫ y, (ballBump r z y * φ y) * v y) + c z * φ z)) := by
    intro z hz
    have e1 : ∀ w : RealFourSpace → ℝ, (∫ y in ball z (3 * r), (ballBump r z y * φ y) * w y) =
        ∫ y, (ballBump r z y * φ y) * w y := by
      intro w
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      have : y ∉ closedBall z (2 * r) := fun h => hy (hsub z h)
      simp [ballBump_eq_zero_of_not_mem_closedBall hr this]
    have hzz : ballBump r z z = 1 := ballBump_eq_one hr (by rw [dist_self]; exact hr.le)
    have h := hatom z hz (fun y => ballBump r z y * φ y) ((continuous_ballBump r z).mul hφ).continuousOn
      (closedBall z (2 * r)) (hsub z) (isCompact_closedBall z (2 * r))
      (fun y hy => by simp [ballBump_eq_zero_of_not_mem_closedBall hr hy.2])
    beta_reduce at h
    rw [e1 v, hzz, one_mul] at h
    exact h.congr fun n => e1 (u n)
  have hLψ := tendsto_integral_mul_of_tendstoUniformlyOn hK'c hψc hψ0 hunif hIψ hIψ0
  have hsum := (tendsto_finsetSum S hLz).add hLψ
  have split : ∀ w : RealFourSpace → ℝ, ∀ y, (∑ z ∈ S, (ballBump r z y * φ y) * w y) + ψ y * w y = φ y * w y := by
    intro w y
    rw [hψdef, ← Finset.sum_mul, ← Finset.sum_mul]
    ring
  have eq_u : ∀ᶠ n in (l : Filter ι), (∑ z ∈ S, ∫ y, (ballBump r z y * φ y) * u n y) +
      ∫ y, ψ y * u n y = ∫ y, φ y * u n y := by
    filter_upwards [(eventually_all_finset S).2 hIz, hIψ] with n hn hψn
    rw [← integral_finsetSum S hn, ← integral_add (integrable_finsetSum S hn) hψn]
    exact congrArg _ (funext fun y => split (u n) y)
  have eq_v : (∑ z ∈ S, ∫ y, (ballBump r z y * φ y) * v y) + ∫ y, ψ y * v y = ∫ y, φ y * v y := by
    rw [← integral_finsetSum S hIz0, ← integral_add (integrable_finsetSum S hIz0) hIψ0]
    exact congrArg _ (funext fun y => split v y)
  have h := hsum.congr' eq_u
  rwa [Finset.sum_add_distrib, add_right_comm, eq_v] at h

end IntegralLimitAtoms
end MonopoleEquations
