import MonopoleEquations.ThickenedFiniteIndexSystems.NormScaleInclusionCompletedLevels
open scoped Topology RealInnerProductSpace
open Filter
noncomputable section
namespace MonopoleEquations
namespace NormScaleInclusion
open InnerProductScale
variable {S : Type} [AddCommGroup S] [Module ℝ S] (σ : InnerProductScale S) [Fact ContinuousExtensionProperties]

theorem exists_toCompletedLevel_eq_of_forall_inclusion_eq (hI : σ.HasInjectiveInclusion) (hC : σ.IsCompleteAllLevels) (k : ℕ) (x : σ.CompletedLevel k)
    (hx : ∀ m, k ≤ m → ∃ y : σ.CompletedLevel m, σ.inclusion m k y = x) : ∃ s, σ.toCompletedLevel k s = x := by
  choose y hy using fun m : ℕ => hx (k + m) (Nat.le_add_right k m)
  have compat : ∀ l m, l ≤ m → σ.inclusion (k + m) (k + l) (y m) = y l := by
    intro l m h
    apply injective_inclusion σ hI (Nat.le_add_right k l)
    rw [inclusion_inclusion σ (Nat.le_add_right k l) (Nat.add_le_add_left h k), hy, hy]
  have := fun m : ℕ => Metric.denseRange_iff.1 (denseRange_toCompletedLevel σ (k + m)) (y m) (1 / ((m : ℝ) + 1))
    (by positivity)
  choose u hu using this
  have bound : ∀ l m, l ≤ m → ‖σ.toCompletedLevel (k + l) (u m) - y l‖ < 1 / ((m : ℝ) + 1) := by
    intro l m h
    rw [← compat l m h, ← inclusion_toCompletedLevel σ (Nat.add_le_add_left h k) (u m), ← map_sub]
    refine lt_of_le_of_lt (norm_inclusion_apply_le σ (Nat.add_le_add_left h k) _) ?_
    rw [← dist_eq_norm, dist_comm]; exact hu m
  have bound0 : ∀ m, ‖σ.toCompletedLevel k (u m) - x‖ < 1 / ((m : ℝ) + 1) := by
    intro m
    rw [← hy m, ← inclusion_toCompletedLevel σ (Nat.le_add_right k m) (u m), ← map_sub]
    refine lt_of_le_of_lt (norm_inclusion_apply_le σ (Nat.le_add_right k m) _) ?_
    rw [← dist_eq_norm, dist_comm]; exact hu m
  have hcau : ∀ L, σ.IsFundamentalSeq L u := by
    intro L ε hε
    obtain ⟨n0, hn0⟩ := exists_nat_one_div_lt (half_pos hε)
    have key : ∀ m, max n0 L ≤ m → L ≤ m ∧ 1 / ((m : ℝ) + 1) ≤ 1 / ((n0 : ℝ) + 1) := by
      intro m hm
      refine ⟨le_trans (le_max_right _ _) hm, one_div_le_one_div_of_le (by positivity) ?_⟩
      have : n0 ≤ m := le_trans (le_max_left _ _) hm
      have : (n0 : ℝ) ≤ m := by exact_mod_cast this
      linarith
    refine ⟨max n0 L, fun m hm n hn => ?_⟩
    obtain ⟨hmL, fm⟩ := key m hm
    obtain ⟨hnL, fn⟩ := key n hn
    have e1 := bound L m hmL
    have e2 := bound L n hnL
    calc σ.levelNorm L (u m - u n) ≤ σ.levelNorm (k + L) (u m - u n) := levelNorm_mono σ (Nat.le_add_left L k) _
      _ = ‖(σ.toCompletedLevel (k + L) (u m) - y L) - (σ.toCompletedLevel (k + L) (u n) - y L)‖ := by
          rw [← norm_toCompletedLevel, map_sub]; congr 1; abel
      _ ≤ ‖σ.toCompletedLevel (k + L) (u m) - y L‖ + ‖σ.toCompletedLevel (k + L) (u n) - y L‖ := norm_sub_le _ _
      _ < ε := by linarith
  obtain ⟨s, hs⟩ := hC u hcau
  have t1 : Tendsto (fun n => σ.toCompletedLevel k (u n)) atTop (𝓝 (σ.toCompletedLevel k s)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact (hs k).congr fun n => by rw [← map_sub, norm_toCompletedLevel]
  have t2 : Tendsto (fun n => σ.toCompletedLevel k (u n)) atTop (𝓝 x) :=
    tendsto_toCompletedLevel_of_dist_lt σ fun n => by rw [dist_eq_norm]; exact bound0 n
  exact ⟨s, tendsto_nhds_unique t1 t2⟩

theorem isFiniteRankLimit_inclusion [Fact CompactIsFiniteRankLimitOfComplete] (hR : σ.HasCompactEmbedding) {j k : ℕ} (h : k < j) :
    IsFiniteRankLimit (σ.inclusion j k) := by
  apply (Fact.out : CompactIsFiniteRankLimitOfComplete) (σ.CompletedLevel j) (σ.CompletedLevel k) (σ.inclusion j k)
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall
    (σ.inclusion j k : σ.CompletedLevel j →ₗ[ℝ] σ.CompletedLevel k) one_pos).2 ?_
  show IsCompact (closure (σ.inclusion j k '' Metric.closedBall 0 1))
  rw [isCompact_iff_isSeqCompact]
  intro z hz
  have hx : ∀ n : ℕ, ∃ x ∈ Metric.closedBall (0 : σ.CompletedLevel j) 1,
      dist (z n) (σ.inclusion j k x) < 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨b, ⟨x, hx, rfl⟩, hb⟩ :=
      Metric.mem_closure_iff.1 (hz n) _ (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))
    exact ⟨x, hx, hb⟩
  choose x hxB hxz using hx
  have hu : ∀ n : ℕ, ∃ v : S, dist (σ.toCompletedLevel j v) (x n) < 1 / ((n : ℝ) + 1) := fun n => by
    obtain ⟨v, hv⟩ := Metric.denseRange_iff.1 (denseRange_toCompletedLevel σ j) (x n) _
      (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))
    exact ⟨v, by rw [dist_comm]; exact hv⟩
  choose u hu using hu
  have hbd : ∀ n, σ.levelNorm (k + 1) (u n) ≤ 2 := by
    intro n
    refine (levelNorm_mono σ (Nat.succ_le_of_lt h) (u n)).trans ?_
    rw [← norm_toCompletedLevel]
    have h1 : ‖x n‖ ≤ 1 := by simpa using hxB n
    have h2 := hu n
    rw [dist_eq_norm] at h2
    have h3 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    calc ‖σ.toCompletedLevel j (u n)‖ = ‖(σ.toCompletedLevel j (u n) - x n) + x n‖ := by rw [sub_add_cancel]
      _ ≤ ‖σ.toCompletedLevel j (u n) - x n‖ + ‖x n‖ := norm_add_le _ _
      _ ≤ 2 := by linarith
  obtain ⟨φ, hφ, hc⟩ := hR k u 2 hbd
  have hcs : CauchySeq fun n => σ.toCompletedLevel k (u (φ n)) := by
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := hc ε hε
    exact ⟨N, fun m hm n hn => by
      rw [dist_eq_norm, ← map_sub, norm_toCompletedLevel]; exact hN m hm n hn⟩
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hcs
  have hd : ∀ n : ℕ, dist (σ.toCompletedLevel k (u n)) (z n) ≤ 2 / ((n : ℝ) + 1) := by
    intro n
    have e1 : dist (σ.toCompletedLevel k (u n)) (σ.inclusion j k (x n)) ≤ 1 / ((n : ℝ) + 1) := by
      rw [← inclusion_toCompletedLevel σ h.le (u n), dist_eq_norm, ← map_sub]
      exact (norm_inclusion_apply_le σ h.le _).trans (by rw [← dist_eq_norm]; exact (hu n).le)
    have e2 := (hxz n).le
    have e3 : 2 / ((n : ℝ) + 1) = 1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) := by ring
    calc _ ≤ dist (σ.toCompletedLevel k (u n)) (σ.inclusion j k (x n)) + dist (σ.inclusion j k (x n)) (z n) :=
          dist_triangle _ _ _
      _ ≤ 2 / ((n : ℝ) + 1) := by rw [dist_comm (σ.inclusion j k (x n))]; linarith
  have t : Tendsto (fun n : ℕ => 2 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 : ℝ)
    rw [mul_zero] at this
    exact this.congr fun n => by ring
  have hzd : Tendsto (fun n => dist (σ.toCompletedLevel k (u (φ n))) (z (φ n))) atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg) (fun n => hd (φ n)) (t.comp hφ.tendsto_atTop)
  have hza : Tendsto (z ∘ φ) atTop (𝓝 a) := ha.congr_dist hzd
  exact ⟨a, isClosed_closure.mem_of_tendsto hza (Eventually.of_forall fun n => hz (φ n)),
    φ, hφ, hza⟩

end NormScaleInclusion
end MonopoleEquations
