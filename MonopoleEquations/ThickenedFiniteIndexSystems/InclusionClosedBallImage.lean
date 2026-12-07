import MonopoleEquations.ThickenedFiniteIndexSystems.EllipticRegularity
open scoped Topology RealInnerProductSpace
open Filter
noncomputable section
namespace MonopoleEquations
namespace NormScaleInclusion

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem exists_mem_forall_norm_le (K : Set E) (hne : K.Nonempty) (hcl : IsClosed K) (hcv : Convex ℝ K) :
    ∃ v ∈ K, ∀ z ∈ K, ‖v‖ ≤ ‖z‖ := by
  obtain ⟨v, hv, h⟩ := exists_norm_eq_iInf_of_complete_convex hne hcl.isComplete hcv 0
  refine ⟨v, hv, fun z hz => ?_⟩
  have hb : BddBelow (Set.range fun w : K => ‖(0 : E) - w‖) :=
    ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩
  have := ciInf_le hb ⟨z, hz⟩
  have h' : ‖v‖ = ⨅ w : K, ‖(w : E)‖ := by simpa using h
  rw [h']
  simpa using this

theorem isClosed_image_closedBall (T : E →L[ℝ] F) (C : ℝ) :
    IsClosed (T '' Metric.closedBall 0 C) := by
  refine isClosed_of_closure_subset fun w hw => ?_
  obtain ⟨x, hxs, hxw⟩ := mem_closure_iff_seq_limit.1 hw
  choose e he hTe using hxs
  set K : ℕ → Set E := fun n => closure (convexHull ℝ (e '' Set.Ici n)) with hK
  have Kne : ∀ n, (K n).Nonempty := fun n =>
    ⟨e n, subset_closure (subset_convexHull ℝ _ ⟨n, Set.mem_Ici.2 le_rfl, rfl⟩)⟩
  have Kcv : ∀ n, Convex ℝ (K n) := fun n => (convex_convexHull ℝ _).closure
  have Kanti : ∀ n m, n ≤ m → K m ⊆ K n := fun n m h =>
    closure_mono (convexHull_mono (Set.image_mono (Set.Ici_subset_Ici.2 h)))
  have Kball : ∀ n, K n ⊆ Metric.closedBall 0 C := fun n =>
    closure_minimal (convexHull_min (by rintro _ ⟨m, -, rfl⟩; exact he m) (convex_closedBall 0 C))
      Metric.isClosed_closedBall
  have Ktail : ∀ ε > 0, ∃ N, ∀ n ≥ N, K n ⊆ T ⁻¹' Metric.closedBall w ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hxw ε hε
    refine ⟨N, fun n hn => closure_minimal (convexHull_min ?_ ?_) ?_⟩
    · rintro _ ⟨m, hm, rfl⟩
      have := hN m (le_trans hn hm)
      rw [← hTe m] at this
      exact Metric.mem_closedBall.2 this.le
    · exact (convex_closedBall w ε).linear_preimage (T : E →ₗ[ℝ] F)
    · exact Metric.isClosed_closedBall.preimage T.continuous
  choose y hyK hymin using fun n => exists_mem_forall_norm_le (K n) (Kne n) isClosed_closure (Kcv n)
  have ymono : ∀ n m, n ≤ m → ‖y n‖ ≤ ‖y m‖ := fun n m h => hymin n (y m) (Kanti n m h (hyK m))
  have ykey : ∀ n m, n ≤ m → ‖y n - y m‖ ^ 2 ≤ 2 * (‖y m‖ ^ 2 - ‖y n‖ ^ 2) := by
    intro n m h
    have hmid : (1 / 2 : ℝ) • (y n + y m) ∈ K n := by
      have := Kcv n (hyK n) (Kanti n m h (hyK m)) (by norm_num : (0:ℝ) ≤ 1 / 2)
        (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)
      simpa [smul_add] using this
    have h1 := hymin n _ hmid
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)] at h1
    have h2 := parallelogram_law_with_norm ℝ (y n) (y m)
    have h3 : ‖y n‖ ^ 2 ≤ ((1 / 2) * ‖y n + y m‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith
  have rmono : Monotone fun n => ‖y n‖ ^ 2 := fun n m h =>
    pow_le_pow_left₀ (norm_nonneg _) (ymono n m h) 2
  have rbdd : BddAbove (Set.range fun n => ‖y n‖ ^ 2) := by
    refine ⟨C ^ 2, ?_⟩
    rintro _ ⟨n, rfl⟩
    have := Kball n (hyK n)
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact pow_le_pow_left₀ (norm_nonneg _) this 2
  have rcs : CauchySeq fun n => ‖y n‖ ^ 2 := (tendsto_atTop_ciSup rmono rbdd).cauchySeq
  have ycs : CauchySeq y := by
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 rcs (ε ^ 2 / 2) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hN n hn
    rw [Real.dist_eq] at h1
    have h2 := ykey N n hn
    rw [dist_eq_norm, norm_sub_rev]
    have h3 : ‖y N - y n‖ ^ 2 < ε ^ 2 := by
      have := le_abs_self (‖y n‖ ^ 2 - ‖y N‖ ^ 2)
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 hε.le h3
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete ycs
  have hvB : v ∈ Metric.closedBall (0 : E) C :=
    Metric.isClosed_closedBall.mem_of_tendsto hv (Eventually.of_forall fun n => Kball n (hyK n))
  have hTy : Tendsto (fun n => T (y n)) atTop (𝓝 w) := by
    refine Metric.tendsto_atTop.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := Ktail (ε / 2) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have := Metric.mem_closedBall.1 (hN n hn (hyK n))
    linarith
  have hTv : Tendsto (fun n => T (y n)) atTop (𝓝 (T v)) := (T.continuous.tendsto v).comp hv
  exact ⟨v, hvB, tendsto_nhds_unique hTv hTy⟩

end NormScaleInclusion
end MonopoleEquations
