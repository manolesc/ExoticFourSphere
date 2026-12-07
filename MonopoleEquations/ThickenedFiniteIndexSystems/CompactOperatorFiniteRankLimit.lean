import MonopoleEquations.ThickenedFiniteIndexSystems.FiniteIndexRelativeSign
open scoped Topology
noncomputable section
namespace MonopoleEquations
namespace OrthogonalProjectionFiniteRank

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

theorem norm_sub_starProjection_le (V : Submodule ℝ F) [FiniteDimensional ℝ V] (u y : F) (hy : y ∈ V) :
    ‖u - V.starProjection u‖ ≤ ‖u - y‖ := by
  have hmin := V.starProjection_minimal u
  rw [hmin]
  exact ciInf_le ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩ (⟨y, hy⟩ : V)

theorem isFiniteRank_starProjection_comp (V : Submodule ℝ F) [FiniteDimensional ℝ V] (K : E →L[ℝ] F) :
    IsFiniteRank (V.starProjection ∘L K) := by
  have hle : (V.starProjection ∘L K).range ≤ V := by
    rintro _ ⟨x, rfl⟩
    exact Submodule.starProjection_apply_mem V (K x)
  exact Submodule.finiteDimensional_of_le hle

end OrthogonalProjectionFiniteRank

theorem compactIsFiniteRankLimitOfComplete : CompactIsFiniteRankLimitOfComplete := by
  intro E _ _ _ F _ _ _ K hK
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  have hc : IsCompact (closure (K '' Metric.closedBall 0 1)) :=
    hK.isCompact_closure_image_closedBall 1
  obtain ⟨t, ht, hcov⟩ := Metric.totallyBounded_iff.1 hc.totallyBounded (ε / 2) (by positivity)
  let V : Submodule ℝ F := Submodule.span ℝ t
  have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ ht
  refine ⟨V.starProjection ∘L K, OrthogonalProjectionFiniteRank.isFiniteRank_starProjection_comp V K, ?_⟩
  have hb : ‖K - V.starProjection ∘L K‖ ≤ ε / 2 := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun x hx => ?_
    have hmem : K x ∈ closure (K '' Metric.closedBall 0 1) :=
      subset_closure ⟨x, by simp [hx], rfl⟩
    obtain ⟨y, hyt, hy⟩ := Set.mem_iUnion₂.1 (hcov hmem)
    have hyV : y ∈ V := Submodule.subset_span hyt
    calc ‖(K - V.starProjection ∘L K) x‖ = ‖K x - V.starProjection (K x)‖ := rfl
      _ ≤ ‖K x - y‖ := OrthogonalProjectionFiniteRank.norm_sub_starProjection_le V (K x) y hyV
      _ ≤ ε / 2 := by
        have := Metric.mem_ball.1 hy
        rw [dist_eq_norm] at this
        exact this.le
  rw [dist_eq_norm]
  linarith

instance instFactCompactIsFiniteRankLimitOfComplete : Fact CompactIsFiniteRankLimitOfComplete := ⟨compactIsFiniteRankLimitOfComplete⟩

end MonopoleEquations
