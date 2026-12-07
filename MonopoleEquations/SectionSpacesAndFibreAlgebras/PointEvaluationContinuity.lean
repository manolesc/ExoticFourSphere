import MonopoleEquations.SectionSpacesAndFibreAlgebras.PointEvaluationNormBounds
open scoped Topology RealInnerProductSpace ContDiff Manifold
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace CompactManifoldPointEvaluation

section
variable [Fact ContinuousExtensionProperties] {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {κ : TransitionCocycle 𝒜 W}

theorem exists_cocycleSection_seq_tendsto_toCompletedLevel (σ : InnerProductScale κ.smoothSections) (m : ℕ) (y : σ.CompletedLevel m) :
    ∃ u : ℕ → κ.smoothSections, Tendsto (fun n => σ.toCompletedLevel m (u n)) atTop (𝓝 y) := by
  obtain ⟨-, -, hd, -⟩ := (Fact.out : ContinuousExtensionProperties) κ.smoothSections σ κ.smoothSections σ m m
  obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.1 (hd y)
  choose u hu using hs
  exact ⟨u, by convert hlim using 1; exact funext hu⟩

theorem continuousOn_pointEvaluation (σ : InnerProductScale κ.smoothSections) (m : ℕ) (C : ℝ) (hev : ∀ a x, ‖pointEvaluation σ m a x‖ ≤ C)
    (hspec : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ u, pointEvaluation σ m a x (σ.toCompletedLevel m u) = u.1 a x) (y : σ.CompletedLevel m) (a : Fin 𝒜.numCharts) :
    ContinuousOn (fun x => pointEvaluation σ m a x y) (𝒜.chartTarget a) := by
  obtain ⟨u, hlim⟩ := exists_cocycleSection_seq_tendsto_toCompletedLevel σ m y
  have hδ := tendsto_iff_norm_sub_tendsto_zero.1 hlim
  have hU : TendstoUniformlyOn (fun n x => pointEvaluation σ m a x (σ.toCompletedLevel m (u n))) (fun x => pointEvaluation σ m a x y)
      atTop (𝒜.chartTarget a) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hc : Tendsto (fun n => C * ‖σ.toCompletedLevel m (u n) - y‖) atTop (𝓝 0) := by
      simpa using hδ.const_mul C
    filter_upwards [hc.eventually (gt_mem_nhds hε)] with n hn x _
    rw [dist_eq_norm, ← map_sub]
    calc ‖pointEvaluation σ m a x (y - σ.toCompletedLevel m (u n))‖ ≤ ‖pointEvaluation σ m a x‖ * ‖y - σ.toCompletedLevel m (u n)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ C * ‖σ.toCompletedLevel m (u n) - y‖ := by
          rw [norm_sub_rev]; exact mul_le_mul_of_nonneg_right (hev a x) (norm_nonneg _)
      _ < ε := hn
  exact hU.continuousOn (Eventually.frequently (Eventually.of_forall fun n =>
    ((u n).2.1.1 a).continuousOn.congr fun x hx => hspec a x hx (u n)))
end

theorem eq_zero_of_pointEvaluation_eq_zero [Fact ContinuousExtensionProperties] [Fact InclusionProperties] [Fact CoordinateScaleCompactInjective] {X : Type} [TopologicalSpace X]
    [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X]
    [BorelSpace X] {𝒜 : FiniteAtlas X} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {κ : TransitionCocycle 𝒜 W} (hκ : κ.IsOrthogonalCocycle) (σ : InnerProductScale κ.smoothSections) (hco : IsEquivalentToCoordinateNorm σ) (m : ℕ)
    (K : CompactShrinking 𝒜) (C : ℝ) (hC : 0 ≤ C) (hev : ∀ a x, ‖pointEvaluation σ m a x‖ ≤ C)
    (hspec : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ u, pointEvaluation σ m a x (σ.toCompletedLevel m u) = u.1 a x) (y : σ.CompletedLevel m)
    (hy : ∀ a, ∀ x ∈ 𝒜.chartTarget a, pointEvaluation σ m a x y = 0) : y = 0 := by
  obtain ⟨hE0, -⟩ := (Fact.out : ContinuousExtensionProperties) κ.smoothSections σ κ.smoothSections σ 0 0
  have hincl := (((Fact.out : ContinuousExtensionProperties) κ.smoothSections σ κ.smoothSections σ m 0).2.2.2.2.2.1 (Nat.zero_le m)).1
  obtain ⟨u, hlim⟩ := exists_cocycleSection_seq_tendsto_toCompletedLevel σ m y
  have hδ := tendsto_iff_norm_sub_tendsto_zero.1 hlim
  have hpt : ∀ n a x, ‖(u n).1 a x‖ ≤ C * ‖σ.toCompletedLevel m (u n) - y‖ := by
    intro n a x
    by_cases hx : x ∈ 𝒜.chartTarget a
    · rw [← hspec a x hx (u n), ← sub_zero (pointEvaluation σ m a x (σ.toCompletedLevel m (u n))), ← hy a x hx, ← map_sub]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hev a x) (norm_nonneg _))
    · rw [(u n).2.2 a x hx, norm_zero]; positivity
  obtain ⟨C0, hC0p, hC0⟩ := hco K 0
  set V := ∑ b, volume.real (K.compactPiece b) with hVdef
  have hV : 0 ≤ V := Finset.sum_nonneg fun _ _ => measureReal_nonneg
  have hfn : ∀ n b, integralJetNormSq (K.compactPiece b) 0 ((u n).1 b) ≤ (C * ‖σ.toCompletedLevel m (u n) - y‖) ^ 2 * volume.real (K.compactPiece b) := by
    intro n b
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    apply norm_setIntegral_le_of_norm_le_const (K.isCompact b).measure_lt_top
    intro x _
    rw [jetNormSq_zero, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hpt n b x) 2
  have hcn : ∀ n, K.jetNormSq 0 (u n).1 ≤ (C * ‖σ.toCompletedLevel m (u n) - y‖) ^ 2 * V := by
    intro n; unfold CompactShrinking.jetNormSq; rw [hVdef, Finset.mul_sum]
    exact Finset.sum_le_sum fun b _ => hfn n b
  have hnrm : ∀ n, ‖σ.toCompletedLevel 0 (u n)‖ ≤ √(C0 * V) * C * ‖σ.toCompletedLevel m (u n) - y‖ := by
    intro n
    rw [hE0, InnerProductScale.levelNorm]
    calc √(σ.innerForm 0 (u n) (u n)) ≤ √(C0 * ((C * ‖σ.toCompletedLevel m (u n) - y‖) ^ 2 * V)) :=
          Real.sqrt_le_sqrt ((hC0 (u n)).1.trans (mul_le_mul_of_nonneg_left (hcn n) hC0p.le))
      _ = √(C0 * V) * C * ‖σ.toCompletedLevel m (u n) - y‖ := by
          rw [show C0 * ((C * ‖σ.toCompletedLevel m (u n) - y‖) ^ 2 * V) = (C0 * V) * (C * ‖σ.toCompletedLevel m (u n) - y‖) ^ 2 by
            ring, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
          ring
  have h0 : Tendsto (fun n => σ.toCompletedLevel 0 (u n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) hnrm ?_
    simpa using hδ.const_mul (√(C0 * V) * C)
  have h1 := ((σ.inclusion m 0).continuous.tendsto y).comp hlim
  simp only [Function.comp_def, hincl] at h1
  have h2 := tendsto_nhds_unique h1 h0
  have hinj := ((Fact.out : InclusionProperties) κ.smoothSections σ).1 ((Fact.out : CoordinateScaleCompactInjective) X 𝒜 W κ hκ σ hco).2 m 0
    (Nat.zero_le m)
  exact hinj (by rw [h2, map_zero])

end CompactManifoldPointEvaluation
end MonopoleEquations
