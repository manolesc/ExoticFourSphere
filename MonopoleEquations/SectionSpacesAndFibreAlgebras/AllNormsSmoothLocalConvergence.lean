import MonopoleEquations.SectionSpacesAndFibreAlgebras.AtlasJetNormScale
import MonopoleEquations.BubbleTreeModels.ThickenedRegion
import MonopoleEquations.ThickenedFiniteIndexSystems.ThickeningCompletionProperties
import MonopoleEquations.SectionSpacesAndFibreAlgebras.LevelNormConvergenceBounds
open scoped ContDiff Topology Manifold
open Set Filter Metric MeasureTheory
noncomputable section
namespace MonopoleEquations.SmoothConvergenceNorms

theorem jetNormSq_nonneg {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (k : ℕ) (f : RealFourSpace → A) (x : RealFourSpace) :
    0 ≤ jetNormSq k f x := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem integralJetNormSq_nonneg {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (K : Set RealFourSpace) (k : ℕ) (f : RealFourSpace → A) :
    0 ≤ integralJetNormSq K k f := integral_nonneg fun x => jetNormSq_nonneg k f x

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {κ : TransitionCocycle 𝒜 W}

theorem compactShrinking_jetNormSq_nonneg (K : CompactShrinking 𝒜) (k : ℕ) (u : 𝒜.LocalFamily W) : 0 ≤ K.jetNormSq k u :=
  Finset.sum_nonneg fun _ _ => integralJetNormSq_nonneg _ _ _

theorem tendstoSmoothLocally_of_tendstoInAllNorms [Fact ChartJetNormBound] (hκ : κ.IsOrthogonalCocycle) {σ : InnerProductScale κ.smoothSections} (hσ : IsEquivalentToCoordinateNorm σ) (K : CompactShrinking 𝒜)
    {ι : Type} {l : Filter ι} {u : ι → κ.smoothSections} {v : κ.smoothSections} (h : σ.TendstoInAllNorms l u v) (a : Fin 𝒜.numCharts) :
    TendstoSmoothLocally l (𝒜.chartTarget a) (fun n => (u n).1 a) (v.1 a) := by
  have hU : IsOpen (𝒜.chartTarget a) := (𝒜.chart a).open_target
  refine ⟨hU, v.2.1.1 a, fun x hx k => ?_⟩
  obtain ⟨ε0, hε0, hball⟩ := Metric.isOpen_iff.1 hU x hx
  have hL : IsCompact (closedBall x (ε0 / 2)) := isCompact_closedBall x _
  have hLU : closedBall x (ε0 / 2) ⊆ 𝒜.chartTarget a := (closedBall_subset_ball (by linarith)).trans hball
  obtain ⟨C, hC⟩ := (Fact.out : ChartJetNormBound) X 𝒜 W κ hκ K a _ k hL hLU
  obtain ⟨C2, hC2pos, hC2⟩ := hσ K (k + 4)
  refine ⟨ε0 / 2, by linarith, fun ε hε => ?_⟩
  have ht : Tendsto (fun n => max C 0 * C2 * σ.levelNorm (k + 4) (u n - v) ^ 2) l (𝓝 0) := by
    simpa using ((h (k + 4)).pow 2).const_mul (max C 0 * C2)
  filter_upwards [ht.eventually (gt_mem_nhds (pow_pos hε 2))] with n hn
  refine ⟨((u n).2.1.1 a).mono (ball_subset_closedBall.trans hLU), fun j hj y hy => ?_⟩
  have hy' : y ∈ closedBall x (ε0 / 2) := ball_subset_closedBall hy
  have hdiff : iteratedFDeriv ℝ j ((u n).1 a) y - iteratedFDeriv ℝ j (v.1 a) y =
      iteratedFDeriv ℝ j ((u n - v).1 a) y :=
    (iteratedFDeriv_sub_of_contDiffOn hU ((u n).2.1.1 a) (v.2.1.1 a) (hLU hy') j).symm
  rw [hdiff]
  have hcn := compactShrinking_jetNormSq_nonneg K (k + 4) (u n - v).1
  have hsq : ‖iteratedFDeriv ℝ j ((u n - v).1 a) y‖ ^ 2 < ε ^ 2 := calc
    _ ≤ jetNormSq k ((u n - v).1 a) y := norm_iteratedFDeriv_sq_le_sum _ _ hj
    _ ≤ C * K.jetNormSq (k + 4) (u n - v).1 := (hC (u n - v)).2 y hy'
    _ ≤ max C 0 * K.jetNormSq (k + 4) (u n - v).1 := mul_le_mul_of_nonneg_right (le_max_left _ _) hcn
    _ ≤ max C 0 * (C2 * σ.innerForm (k + 4) (u n - v) (u n - v)) :=
        mul_le_mul_of_nonneg_left (hC2 _).2 (le_max_right _ _)
    _ = max C 0 * C2 * σ.levelNorm (k + 4) (u n - v) ^ 2 := by rw [levelNorm_sq]; ring
    _ < ε ^ 2 := hn
  exact (lt_of_pow_lt_pow_left₀ 2 hε.le hsq).le

theorem tendstoInAllNorms_of_tendstoSmoothLocally {σ : InnerProductScale κ.smoothSections} (hσ : IsEquivalentToCoordinateNorm σ) (K : CompactShrinking 𝒜)
    {ι : Type} {l : Filter ι} {u : ι → κ.smoothSections} {v : κ.smoothSections}
    (h : ∀ a, TendstoSmoothLocally l (𝒜.chartTarget a) (fun n => (u n).1 a) (v.1 a)) : σ.TendstoInAllNorms l u v := by
  intro m
  obtain ⟨C, hC0, hC⟩ := hσ K m
  have hfn : ∀ a, Tendsto (fun n => integralJetNormSq (K.compactPiece a) m ((u n - v).1 a)) l (𝓝 0) := by
    intro a
    have hU : IsOpen (𝒜.chartTarget a) := (𝒜.chart a).open_target
    refine tendsto_zero_of_eventually_le_mul (c := ((m : ℝ) + 1) * volume.real (K.compactPiece a)) (by positivity) fun δ hδ => ?_
    filter_upwards [eventually_norm_iteratedFDeriv_sub_le (h a) (K.isCompact a) (K.subset_chartTarget a) m (min δ 1) (by positivity)] with n hn
    refine ⟨integralJetNormSq_nonneg _ _ _, ?_⟩
    have hpt : ∀ y ∈ K.compactPiece a, ‖jetNormSq m ((u n - v).1 a) y‖ ≤ ((m : ℝ) + 1) * δ := by
      intro y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (jetNormSq_nonneg _ _ _)]
      have hle : ∀ i ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ i ((u n - v).1 a) y‖ ^ 2 ≤ δ := by
        intro i hi
        have hb := hn y hy i (by simpa [Nat.lt_succ_iff] using hi)
        rw [← iteratedFDeriv_sub_of_contDiffOn hU ((u n).2.1.1 a) (v.2.1.1 a) (K.subset_chartTarget a hy) i] at hb
        have h0 := norm_nonneg (iteratedFDeriv ℝ i ((u n - v).1 a) y)
        have h1 : min δ 1 ≤ δ := min_le_left _ _
        have h2 : min δ 1 ≤ 1 := min_le_right _ _
        calc _ = ‖iteratedFDeriv ℝ i ((u n - v).1 a) y‖ * ‖iteratedFDeriv ℝ i ((u n - v).1 a) y‖ :=
              sq _
          _ ≤ min δ 1 * 1 := mul_le_mul hb (hb.trans h2) h0 (by positivity)
          _ ≤ δ := by rw [mul_one]; exact h1
      calc jetNormSq m ((u n - v).1 a) y ≤ ∑ i ∈ Finset.range (m + 1), δ := Finset.sum_le_sum hle
        _ = ((m : ℝ) + 1) * δ := by simp
    have hI := norm_setIntegral_le_of_norm_le_const ((K.isCompact a).measure_lt_top (μ := volume)) hpt
    calc integralJetNormSq (K.compactPiece a) m ((u n - v).1 a) ≤ ‖integralJetNormSq (K.compactPiece a) m ((u n - v).1 a)‖ := Real.le_norm_self _
      _ ≤ ((m : ℝ) + 1) * δ * volume.real (K.compactPiece a) := hI
      _ = ((m : ℝ) + 1) * volume.real (K.compactPiece a) * δ := by ring
  have hcn : Tendsto (fun n => K.jetNormSq m (u n - v).1) l (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset (Fin 𝒜.numCharts)) (fun a _ => hfn a)
    simpa [CompactShrinking.jetNormSq] using this
  have hip : Tendsto (fun n => σ.innerForm m (u n - v) (u n - v)) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hcn.const_mul C) (fun n => levelInner_self_nonneg _ _ _) (fun n => (hC _).1)
  have := (Real.continuous_sqrt.tendsto 0).comp hip
  simpa [InnerProductScale.levelNorm, Function.comp_def] using this

theorem iteratedFDerivTwoDistBoundedOnCompacts_of_dist_le_mul [Fact ChartJetNormBound] (hκ : κ.IsOrthogonalCocycle) {σ : InnerProductScale κ.smoothSections} (hσ : IsEquivalentToCoordinateNorm σ) (K : CompactShrinking 𝒜)
    {A : Type} [PseudoMetricSpace A] {D : Set A} {u : A → κ.smoothSections} {C : NNReal}
    (hL : LipschitzOnWith C (fun ζ => σ.toCompletedLevel (7 + 1) (u ζ)) D) (a : Fin 𝒜.numCharts) :
    IteratedFDerivTwoDistBoundedOnCompacts D (𝒜.chartTarget a) (fun ζ => (u ζ).1 a) := by
  intro L hLU hL'
  have hU : IsOpen (𝒜.chartTarget a) := (𝒜.chart a).open_target
  obtain ⟨C1, hC1⟩ := (Fact.out : ChartJetNormBound) X 𝒜 W κ hκ K a L 2 hL' hLU
  obtain ⟨C2, hC2pos, hC2⟩ := hσ K (2 + 4)
  have hc0 : 0 ≤ max C1 0 * C2 := mul_nonneg (le_max_right _ _) hC2pos.le
  refine ⟨√(max C1 0 * C2) * C, fun ζ hζ ζ' hζ' x hx j hj => ?_⟩
  have hdiff : iteratedFDeriv ℝ j ((u ζ).1 a) x - iteratedFDeriv ℝ j ((u ζ').1 a) x =
      iteratedFDeriv ℝ j ((u ζ - u ζ').1 a) x :=
    (iteratedFDeriv_sub_of_contDiffOn hU ((u ζ).2.1.1 a) ((u ζ').2.1.1 a) (hLU hx) j).symm
  rw [hdiff]
  have hd : ‖σ.toCompletedLevel (7 + 1) (u ζ - u ζ')‖ ≤ C * dist ζ ζ' := by
    have := hL.dist_le_mul ζ hζ ζ' hζ'
    rwa [dist_eq_norm, ← map_sub] at this
  have hcn := compactShrinking_jetNormSq_nonneg K (2 + 4) (u ζ - u ζ').1
  have hsq : ‖iteratedFDeriv ℝ j ((u ζ - u ζ').1 a) x‖ ^ 2 ≤
      (√(max C1 0 * C2) * C * dist ζ ζ') ^ 2 := calc
    _ ≤ jetNormSq 2 ((u ζ - u ζ').1 a) x := norm_iteratedFDeriv_sq_le_sum _ _ hj
    _ ≤ C1 * K.jetNormSq (2 + 4) (u ζ - u ζ').1 := (hC1 (u ζ - u ζ')).2 x hx
    _ ≤ max C1 0 * K.jetNormSq (2 + 4) (u ζ - u ζ').1 := mul_le_mul_of_nonneg_right (le_max_left _ _) hcn
    _ ≤ max C1 0 * (C2 * σ.innerForm (2 + 4) (u ζ - u ζ') (u ζ - u ζ')) :=
        mul_le_mul_of_nonneg_left (hC2 _).2 (le_max_right _ _)
    _ ≤ max C1 0 * (C2 * σ.innerForm (7 + 1) (u ζ - u ζ') (u ζ - u ζ')) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (inner_self_mono σ _ (by norm_num)) hC2pos.le)
          (le_max_right _ _)
    _ = max C1 0 * C2 * ‖σ.toCompletedLevel (7 + 1) (u ζ - u ζ')‖ ^ 2 := by rw [norm_toCompletedLevel_sq]; ring
    _ ≤ max C1 0 * C2 * (C * dist ζ ζ') ^ 2 := by gcongr
    _ = _ := by simp only [mul_pow, Real.sq_sqrt hc0]; ring
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

end
end MonopoleEquations.SmoothConvergenceNorms
