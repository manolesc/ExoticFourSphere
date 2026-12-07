import MonopoleEquations.RoundFourSphere.WeightedIntegralInnerProduct
open scoped ContDiff Topology RealInnerProductSpace Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace CompletedLevelJetControl

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem jetNormSq_nonneg (k : ℕ) (f : RealFourSpace → W) (x : RealFourSpace) : 0 ≤ jetNormSq k f x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem integralJetNormSq_nonneg {K : Set RealFourSpace} (hK : IsCompact K) (k : ℕ) (f : RealFourSpace → W) : 0 ≤ integralJetNormSq K k f :=
  setIntegral_nonneg hK.measurableSet fun x _ => jetNormSq_nonneg k f x

theorem sq_norm_iteratedFDeriv_le_jetNormSq {k j : ℕ} (hj : j ≤ k) (f : RealFourSpace → W) (x : RealFourSpace) :
    ‖iteratedFDeriv ℝ j f x‖ ^ 2 ≤ jetNormSq k f x :=
  Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i f x‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hj))

theorem eventually_norm_iteratedFDeriv_le_of_tendstoSmoothLocally {ι : Type} {l : Filter ι} {f : ι → RealFourSpace → W} (hS : TendstoSmoothLocally l univ f 0) {K : Set RealFourSpace}
    (hK : IsCompact K) (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in l, ∀ y ∈ K, ∀ j ≤ m, ‖iteratedFDeriv ℝ j (f n) y‖ ≤ δ := by
  have := fun x => hS.tendsto_iteratedFDeriv x (mem_univ x) m
  choose ρ hρ0 hρ using this
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover (fun x => ball x (ρ x)) fun x _ => ball_mem_nhds x (hρ0 x)
  have hev : ∀ᶠ n in l, ∀ x ∈ t, ∀ j ≤ m, ∀ y ∈ ball x (ρ x), ‖iteratedFDeriv ℝ j (f n) y -
      iteratedFDeriv ℝ j (0 : RealFourSpace → W) y‖ ≤ δ :=
    (Filter.eventually_all_finset t).2 fun x _ => (hρ x δ hδ).mono fun n hn => hn.2
  filter_upwards [hev] with n hn y hy j hj
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (ht hy)
  have h := hn x hx j hj y hyx
  have h0 : iteratedFDeriv ℝ j (0 : RealFourSpace → W) y = 0 := by
    have : (0 : RealFourSpace → W) = fun _ => 0 := rfl
    rw [this, iteratedFDeriv_fun_zero]; rfl
  rwa [h0, sub_zero] at h

theorem eventually_jetNormSq_le_of_tendstoSmoothLocally {ι : Type} {l : Filter ι} {f : ι → RealFourSpace → W} (hS : TendstoSmoothLocally l univ f 0) {K : Set RealFourSpace}
    (hK : IsCompact K) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in l, ∀ y ∈ K, jetNormSq m (f n) y ≤ ε := by
  have hm : (0 : ℝ) < m + 1 := by positivity
  filter_upwards [eventually_norm_iteratedFDeriv_le_of_tendstoSmoothLocally hS hK m (Real.sqrt_pos.2 (div_pos hε hm))] with n hn y hy
  have hb : ∀ j ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ j (f n) y‖ ^ 2 ≤ ε / (m + 1) := by
    intro j hj
    have h := hn y hy j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
    calc ‖iteratedFDeriv ℝ j (f n) y‖ ^ 2 ≤ (√(ε / (m + 1))) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h 2
      _ = ε / (m + 1) := Real.sq_sqrt (div_pos hε hm).le
  calc jetNormSq m (f n) y ≤ (Finset.range (m + 1)).card • (ε / (m + 1)) := Finset.sum_le_card_nsmul _ _ _ hb
    _ = ε := by
      rw [Finset.card_range, nsmul_eq_mul]; push_cast; field_simp

theorem tendsto_integralJetNormSq_zero {ι : Type} {l : Filter ι} {f : ι → RealFourSpace → W} (hS : TendstoSmoothLocally l univ f 0) {K : Set RealFourSpace}
    (hK : IsCompact K) (m : ℕ) : Tendsto (fun n => integralJetNormSq K m (f n)) l (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le (integralJetNormSq_nonneg hK m _),
    fun ε hε => ?_⟩
  set V := volume.real K
  have hV : 0 ≤ V := measureReal_nonneg
  have hε' : 0 < ε / (V + 1) := div_pos hε (by positivity)
  filter_upwards [eventually_jetNormSq_le_of_tendstoSmoothLocally hS hK m hε'] with n hn
  have h1 : ‖integralJetNormSq K m (f n)‖ ≤ ε / (V + 1) * V :=
    norm_setIntegral_le_of_norm_le_const hK.measure_lt_top fun y hy => by
      rw [Real.norm_of_nonneg (jetNormSq_nonneg m _ y)]; exact hn y hy
  have h2 : ε / (V + 1) * V < ε := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
  exact (Real.le_norm_self _).trans_lt (h1.trans_lt h2)
end

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (T : InversionChartPair X)
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {κ : TransitionCocycle T.toFiniteAtlas W}

theorem contDiffOn_smoothSections_apply (u : κ.smoothSections) (a : Fin T.toFiniteAtlas.numCharts) : ContDiffOn ℝ ∞ (u.1 a) univ := by
  have := (u.2 : κ.IsSmoothSection u.1 ∧ _).1.1 a; rwa [WeightedIntegralInnerProduct.chartTarget_eq_univ] at this

theorem compactShrinking_jetNormSq_nonneg (K : CompactShrinking T.toFiniteAtlas) (k : ℕ) (u : T.toFiniteAtlas.LocalFamily W) : 0 ≤ K.jetNormSq k u :=
  Finset.sum_nonneg fun a _ => integralJetNormSq_nonneg (K.isCompact a) k _

theorem jetNormSq_le_succ [Fact LocalJetEstimates] (K : CompactShrinking T.toFiniteAtlas) (k : ℕ) (u : κ.smoothSections) :
    K.jetNormSq k u.1 ≤ K.jetNormSq (k + 1) u.1 :=
  Finset.sum_le_sum fun a _ => (((Fact.out : LocalJetEstimates) W W W (K.compactPiece a) univ k (K.isCompact a) isOpen_univ
    (subset_univ _)).2.2.2.2 (u.1 a) (u.1 a) (contDiffOn_smoothSections_apply T u a) (contDiffOn_smoothSections_apply T u a)).2.2.2.2

theorem norm_toCompletedLevel_sq [Fact ContinuousExtensionProperties] (σ : InnerProductScale κ.smoothSections) (k : ℕ) (u : κ.smoothSections) :
    ‖σ.toCompletedLevel k u‖ ^ 2 = σ.innerForm k u u := by
  rw [((Fact.out : ContinuousExtensionProperties) _ σ _ σ k k).1 u]
  exact Real.sq_sqrt ((σ.inner_zero_self_nonneg u).trans (σ.inner_zero_le k u))

theorem exists_norm_iteratedFDeriv_le_toCompletedLevel [Fact ChartJetNormBound] [Fact AtlasShrinkingExists] [Fact LocalJetEstimates] [Fact ContinuousExtensionProperties] (σ : InnerProductScale κ.smoothSections)
    (hκ : κ.IsOrthogonalCocycle) (hσ : IsEquivalentToCoordinateNorm σ) {W' : Type} [NormedAddCommGroup W'] [InnerProductSpace ℝ W']
    [FiniteDimensional ℝ W'] (f : RealFourSpace → W →L[ℝ] W') (a : Fin T.toFiniteAtlas.numCharts) (L : Set RealFourSpace) (hf : ContDiff ℝ ∞ f)
    (hL : IsCompact L) : ∃ C, ∀ u : κ.smoothSections, ∀ y ∈ L, ∀ j ≤ 2,
      ‖iteratedFDeriv ℝ j (fun y => f y (u.1 a y)) y‖ ≤ C * ‖σ.toCompletedLevel 8 u‖ := by
  obtain ⟨K⟩ := ((Fact.out : AtlasShrinkingExists) X T.toFiniteAtlas).2.1
  obtain ⟨C1, hC1⟩ := ((Fact.out : LocalJetEstimates) W W' W' L univ 2 hL isOpen_univ (subset_univ _)).1 f
    hf.contDiffOn
  obtain ⟨C2, hC2⟩ := (Fact.out : ChartJetNormBound) X T.toFiniteAtlas W κ hκ K a L 2 hL
    (by rw [WeightedIntegralInnerProduct.chartTarget_eq_univ]; exact subset_univ _)
  obtain ⟨C3, hC3, hC3'⟩ := hσ K 8
  refine ⟨√(max C1 0 * (max C2 0 * C3)), fun u y hy j hj => ?_⟩
  have e1 := (hC1 (u.1 a) (contDiffOn_smoothSections_apply T u a) y hy).trans
    (mul_le_mul_of_nonneg_right (le_max_left C1 0) (jetNormSq_nonneg _ _ _))
  have e2 := ((hC2 u).2 y hy).trans
    (mul_le_mul_of_nonneg_right (le_max_left C2 0) (compactShrinking_jetNormSq_nonneg T K _ _))
  have e3 : K.jetNormSq (2 + 4) u.1 ≤ K.jetNormSq 8 u.1 := (jetNormSq_le_succ T K 6 u).trans (jetNormSq_le_succ T K 7 u)
  have e4 := (hC3' u).2
  have h0 : (0 : ℝ) ≤ max C1 0 := le_max_right _ _
  have h0' : (0 : ℝ) ≤ max C2 0 := le_max_right _ _
  have hsq : ‖iteratedFDeriv ℝ j (fun y => f y (u.1 a y)) y‖ ^ 2 ≤
      max C1 0 * (max C2 0 * C3) * ‖σ.toCompletedLevel 8 u‖ ^ 2 := by
    rw [norm_toCompletedLevel_sq]
    calc _ ≤ jetNormSq 2 (fun y => f y (u.1 a y)) y := sq_norm_iteratedFDeriv_le_jetNormSq hj _ _
      _ ≤ max C1 0 * jetNormSq 2 (u.1 a) y := e1
      _ ≤ max C1 0 * (max C2 0 * K.jetNormSq 8 u.1) :=
          mul_le_mul_of_nonneg_left (e2.trans (mul_le_mul_of_nonneg_left e3 h0')) h0
      _ ≤ max C1 0 * (max C2 0 * (C3 * σ.innerForm 8 u u)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e4 h0') h0
      _ = _ := by ring
  calc ‖iteratedFDeriv ℝ j (fun y => f y (u.1 a y)) y‖
        = √(‖iteratedFDeriv ℝ j (fun y => f y (u.1 a y)) y‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ √(max C1 0 * (max C2 0 * C3) * ‖σ.toCompletedLevel 8 u‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = √(max C1 0 * (max C2 0 * C3)) * ‖σ.toCompletedLevel 8 u‖ := by
        rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

theorem tendsto_toCompletedLevel_of_tendstoSmoothLocally [Fact AtlasShrinkingExists] [Fact ContinuousExtensionProperties] (σ : InnerProductScale κ.smoothSections) (hσ : IsEquivalentToCoordinateNorm σ) {ι : Type} (l : Filter ι)
    (u : ι → κ.smoothSections) (hu : ∀ a, TendstoSmoothLocally l univ (fun n => (u n).1 a) 0) (m : ℕ) :
    Tendsto (fun n => σ.toCompletedLevel m (u n)) l (𝓝 0) := by
  obtain ⟨K⟩ := ((Fact.out : AtlasShrinkingExists) X T.toFiniteAtlas).2.1
  obtain ⟨C, -, hC'⟩ := hσ K m
  have hcn : Tendsto (fun n => K.jetNormSq m (u n).1) l (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset (Fin T.toFiniteAtlas.numCharts)) fun a _ =>
      tendsto_integralJetNormSq_zero (hu a) (K.isCompact a) m
    simpa [CompactShrinking.jetNormSq] using this
  have hs : Tendsto (fun n => √(C * K.jetNormSq m (u n).1)) l (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto _).comp (hcn.const_mul C)
    rw [mul_zero, Real.sqrt_zero] at this
    exact this
  refine tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hs)
  rw [((Fact.out : ContinuousExtensionProperties) _ σ _ σ m m).1 (u n)]
  exact Real.sqrt_le_sqrt (hC' (u n)).1
end

end CompletedLevelJetControl

theorem higherNormJetBoundAndConvergence [Fact ChartJetNormBound] [Fact AtlasShrinkingExists] [Fact LocalJetEstimates] [Fact ContinuousExtensionProperties] : HigherNormJetBoundAndConvergence :=
  fun _X _ _ _ _ _ _ _ T _W _ _ _ _κ σ hκ hσ =>
    ⟨fun _W' _ _ _ f a L hf hL => CompletedLevelJetControl.exists_norm_iteratedFDeriv_le_toCompletedLevel T σ hκ hσ f a L hf hL,
     fun _ l u hu m => CompletedLevelJetControl.tendsto_toCompletedLevel_of_tendstoSmoothLocally T σ hσ l u hu m⟩

instance instFactHigherNormJetBoundAndConvergence
    [Fact ChartJetNormBound] [Fact AtlasShrinkingExists] [Fact LocalJetEstimates] [Fact ContinuousExtensionProperties] : Fact HigherNormJetBoundAndConvergence := ⟨higherNormJetBoundAndConvergence⟩

end MonopoleEquations
