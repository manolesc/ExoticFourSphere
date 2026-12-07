import MonopoleEquations.BubbleTreeModels.BranchedChartCover
import MonopoleEquations.BubbleTreeModels.SliceIntegralSignedZeroCount
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.SignedCountIntegralFormula

variable {r : ℕ} {Y : Type} [TopologicalSpace Y]

def restrictChartTarget (φ : OpenPartialHomeomorph Y (ChartModelSpace r)) (U : Set (ChartModelSpace r)) (hU : IsOpen U) :
    OpenPartialHomeomorph Y (ChartModelSpace r) := (φ.symm.restrOpen U hU).symm

theorem chartTimeDensity_eq_mul_slicePullbackDensity {K : FibredBundleSection r Y} {m n : ℕ} (S : BranchedChartCover r m n Y) (a : Fin n) (i : K.chartIndexType) (e : ℝ)
    (hsymm : ∀ x, (S.chart a).symm x = (K.chart i).symm x)
    (hsub : (S.chart a).target ⊆ (K.chart i).target)
    (hsup : ∀ x ∈ (K.chart i).target, (K.chart i).symm x ∈ (S.chart a).source → x ∈ (S.chart a).target)
    (hG : ∀ b u, (e, u) ∈ (S.chart a).target → S.branch a b (e, u) = sliceSection K e i u) (u : StandardInnerSpace r) :
    S.chartTimeDensity a (e, u) = m * slicePullbackDensity K e S.formDensity i (S.partitionFunction a) u := by
  by_cases h : (e, u) ∈ (S.chart a).target
  · have h' : u ∈ chartSlice K e i := hsub h
    rw [BranchedChartCover.chartTimeDensity, indicator_of_mem h, slicePullbackDensity, indicator_of_mem h', hsymm, BranchedChartCover.branchPullbackForm]
    have : ∀ b, S.formDensity (S.branch a b (e, u)) *
        detWithFirstRow (fderiv ℝ (S.branch a b) (e, u)) (ContinuousLinearMap.fst ℝ ℝ (StandardInnerSpace r)) =
        S.formDensity (sliceSection K e i u) * (fderiv ℝ (sliceSection K e i) u).det := by
      intro b
      have hn := (S.chart a).open_target.mem_nhds h
      have h1 : sliceSection K e i =ᶠ[𝓝 u] fun v => S.branch a b (e, v) := by
        have : ContinuousAt (fun v : StandardInnerSpace r => (e, v)) u := by fun_prop
        filter_upwards [this.preimage_mem_nhds hn] with v hv using (hG b v hv).symm
      have h2 := ((((S.contDiffOn_branch a b).contDiffAt hn).differentiableAt (by simp)).hasFDerivAt.comp u
        (hasFDerivAt_prodMk_right e u)).fderiv
      rw [hG b u h, detWithFirstRow_fst, h1.fderiv_eq, ← h2]
      rfl
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  · rw [BranchedChartCover.chartTimeDensity, indicator_of_notMem h]
    by_cases h' : u ∈ chartSlice K e i
    · rw [slicePullbackDensity, indicator_of_mem h', image_eq_zero_of_notMem_tsupport
        fun h'' => h (hsup _ h' (S.tsupport_cutoff_subset_source a h'')), zero_mul, mul_zero]
    · rw [slicePullbackDensity, indicator_of_notMem h', mul_zero]

end MonopoleEquations.SignedCountIntegralFormula

namespace MonopoleEquations
open SignedCountIntegralFormula

theorem branchedDegreeInvarianceTrivialBundle_holds [Fact ChartIndependentSignAndContinuity] [Fact BranchJetsMatchUpToPermutation] [Fact ExistsSmoothPartitionOfUnity] [Fact LocalDegreeIntegralFormula]
    [Fact DeterminantIsNullLagrangian] : BranchedDegreeInvarianceTrivialBundle := by
  intro r Y _ _ K hk M hZ hend hR0 hR1
  have htc : Continuous K.time := ((Fact.out : ChartIndependentSignAndContinuity) r Y K).1
  choose U br hUo hUm hUs hbr hσ using fun y : Y =>
    M.exists_smooth_branches (K.chartIndexAt y) _ ((K.chart (K.chartIndexAt y)).map_source (mem_chart_source_chartIndex K y))
  have hfin : (K.sliceZeros 0 ∪ K.sliceZeros 1).Finite := hR0.1.union hR1.1
  obtain ⟨n, p, χ, hχ, -, hone⟩ := (Fact.out : ExistsSmoothPartitionOfUnity) r Y K M.perturbedZeros
    (fun y => (restrictChartTarget (K.chart (K.chartIndexAt y)) (U y) (hUo y)).source ∩ ((K.sliceZeros 0 ∪ K.sliceZeros 1) \ {y})ᶜ) hZ
    fun y _ => inter_mem ((restrictChartTarget (K.chart (K.chartIndexAt y)) (U y) (hUo y)).open_source.mem_nhds
      ⟨mem_chart_source_chartIndex K y, hUm y⟩)
      ((hfin.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)
  have hone' : ∀ y ∈ M.perturbedZeros, ∀ᶠ z in 𝓝 y, ∑ a, χ a z = 1 := fun y hy =>
    hone.filter_mono (nhds_le_nhdsSet hy)
  let ψ : Fin n → OpenPartialHomeomorph Y (ChartModelSpace r) := fun a =>
    restrictChartTarget (K.chart (K.chartIndexAt (p a))) (U (p a)) (hUo (p a))
  let G : Fin n → Fin M.branchCount → ChartModelSpace r → StandardInnerSpace r := fun a b x =>
    K.localSection (K.chartIndexAt (p a)) ((K.chart (K.chartIndexAt (p a))).symm x) + br (p a) b x
  have hGs : ∀ a b, ContDiffOn ℝ ∞ (G a b) (ψ a).target := fun a b =>
    ((K.contDiffOn_localSection _).mono fun _ h => h.1).add ((hbr (p a) b).mono fun _ h => h.2)
  have hsub : ∀ a, tsupport (χ a) ⊆ (ψ a).source := fun a _ h => ((hχ a).2.2.1 h).1
  have hGm : ∀ a, ∀ y ∈ (ψ a).source, (Finset.univ.val.map fun b => G a b (ψ a y)) =
      (M.values (K.chartIndexAt y) y).map fun v => K.localSection (K.chartIndexAt y) y + v := by
    intro a y hy
    have h1 := M.values_eq_map_transition _ _ y ⟨mem_chart_source_chartIndex K y, hy.1⟩
    have h2 := K.localSection_eq_transition_apply _ _ y ⟨mem_chart_source_chartIndex K y, hy.1⟩
    have h3 := hσ (p a) _ hy.2
    have h4 : (K.chart (K.chartIndexAt (p a))).symm (K.chart (K.chartIndexAt (p a)) y) = y := (K.chart _).left_inv hy.1
    erw [h4] at h3
    rw [hk] at h1 h2
    rw [h1, h2, h3, Multiset.map_map, Multiset.map_map]
    refine Multiset.map_congr rfl fun b _ => ?_
    change K.localSection _ ((K.chart (K.chartIndexAt (p a))).symm (K.chart (K.chartIndexAt (p a)) y)) + _ = _
    rw [h4]; rfl
  have hO : IsOpen {y | ∀ᶠ z in 𝓝 y, ∑ a, χ a z = 1} := isOpen_setOfPred_eventually_nhds
  have hkey : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ a b, ∀ y ∈ tsupport (χ a) ∩
      (K.time ⁻¹' Icc 0 1 ∩ {y | ∀ᶠ z in 𝓝 y, ∑ a, χ a z = 1}ᶜ), c ≤ ‖G a b (ψ a y)‖ := by
    refine eventually_all.2 fun a => eventually_all.2 fun b => eventually_forall_le_norm_of_isCompact
      ((hχ a).2.1.inter_right ((isClosed_Icc.preimage htc).inter hO.isClosed_compl))
      (((hGs a b).continuousOn.comp (ψ a).continuousOn (ψ a).mapsTo).mono
        (inter_subset_left.trans (hsub a))) ?_
    rintro y ⟨h1, h2, h3⟩ h4
    refine h3 (hone' y ⟨h2, ?_⟩)
    have : G a b (ψ a y) ∈ (Finset.univ.val.map fun b => G a b (ψ a y)) :=
      Multiset.mem_map_of_mem _ (Finset.mem_univ_val b)
    rw [hGm a y (hsub a h1), h4] at this
    exact Multiset.mem_map.1 this
  have hzz : ∀ e, e = 0 ∨ e = 1 → K.sliceZeros e ⊆ M.perturbedZeros := by
    intro e he y hy
    have h1 := hσ y _ (hUm y)
    rw [(K.chart _).left_inv (mem_chart_source_chartIndex K y)] at h1
    have h2 : br y ⟨0, M.branchCount_pos⟩ (K.chart (K.chartIndexAt y) y) ∈ M.values (K.chartIndexAt y) y :=
      h1 ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ_val _)
    refine ⟨?_, _, h2, ?_⟩
    · rw [hy.1]; rcases he with rfl | rfl <;> simp
    · rw [hy.2, hend _ y (hy.1 ▸ he) _ h2, add_zero]
  have hcount : ∀ e, e = 0 ∨ e = 1 → K.IsRegularSlice e → _ := fun e he hR =>
    eventually_sum_integral_slicePullbackDensity_eq_signedZeroCount K hR p χ (fun a => (hχ a).2.1) (fun a _ h => (hsub a h).1)
      (fun a => (hχ a).2.2.2.2) (fun a y hy hy' => by
        by_contra h
        refine ((hχ a).2.2.1 hy').2 ⟨?_, h⟩
        rcases he with rfl | rfl
        exacts [Or.inl hy, Or.inr hy]) fun y hy => hone' y (hzz e he hy)
  obtain ⟨c, ⟨⟨hc1, hc2⟩, hc3⟩, hc⟩ := (((hkey.and (hcount 0 (Or.inl rfl) hR0)).and
    (hcount 1 (Or.inr rfl) hR1)).and self_mem_nhdsWithin).exists
  have hc : 0 < c := hc
  let β : ContDiffBump (0 : StandardInnerSpace r) := ⟨c / 2, c, half_pos hc, half_lt_self hc⟩
  have hτs : Function.support (β.normed volume) ⊆ ball 0 c := β.support_normed_eq.subset
  let S : BranchedChartCover r M.branchCount n Y :=
    { chart := ψ, time := K.time, chart_fst_eq_time := fun a y hy => K.chart_fst_eq_time _ y hy.1
      contDiffOn_transition := fun i j => (K.contDiffOn_chart_trans _ _).mono fun x hx => ⟨hx.1.1, hx.2.1⟩
      det_fderiv_transition_pos := fun i j y hy => by
        have := K.orientation_compatible _ _ y ⟨hy.1.1, hy.2.1⟩
        rw [hk] at this
        have h1 : (1 : StandardInnerSpaceEnd r).det = 1 := LinearMap.det_id
        rw [h1, mul_one] at this
        exact this
      branch := G, contDiffOn_branch := hGs
      branch_multiset_eq := fun i j y hy => (hGm i y hy.1).trans (hGm j y hy.2).symm
      partitionFunction := χ, isCompact_tsupport_cutoff := fun a => (hχ a).2.1, tsupport_cutoff_subset_source := hsub
      contDiffOn_cutoff_comp_chart_symm := fun a i => ((hχ a).2.2.2.2 _).mono fun _ h => h.1
      formDensity := β.normed volume, contDiff_formDensity := β.contDiff_normed
      mem_of_formDensity_branch_ne_zero := fun a b y hy ht hτ => by
        by_contra h
        exact absurd (mem_ball_zero_iff.1 (hτs hτ)) (not_lt.2 (hc1 a b y ⟨hy, ht, h⟩)) }
  have hg : ∀ e, e = 0 ∨ e = 1 → ∀ a u,
      S.chartTimeDensity a (e, u) = M.branchCount * slicePullbackDensity K e S.formDensity (K.chartIndexAt (p a)) (S.partitionFunction a) u := fun e he a u => by
    refine chartTimeDensity_eq_mul_slicePullbackDensity S a _ e (fun _ => rfl) (fun _ h => h.1) (fun x hx h => ⟨hx, ?_⟩) ?_ u
    · have : K.chart (K.chartIndexAt (p a)) ((K.chart (K.chartIndexAt (p a))).symm x) ∈ U (p a) := h.2
      rwa [(K.chart _).right_inv hx] at this
    · intro b v hv
      have h1 := hσ (p a) _ hv.2
      have h2 : br (p a) b (e, v) = 0 := hend _ _ (by rw [time_chart_symm_eq_fst K hv.1]; exact he) _
        (h1 ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ_val _))
      change _ + br (p a) b (e, v) = _
      rw [h2, add_zero]; rfl
  have hcore := S.sum_integral_chartTimeDensity_zero_eq_one
  simp only [hg 0 (Or.inl rfl), hg 1 (Or.inr rfl), integral_const_mul, ← Finset.mul_sum] at hcore
  have h0 := hc2 _ β.continuous_normed hτs β.integral_normed
  have h1 := hc3 _ β.continuous_normed hτs β.integral_normed
  have h2 := mul_left_cancel₀ (Nat.cast_ne_zero.2 M.branchCount_pos.ne') hcore
  exact_mod_cast (h0.symm.trans h2).trans h1

instance instFactTrivialBundleDegree
    [Fact ChartIndependentSignAndContinuity] [Fact BranchJetsMatchUpToPermutation] [Fact ExistsSmoothPartitionOfUnity] [Fact LocalDegreeIntegralFormula] [Fact DeterminantIsNullLagrangian] :
    Fact BranchedDegreeInvarianceTrivialBundle := ⟨branchedDegreeInvarianceTrivialBundle_holds⟩

end MonopoleEquations
