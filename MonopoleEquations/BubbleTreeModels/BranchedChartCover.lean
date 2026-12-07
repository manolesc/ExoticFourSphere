import MonopoleEquations.BubbleTreeModels.DeterminantWithFirstRow
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.SignedCountIntegralFormula

structure BranchedChartCover (r m n : ℕ) (Y : Type) [TopologicalSpace Y] where
  chart : Fin n → OpenPartialHomeomorph Y (ChartModelSpace r)
  time : Y → ℝ
  chart_fst_eq_time : ∀ i, ∀ y ∈ (chart i).source, (chart i y).1 = time y
  contDiffOn_transition : ∀ i j, ContDiffOn ℝ ∞ (chart i ∘ (chart j).symm) ((chart j).target ∩ (chart j).symm ⁻¹' (chart i).source)
  det_fderiv_transition_pos : ∀ i j, ∀ y ∈ (chart i).source ∩ (chart j).source,
    0 < (fderiv ℝ (chart i ∘ (chart j).symm) (chart j y)).det
  branch : Fin n → Fin m → ChartModelSpace r → StandardInnerSpace r
  contDiffOn_branch : ∀ a b, ContDiffOn ℝ ∞ (branch a b) (chart a).target
  branch_multiset_eq : ∀ i j, ∀ y ∈ (chart i).source ∩ (chart j).source,
    (Finset.univ.val.map fun b => branch i b (chart i y)) = Finset.univ.val.map fun b => branch j b (chart j y)
  partitionFunction : Fin n → Y → ℝ
  isCompact_tsupport_cutoff : ∀ a, IsCompact (tsupport (partitionFunction a))
  tsupport_cutoff_subset_source : ∀ a, tsupport (partitionFunction a) ⊆ (chart a).source
  contDiffOn_cutoff_comp_chart_symm : ∀ a i, ContDiffOn ℝ ∞ (partitionFunction a ∘ (chart i).symm) (chart i).target
  formDensity : StandardInnerSpace r → ℝ
  contDiff_formDensity : ContDiff ℝ ∞ formDensity
  mem_of_formDensity_branch_ne_zero : ∀ a b, ∀ y ∈ tsupport (partitionFunction a), time y ∈ Icc (0 : ℝ) 1 → formDensity (branch a b (chart a y)) ≠ 0 →
    ∀ᶠ z in 𝓝 y, ∑ a', partitionFunction a' z = 1

theorem integrableOn_target_of_eq_zero_off_compact {r : ℕ} {Y : Type} [TopologicalSpace Y]
    (ψ : OpenPartialHomeomorph Y (ChartModelSpace r)) {C : Set Y} (hC : IsCompact C) (hs : C ⊆ ψ.source)
    {g : ChartModelSpace r → ℝ} (hg : ContinuousOn g ψ.target) (h0 : ∀ x ∈ ψ.target, ψ.symm x ∉ C → g x = 0) :
    IntegrableOn g ψ.target := by
  have hK : IsCompact (ψ '' C) := hC.image_of_continuousOn (ψ.continuousOn.mono hs)
  have hKs : ψ '' C ⊆ ψ.target := by
    rintro _ ⟨y, hy, rfl⟩; exact ψ.map_source (hs hy)
  refine ((hg.mono hKs).integrableOn_compact hK).of_forall_sdiff_eq_zero
    ψ.open_target.measurableSet fun x hx => h0 x hx.1 fun h => hx.2 ⟨_, h, ψ.right_inv hx.1⟩

namespace BranchedChartCover
variable {r m n : ℕ} {Y : Type} [TopologicalSpace Y] (S : BranchedChartCover r m n Y)

def branchPullbackForm (a : Fin n) (x : ChartModelSpace r) (L : ChartModelSpace r →L[ℝ] ℝ) : ℝ :=
  ∑ b, S.formDensity (S.branch a b x) * detWithFirstRow (fderiv ℝ (S.branch a b) x) L
def cutoffChartDeriv (a i : Fin n) (x : ChartModelSpace r) : ChartModelSpace r →L[ℝ] ℝ := fderiv ℝ (S.partitionFunction a ∘ (S.chart i).symm) x

theorem branchPullbackForm_zero (a : Fin n) (x : ChartModelSpace r) : S.branchPullbackForm a x 0 = 0 := by simp [branchPullbackForm, detWithFirstRow_zero]

theorem branchPullbackForm_sum (a : Fin n) (x : ChartModelSpace r) (L : Fin n → ChartModelSpace r →L[ℝ] ℝ) :
    S.branchPullbackForm a x (∑ i, L i) = ∑ i, S.branchPullbackForm a x (L i) := by
  simp only [branchPullbackForm, detWithFirstRow_sum, Finset.mul_sum]
  exact Finset.sum_comm

theorem exists_formDensity_ne_zero_of_branchPullbackForm_ne {a : Fin n} {x : ChartModelSpace r} {L : ChartModelSpace r →L[ℝ] ℝ} (h : S.branchPullbackForm a x L ≠ 0) :
    ∃ b, S.formDensity (S.branch a b x) ≠ 0 := by
  by_contra h'
  push Not at h'
  exact h (by simp [branchPullbackForm, h'])

theorem continuousOn_formDensity_mul_detWithFirstRow (a : Fin n) (b : Fin m) {L : ChartModelSpace r → ChartModelSpace r →L[ℝ] ℝ}
    (hL : ContinuousOn L (S.chart a).target) :
    ContinuousOn (fun x => S.formDensity (S.branch a b x) * detWithFirstRow (fderiv ℝ (S.branch a b) x) (L x)) (S.chart a).target :=
  (S.contDiff_formDensity.continuous.comp_continuousOn (S.contDiffOn_branch a b).continuousOn).mul
    (continuous_detWithFirstRow.comp_continuousOn
      (((S.contDiffOn_branch a b).continuousOn_fderiv_of_isOpen (S.chart a).open_target (by simp)).prodMk hL))

theorem continuousOn_branchPullbackForm (a : Fin n) {L : ChartModelSpace r → ChartModelSpace r →L[ℝ] ℝ} (hL : ContinuousOn L (S.chart a).target) :
    ContinuousOn (fun x => S.branchPullbackForm a x (L x)) (S.chart a).target :=
  continuousOn_finsetSum _ fun b _ => S.continuousOn_formDensity_mul_detWithFirstRow a b hL

theorem continuousOn_cutoffChartDeriv (a i : Fin n) : ContinuousOn (S.cutoffChartDeriv a i) (S.chart i).target :=
  (S.contDiffOn_cutoff_comp_chart_symm a i).continuousOn_fderiv_of_isOpen (S.chart i).open_target (by simp)

theorem cutoffChartDeriv_eq_zero_of_not_mem_tsupport {a i : Fin n} {x : ChartModelSpace r} (hx : x ∈ (S.chart i).target)
    (h : (S.chart i).symm x ∉ tsupport (S.partitionFunction a)) : S.cutoffChartDeriv a i x = 0 := by
  have h1 : S.partitionFunction a =ᶠ[𝓝 ((S.chart i).symm x)] 0 := notMem_tsupport_iff_eventuallyEq.1 h
  have h2 : S.partitionFunction a ∘ (S.chart i).symm =ᶠ[𝓝 x] fun _ => 0 :=
    ((S.chart i).continuousAt_symm hx).tendsto.eventually h1
  rw [cutoffChartDeriv, h2.fderiv_eq, fderiv_fun_const]; rfl

theorem branchPullbackForm_comp_fderiv_transition [Fact BranchJetsMatchUpToPermutation] {i j : Fin n} {x : ChartModelSpace r}
    (hx : x ∈ (S.chart j).target ∩ (S.chart j).symm ⁻¹' (S.chart i).source) (L : ChartModelSpace r →L[ℝ] ℝ) :
    S.branchPullbackForm j x (L.comp (fderiv ℝ (S.chart i ∘ (S.chart j).symm) x)) =
      S.branchPullbackForm i (S.chart i ((S.chart j).symm x)) L * (fderiv ℝ (S.chart i ∘ (S.chart j).symm) x).det := by
  have hV : IsOpen ((S.chart j).target ∩ (S.chart j).symm ⁻¹' (S.chart i).source) :=
    (S.chart j).isOpen_inter_preimage_symm (S.chart i).open_source
  have hT := S.contDiffOn_transition i j
  obtain ⟨π, hπ⟩ := (Fact.out : BranchJetsMatchUpToPermutation) (ChartModelSpace r) (StandardInnerSpace r) m _ (S.branch j)
    (fun b => S.branch i b ∘ (S.chart i ∘ (S.chart j).symm)) hV
    (fun b => ((S.contDiffOn_branch j b).mono inter_subset_left).of_le (by simp))
    (fun b => ((S.contDiffOn_branch i b).comp hT fun y hy => (S.chart i).map_source hy.2).of_le (by simp))
    (fun y hy => by
      have := S.branch_multiset_eq i j ((S.chart j).symm y) ⟨hy.2, (S.chart j).map_target hy.1⟩
      rw [(S.chart j).right_inv hy.1] at this
      exact this.symm) x hx
  unfold branchPullbackForm
  rw [Finset.sum_mul, eq_comm, ← Equiv.sum_comp π, eq_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [(hπ b).1, (hπ b).2, fderiv_comp x, detWithFirstRow_comp, mul_assoc]
  · rfl
  · exact ((S.contDiffOn_branch i _).contDiffAt ((S.chart i).open_target.mem_nhds
      ((S.chart i).map_source hx.2))).differentiableAt (by simp)
  · exact (hT.contDiffAt (hV.mem_nhds hx)).differentiableAt (by simp)

theorem cutoffChartDeriv_eq_comp_fderiv_transition (a : Fin n) {i j : Fin n} {x : ChartModelSpace r}
    (hx : x ∈ (S.chart j).target ∩ (S.chart j).symm ⁻¹' (S.chart i).source) :
    S.cutoffChartDeriv a j x = (S.cutoffChartDeriv a i (S.chart i ((S.chart j).symm x))).comp
      (fderiv ℝ (S.chart i ∘ (S.chart j).symm) x) := by
  have hV : IsOpen ((S.chart j).target ∩ (S.chart j).symm ⁻¹' (S.chart i).source) :=
    (S.chart j).isOpen_inter_preimage_symm (S.chart i).open_source
  have h : S.partitionFunction a ∘ (S.chart j).symm =ᶠ[𝓝 x] (S.partitionFunction a ∘ (S.chart i).symm) ∘ (S.chart i ∘ (S.chart j).symm) := by
    filter_upwards [hV.mem_nhds hx] with y hy
    simp only [Function.comp, (S.chart i).left_inv hy.2]
  rw [cutoffChartDeriv, h.fderiv_eq, fderiv_comp x]
  · rfl
  · exact ((S.contDiffOn_cutoff_comp_chart_symm a i).contDiffAt ((S.chart i).open_target.mem_nhds
      ((S.chart i).map_source hx.2))).differentiableAt (by simp)
  · exact ((S.contDiffOn_transition i j).contDiffAt (hV.mem_nhds hx)).differentiableAt (by simp)

theorem setIntegral_partitionFunction_mul_chart_eq [Fact BranchJetsMatchUpToPermutation] (a a' : Fin n) (f : ℝ → ℝ) :
    ∫ x in (S.chart a).target, S.partitionFunction a' ((S.chart a).symm x) * (f x.1 * S.branchPullbackForm a x (S.cutoffChartDeriv a a x)) =
    ∫ x in (S.chart a').target, S.partitionFunction a' ((S.chart a').symm x) * (f x.1 * S.branchPullbackForm a' x (S.cutoffChartDeriv a a' x)) := by
  have hV : ∀ i j, IsOpen ((S.chart j).target ∩ (S.chart j).symm ⁻¹' (S.chart i).source) := fun i j =>
    (S.chart j).isOpen_inter_preimage_symm (S.chart i).open_source
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (S.chart a).open_target.measurableSet
      (inter_subset_left (t := (S.chart a).symm ⁻¹' (S.chart a').source)),
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (S.chart a').open_target.measurableSet
      (inter_subset_left (t := (S.chart a').symm ⁻¹' (S.chart a).source))]
  · have him : (S.chart a).target ∩ (S.chart a).symm ⁻¹' (S.chart a').source =
        (S.chart a ∘ (S.chart a').symm) '' ((S.chart a').target ∩ (S.chart a').symm ⁻¹' (S.chart a).source) := by
      ext x
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨S.chart a' ((S.chart a).symm x), ⟨(S.chart a').map_source h2, ?_⟩, ?_⟩
        · rw [mem_preimage, (S.chart a').left_inv h2]; exact (S.chart a).map_target h1
        · rw [Function.comp_apply, (S.chart a').left_inv h2, (S.chart a).right_inv h1]
      · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
        refine ⟨(S.chart a).map_source h2, ?_⟩
        rw [mem_preimage, Function.comp_apply, (S.chart a).left_inv h2]
        exact (S.chart a').map_target h1
    rw [him, integral_image_eq_integral_abs_det_fderiv_smul volume (hV a a').measurableSet
      (f' := fderiv ℝ (S.chart a ∘ (S.chart a').symm))]
    · refine setIntegral_congr_fun (hV a a').measurableSet fun x hx => ?_
      have ho := S.det_fderiv_transition_pos a a' _ ⟨hx.2, (S.chart a').map_target hx.1⟩
      have h1 := S.chart_fst_eq_time a' _ ((S.chart a').map_target hx.1)
      rw [(S.chart a').right_inv hx.1] at ho h1
      simp only [Function.comp_apply, (S.chart a).left_inv hx.2, smul_eq_mul]
      rw [S.cutoffChartDeriv_eq_comp_fderiv_transition a hx, S.branchPullbackForm_comp_fderiv_transition hx, abs_of_pos ho, S.chart_fst_eq_time a _ hx.2, h1]
      ring
    · intro x hx
      exact (((S.contDiffOn_transition a a').contDiffAt ((hV a a').mem_nhds hx)).differentiableAt
        (by simp)).hasFDerivAt.hasFDerivWithinAt
    · intro x hx y hy h
      exact (S.chart a').symm.injOn hx.1 hy.1 ((S.chart a).injOn hx.2 hy.2 h)
  · intro x hx
    rw [S.cutoffChartDeriv_eq_zero_of_not_mem_tsupport hx.1 fun h => hx.2 ⟨hx.1, S.tsupport_cutoff_subset_source a h⟩, branchPullbackForm_zero, mul_zero, mul_zero]
  · intro x hx
    rw [image_eq_zero_of_notMem_tsupport fun h => hx.2 ⟨hx.1, S.tsupport_cutoff_subset_source a' h⟩, zero_mul]

theorem sum_setIntegral_branchPullbackForm_cutoffChartDeriv_eq_zero [Fact BranchJetsMatchUpToPermutation] {f : ℝ → ℝ} (hf : Continuous f)
    (h0 : ∀ t ∉ Icc (0 : ℝ) 1, f t = 0) :
    ∑ a, ∫ x in (S.chart a).target, f x.1 * S.branchPullbackForm a x (S.cutoffChartDeriv a a x) = 0 := by
  have hc : ∀ a a' i, ContinuousOn
      (fun x => S.partitionFunction a' ((S.chart i).symm x) * (f x.1 * S.branchPullbackForm i x (S.cutoffChartDeriv a i x))) (S.chart i).target :=
    fun a a' i => (S.contDiffOn_cutoff_comp_chart_symm a' i).continuousOn.mul ((hf.comp continuous_fst).continuousOn.mul
      (S.continuousOn_branchPullbackForm i (S.continuousOn_cutoffChartDeriv a i)))
  have hk : ∀ a x L, x ∈ (S.chart a).target → (S.chart a).symm x ∈ tsupport (S.partitionFunction a) → f x.1 ≠ 0 →
      S.branchPullbackForm a x L ≠ 0 → ∀ᶠ z in 𝓝 ((S.chart a).symm x), ∑ a', S.partitionFunction a' z = 1 := by
    intro a x L hx hs hfx hw
    obtain ⟨b, hb⟩ := S.exists_formDensity_ne_zero_of_branchPullbackForm_ne hw
    refine S.mem_of_formDensity_branch_ne_zero a b _ hs ?_ (by rwa [(S.chart a).right_inv hx])
    rw [← S.chart_fst_eq_time a _ ((S.chart a).map_target hx), (S.chart a).right_inv hx]
    by_contra h; exact hfx (h0 _ h)
  have h1 : ∀ a, ∫ x in (S.chart a).target, f x.1 * S.branchPullbackForm a x (S.cutoffChartDeriv a a x) = ∑ a',
      ∫ x in (S.chart a').target, S.partitionFunction a' ((S.chart a').symm x) * (f x.1 * S.branchPullbackForm a' x (S.cutoffChartDeriv a a' x)) := by
    intro a
    simp only [← S.setIntegral_partitionFunction_mul_chart_eq a]
    rw [← integral_finsetSum]
    · refine setIntegral_congr_fun (S.chart a).open_target.measurableSet fun x hx => ?_
      simp only [← Finset.sum_mul]
      by_cases h : f x.1 * S.branchPullbackForm a x (S.cutoffChartDeriv a a x) = 0
      · rw [h, mul_zero]
      · rw [(hk a x _ hx ?_ (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)).self_of_nhds, one_mul]
        by_contra h'
        exact h (by rw [S.cutoffChartDeriv_eq_zero_of_not_mem_tsupport hx h', branchPullbackForm_zero, mul_zero])
    · intro a' _
      refine integrableOn_target_of_eq_zero_off_compact _ (S.isCompact_tsupport_cutoff a) (S.tsupport_cutoff_subset_source a) (hc a a' a) fun x hx h' => ?_
      rw [S.cutoffChartDeriv_eq_zero_of_not_mem_tsupport hx h', branchPullbackForm_zero, mul_zero, mul_zero]
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun a' _ => ?_
  rw [← integral_finsetSum]
  · refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    simp only [← Finset.mul_sum, ← branchPullbackForm_sum]
    by_contra h
    have h2 := hk a' x _ hx (subset_tsupport _ (left_ne_zero_of_mul h))
      (left_ne_zero_of_mul (right_ne_zero_of_mul h)) (right_ne_zero_of_mul (right_ne_zero_of_mul h))
    have h3 : (fun y => ∑ a, (S.partitionFunction a ∘ (S.chart a').symm) y) =ᶠ[𝓝 x] fun _ => 1 :=
      ((S.chart a').continuousAt_symm hx).tendsto.eventually h2
    have h4 : ∑ a, S.cutoffChartDeriv a a' x = 0 := by
      unfold cutoffChartDeriv
      rw [← fderiv_fun_sum, h3.fderiv_eq, fderiv_fun_const]
      · rfl
      · exact fun a _ => ((S.contDiffOn_cutoff_comp_chart_symm a a').contDiffAt
          ((S.chart a').open_target.mem_nhds hx)).differentiableAt (by simp)
    exact h (by rw [h4, branchPullbackForm_zero, mul_zero, mul_zero])
  · intro a _
    refine integrableOn_target_of_eq_zero_off_compact _ (S.isCompact_tsupport_cutoff a') (S.tsupport_cutoff_subset_source a') (hc a a' a') fun x hx h' => ?_
    rw [image_eq_zero_of_notMem_tsupport h', zero_mul]

theorem integral_deriv_time_add_integral_cutoffChartDeriv_eq_zero [Fact DeterminantIsNullLagrangian] (a : Fin n) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    (∫ x in (S.chart a).target, deriv f x.1 *
      (S.partitionFunction a ((S.chart a).symm x) * S.branchPullbackForm a x (ContinuousLinearMap.fst ℝ ℝ (StandardInnerSpace r)))) +
    ∫ x in (S.chart a).target, f x.1 * S.branchPullbackForm a x (S.cutoffChartDeriv a a x) = 0 := by
  have hf' : Continuous fun x : ChartModelSpace r => deriv f x.1 :=
    (hf.continuous_deriv (by simp)).comp continuous_fst
  have hf1 : ContDiff ℝ ∞ fun x : ChartModelSpace r => f x.1 := hf.comp contDiff_fst
  have hχ : ContinuousOn (fun x => S.partitionFunction a ((S.chart a).symm x)) (S.chart a).target := (S.contDiffOn_cutoff_comp_chart_symm a a).continuousOn
  rw [← integral_add]
  · have hb : ∀ b, ∫ x in (S.chart a).target, (deriv f x.1 * (S.partitionFunction a ((S.chart a).symm x) *
        (S.formDensity (S.branch a b x) * detWithFirstRow (fderiv ℝ (S.branch a b) x) (ContinuousLinearMap.fst ℝ ℝ (StandardInnerSpace r)))) +
        f x.1 * (S.formDensity (S.branch a b x) * detWithFirstRow (fderiv ℝ (S.branch a b) x) (S.cutoffChartDeriv a a x))) = 0 := by
      intro b
      have := integral_detWithFirstRow_fderiv_eq_zero (C := S.chart a '' tsupport (S.partitionFunction a)) (G := S.branch a b)
        (p := fun x => f x.1 * (S.partitionFunction a ∘ (S.chart a).symm) x * S.formDensity (S.branch a b x)) (S.chart a).open_target
        ((hf1.contDiffOn.mul (S.contDiffOn_cutoff_comp_chart_symm a a)).mul (S.contDiff_formDensity.comp_contDiffOn (S.contDiffOn_branch a b))) (S.contDiffOn_branch a b)
        ((S.isCompact_tsupport_cutoff a).image_of_continuousOn ((S.chart a).continuousOn.mono (S.tsupport_cutoff_subset_source a)))
        (by rintro _ ⟨y, hy, rfl⟩; exact (S.chart a).map_source (S.tsupport_cutoff_subset_source a hy))
        (fun x hx h => by
          rw [Function.comp_apply, image_eq_zero_of_notMem_tsupport
            fun h' => h ⟨_, h', (S.chart a).right_inv hx⟩, mul_zero, zero_mul])
      rw [← this]
      refine setIntegral_congr_fun (S.chart a).open_target.measurableSet fun x hx => ?_
      have hn := (S.chart a).open_target.mem_nhds hx
      have d1 : HasFDerivAt (fun x : ChartModelSpace r => f x.1)
          (deriv f x.1 • ContinuousLinearMap.fst ℝ ℝ (StandardInnerSpace r)) x :=
        (hf.differentiable (by simp) x.1).hasDerivAt.comp_hasFDerivAt x hasFDerivAt_fst
      have d2 : HasFDerivAt (S.partitionFunction a ∘ (S.chart a).symm) (S.cutoffChartDeriv a a x) x :=
        (((S.contDiffOn_cutoff_comp_chart_symm a a).contDiffAt hn).differentiableAt (by simp)).hasFDerivAt
      have d3 : HasFDerivAt (fun x => S.formDensity (S.branch a b x))
          ((fderiv ℝ S.formDensity (S.branch a b x)).comp (fderiv ℝ (S.branch a b) x)) x :=
        (S.contDiff_formDensity.differentiable (by simp) _).hasFDerivAt.comp x
          (((S.contDiffOn_branch a b).contDiffAt hn).differentiableAt (by simp)).hasFDerivAt
      have d4 := ((d1.fun_mul d2).fun_mul d3).fderiv
      beta_reduce
      rw [d4]
      simp only [detWithFirstRow_add, detWithFirstRow_smul, detWithFirstRow_comp_eq_zero, Function.comp_apply]
      ring
    simp only [branchPullbackForm, Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [integral_finsetSum]
    · exact Finset.sum_eq_zero fun b _ => hb b
    · intro b _
      refine integrableOn_target_of_eq_zero_off_compact _ (S.isCompact_tsupport_cutoff a) (S.tsupport_cutoff_subset_source a)
        ((hf'.continuousOn.mul (hχ.mul (S.continuousOn_formDensity_mul_detWithFirstRow a b continuousOn_const))).add
          (hf1.continuous.continuousOn.mul (S.continuousOn_formDensity_mul_detWithFirstRow a b (S.continuousOn_cutoffChartDeriv a a)))) fun x hx h' => ?_
      simp [image_eq_zero_of_notMem_tsupport h', S.cutoffChartDeriv_eq_zero_of_not_mem_tsupport hx h', detWithFirstRow_zero]
  · refine integrableOn_target_of_eq_zero_off_compact _ (S.isCompact_tsupport_cutoff a) (S.tsupport_cutoff_subset_source a)
      (hf'.continuousOn.mul (hχ.mul (S.continuousOn_branchPullbackForm a continuousOn_const))) fun x hx h' => ?_
    simp [image_eq_zero_of_notMem_tsupport h']
  · refine integrableOn_target_of_eq_zero_off_compact _ (S.isCompact_tsupport_cutoff a) (S.tsupport_cutoff_subset_source a)
      (hf1.continuous.continuousOn.mul (S.continuousOn_branchPullbackForm a (S.continuousOn_cutoffChartDeriv a a))) fun x hx h' => ?_
    simp [S.cutoffChartDeriv_eq_zero_of_not_mem_tsupport hx h', branchPullbackForm_zero]

def chartTimeDensity (a : Fin n) : ChartModelSpace r → ℝ := (S.chart a).target.indicator fun x =>
  S.partitionFunction a ((S.chart a).symm x) * S.branchPullbackForm a x (ContinuousLinearMap.fst ℝ ℝ (StandardInnerSpace r))

theorem continuous_and_hasCompactSupport_chartTimeDensity (a : Fin n) : Continuous (S.chartTimeDensity a) ∧ HasCompactSupport (S.chartTimeDensity a) := by
  have hK := (S.isCompact_tsupport_cutoff a).image_of_continuousOn ((S.chart a).continuousOn.mono (S.tsupport_cutoff_subset_source a))
  have h0 : ∀ x ∈ (S.chart a).target, x ∉ S.chart a '' tsupport (S.partitionFunction a) →
      S.partitionFunction a ((S.chart a).symm x) * S.branchPullbackForm a x (ContinuousLinearMap.fst ℝ ℝ (StandardInnerSpace r)) = 0 := fun x hx h => by
    rw [image_eq_zero_of_notMem_tsupport fun h' => h ⟨_, h', (S.chart a).right_inv hx⟩, zero_mul]
  constructor
  · refine (contDiff_indicator_of_contDiffOn (k := 0) (S.chart a).open_target (contDiffOn_zero.2
      ((S.contDiffOn_cutoff_comp_chart_symm a a).continuousOn.mul (S.continuousOn_branchPullbackForm a continuousOn_const))) hK.isClosed ?_ h0).continuous
    rintro _ ⟨y, hy, rfl⟩; exact (S.chart a).map_source (S.tsupport_cutoff_subset_source a hy)
  · refine HasCompactSupport.intro hK fun x hx => ?_
    by_cases h : x ∈ (S.chart a).target
    · rw [chartTimeDensity, indicator_of_mem h, h0 x h hx]
    · rw [chartTimeDensity, indicator_of_notMem h]

theorem sum_integral_chartTimeDensity_zero_eq_one [Fact BranchJetsMatchUpToPermutation] [Fact DeterminantIsNullLagrangian] :
    ∑ a, ∫ u, S.chartTimeDensity a (0, u) = ∑ a, ∫ u, S.chartTimeDensity a (1, u) := by
  have hi : ∀ (e : ℝ) a, Integrable fun u => S.chartTimeDensity a (e, u) := fun e a => by
    refine Continuous.integrable_of_hasCompactSupport ((S.continuous_and_hasCompactSupport_chartTimeDensity a).1.comp (by fun_prop)) ?_
    refine HasCompactSupport.intro ((S.continuous_and_hasCompactSupport_chartTimeDensity a).2.isCompact.image continuous_snd) fun x hx => ?_
    exact image_eq_zero_of_notMem_tsupport fun h => hx ⟨_, h, rfl⟩
  rw [← integral_finsetSum _ fun a _ => hi 0 a, ← integral_finsetSum _ fun a _ => hi 1 a]
  refine integral_fiber_zero_eq_fiber_one_of_integral_deriv_mul (g := fun x => ∑ a, S.chartTimeDensity a x)
    (continuous_finsetSum _ fun a _ => (S.continuous_and_hasCompactSupport_chartTimeDensity a).1) ?_ fun f hf h0 => ?_
  · refine HasCompactSupport.intro (isCompact_iUnion fun a => (S.continuous_and_hasCompactSupport_chartTimeDensity a).2.isCompact)
      fun x hx => Finset.sum_eq_zero fun a _ => ?_
    exact image_eq_zero_of_notMem_tsupport fun h => hx (mem_iUnion.2 ⟨a, h⟩)
  · have hf' : Continuous fun x : ChartModelSpace r => deriv f x.1 :=
      (hf.continuous_deriv (by simp)).comp continuous_fst
    simp only [Finset.mul_sum]
    rw [integral_finsetSum (f := fun a x => deriv f x.1 * S.chartTimeDensity a x) _ fun a _ => (hf'.mul (S.continuous_and_hasCompactSupport_chartTimeDensity a).1).integrable_of_hasCompactSupport
      (S.continuous_and_hasCompactSupport_chartTimeDensity a).2.mul_left]
    have h1 := Finset.sum_eq_zero (s := Finset.univ) fun a _ => S.integral_deriv_time_add_integral_cutoffChartDeriv_eq_zero a hf
    rw [Finset.sum_add_distrib, S.sum_setIntegral_branchPullbackForm_cutoffChartDeriv_eq_zero hf.continuous h0, add_zero] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← integral_indicator (S.chart a).open_target.measurableSet]
    congr 1
    ext x
    by_cases h : x ∈ (S.chart a).target <;> simp [chartTimeDensity, h]

end BranchedChartCover
end MonopoleEquations.SignedCountIntegralFormula
