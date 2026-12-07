import MonopoleEquations.BubbleTreeModels.FibredBundleSection
open scoped ContDiff Topology
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace SmoothSectionPartitionOfUnity

variable {r : ℕ} {Y : Type} [TopologicalSpace Y] (K : FibredBundleSection r Y)

theorem contDiffOn_transition_chart_symm (i q : K.chartIndexType) : ContDiffOn ℝ ∞ (fun x => K.transition i q ((K.chart i).symm x))
    ((K.chart i).target ∩ (K.chart i).symm ⁻¹' (K.chart q).source) := by
  have h := (K.contDiffOn_transition i q).comp (K.contDiffOn_chart_trans q i) (by
    intro x hx
    refine ⟨(K.chart q).map_source hx.2, ?_⟩
    simp only [mem_preimage, Function.comp_apply, (K.chart q).left_inv hx.2]
    exact (K.chart i).map_target hx.1)
  refine h.congr ?_
  intro x hx
  simp [(K.chart q).left_inv hx.2]

theorem contDiffOn_bump_smul_transition {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (R : OrthogonalRep r E)
    (i q : K.chartIndexType) (χ : Y → ℝ) (c : E) (hχ : K.IsSmoothFamily fun _ => χ) (hsupp : tsupport χ ⊆ (K.chart q).source) :
    ContDiffOn ℝ ∞ (fun x => χ ((K.chart i).symm x) • R.toFun (K.transition i q ((K.chart i).symm x)) c)
      (K.chart i).target := by
  apply contDiffOn_of_locally_contDiffOn
  intro x hx
  by_cases hxq : (K.chart i).symm x ∈ (K.chart q).source
  · refine ⟨(K.chart i).target ∩ (K.chart i).symm ⁻¹' (K.chart q).source,
      (K.chart i).isOpen_inter_preimage_symm (K.chart q).open_source, ⟨hx, hxq⟩, ?_⟩
    have h1 : ContDiffOn ℝ ∞ (fun x => χ ((K.chart i).symm x)) (K.chart i).target := hχ i
    refine (h1.mono inter_subset_left).smul ?_
    exact ((R.contDiff.comp_contDiffOn (contDiffOn_transition_chart_symm K i q)).clm_apply contDiffOn_const).mono
      inter_subset_right
  · refine ⟨(K.chart i).target ∩ (K.chart i).symm ⁻¹' (tsupport χ)ᶜ,
      (K.chart i).isOpen_inter_preimage_symm (isClosed_tsupport _).isOpen_compl,
      ⟨hx, fun h => hxq (hsupp h)⟩, ?_⟩
    refine (contDiffOn_const (c := (0 : E))).congr ?_
    intro y hy
    simp [image_eq_zero_of_notMem_tsupport hy.2.2]

structure ShellPartitionOfUnity {E : Type} [NormedAddCommGroup E] (f : K.chartIndexType → Y → E) where
  numBumps : ℕ → ℕ
  center : ∀ n, Fin (numBumps n) → Y
  bump : ∀ n, Fin (numBumps n) → Y → ℝ
  shellIndex : Y → ℕ
  isSmoothFamily_bump : ∀ n a, K.IsSmoothFamily fun _ => bump n a
  bump_nonneg : ∀ n a y, 0 ≤ bump n a y
  tsupport_bump_subset_source : ∀ n a, tsupport (bump n a) ⊆ (K.chart (K.chartIndexAt (center n a))).source
  le_shellIndex_succ_of_bump_ne_zero : ∀ n a y, bump n a y ≠ 0 → n ≤ shellIndex y + 1
  norm_sub_le_of_bump_ne_zero : ∀ n a y, bump n a y ≠ 0 →
    ‖f (K.chartIndexAt (center n a)) y - f (K.chartIndexAt (center n a)) (center n a)‖ ≤ 1 / ((shellIndex y : ℝ) + 1)
  sum_bump_shellIndex_eq_one : ∀ y, ∑ a, bump (shellIndex y) a y = 1
  eventually_shellIndex_le_succ : ∀ y, ∀ᶠ z in 𝓝 y, shellIndex z ≤ shellIndex y + 1
  exists_isCompact_of_shellIndex_le : ∀ M : ℕ, ∃ C, IsCompact C ∧ ∀ y, shellIndex y ≤ M → y ∈ C

variable {K}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : K.chartIndexType → Y → E}
  (Sh : ShellPartitionOfUnity K f) (R : OrthogonalRep r E)

abbrev ShellPartitionOfUnity.centerChartIndex (n : ℕ) (a : Fin (Sh.numBumps n)) : K.chartIndexType := K.chartIndexAt (Sh.center n a)
abbrev ShellPartitionOfUnity.centerValue (n : ℕ) (a : Fin (Sh.numBumps n)) : E := f (Sh.centerChartIndex n a) (Sh.center n a)

def ShellPartitionOfUnity.bumpSum (n : ℕ) (y : Y) : ℝ := ∑ a, Sh.bump n a y
def ShellPartitionOfUnity.shellWeightedSum (i : K.chartIndexType) (n : ℕ) (y : Y) : E :=
  ∑ a, Sh.bump n a y • R.toFun (K.transition i (Sh.centerChartIndex n a) y) (Sh.centerValue n a)
def ShellPartitionOfUnity.totalBumpSum (y : Y) : ℝ := ∑ᶠ n, Sh.bumpSum n y
def ShellPartitionOfUnity.totalWeightedSum (i : K.chartIndexType) (y : Y) : E := ∑ᶠ n, Sh.shellWeightedSum R i n y
def ShellPartitionOfUnity.smoothedSection (i : K.chartIndexType) (y : Y) : E := (Sh.totalBumpSum y)⁻¹ • Sh.totalWeightedSum R i y

theorem ShellPartitionOfUnity.bumpSum_eq_zero_of_le (n : ℕ) (y : Y) (h : Sh.shellIndex y + 2 ≤ n) : Sh.bumpSum n y = 0 := by
  unfold ShellPartitionOfUnity.bumpSum
  refine Finset.sum_eq_zero fun a _ => ?_
  by_contra hne
  have := Sh.le_shellIndex_succ_of_bump_ne_zero n a y hne
  omega

theorem ShellPartitionOfUnity.shellWeightedSum_eq_zero_of_le (i : K.chartIndexType) (n : ℕ) (y : Y) (h : Sh.shellIndex y + 2 ≤ n) : Sh.shellWeightedSum R i n y = 0 := by
  unfold ShellPartitionOfUnity.shellWeightedSum
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases hne : Sh.bump n a y = 0
  · simp [hne]
  · have := Sh.le_shellIndex_succ_of_bump_ne_zero n a y hne
    omega

theorem ShellPartitionOfUnity.totalBumpSum_eq_sum_range (y : Y) (M : ℕ) (hM : Sh.shellIndex y + 2 ≤ M) :
    Sh.totalBumpSum y = ∑ n ∈ Finset.range M, Sh.bumpSum n y := by
  unfold ShellPartitionOfUnity.totalBumpSum
  refine finsum_eq_sum_of_support_subset _ ?_
  intro n hn
  simp only [Finset.coe_range, mem_Iio]
  by_contra h
  exact hn (Sh.bumpSum_eq_zero_of_le n y (by omega))

theorem ShellPartitionOfUnity.totalWeightedSum_eq_sum_range (i : K.chartIndexType) (y : Y) (M : ℕ) (hM : Sh.shellIndex y + 2 ≤ M) :
    Sh.totalWeightedSum R i y = ∑ n ∈ Finset.range M, Sh.shellWeightedSum R i n y := by
  unfold ShellPartitionOfUnity.totalWeightedSum
  refine finsum_eq_sum_of_support_subset _ ?_
  intro n hn
  simp only [Finset.coe_range, mem_Iio]
  by_contra h
  exact hn (Sh.shellWeightedSum_eq_zero_of_le R i n y (by omega))

theorem ShellPartitionOfUnity.bumpSum_nonneg (n : ℕ) (y : Y) : 0 ≤ Sh.bumpSum n y :=
  Finset.sum_nonneg fun a _ => Sh.bump_nonneg n a y

theorem ShellPartitionOfUnity.one_le_totalBumpSum (y : Y) : 1 ≤ Sh.totalBumpSum y := by
  rw [Sh.totalBumpSum_eq_sum_range y (Sh.shellIndex y + 2) le_rfl]
  have h := Finset.single_le_sum (f := fun n => Sh.bumpSum n y) (fun n _ => Sh.bumpSum_nonneg n y)
    (Finset.mem_range.2 (show Sh.shellIndex y < Sh.shellIndex y + 2 by omega))
  have h1 : Sh.bumpSum (Sh.shellIndex y) y = 1 := Sh.sum_bump_shellIndex_eq_one y
  linarith

theorem ShellPartitionOfUnity.totalBumpSum_pos (y : Y) : 0 < Sh.totalBumpSum y := lt_of_lt_of_le one_pos (Sh.one_le_totalBumpSum y)

theorem ShellPartitionOfUnity.mem_chart_source_of_bump_ne_zero (n : ℕ) (a : Fin (Sh.numBumps n)) (y : Y) (h : Sh.bump n a y ≠ 0) :
    y ∈ (K.chart (Sh.centerChartIndex n a)).source :=
  Sh.tsupport_bump_subset_source n a (subset_tsupport _ (Function.mem_support.2 h))

theorem ShellPartitionOfUnity.isAssociatedSection_smoothedSection : K.IsAssociatedSection R (Sh.smoothedSection R) := by
  intro i j y hy
  have hG : Sh.totalWeightedSum R i y = R.toFun (K.transition i j y) (Sh.totalWeightedSum R j y) := by
    rw [Sh.totalWeightedSum_eq_sum_range R i y _ le_rfl, Sh.totalWeightedSum_eq_sum_range R j y _ le_rfl, map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold ShellPartitionOfUnity.shellWeightedSum
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h0 : Sh.bump n a y = 0
    · simp [h0]
    · rw [map_smul, ← ContinuousLinearMap.mul_apply, ← R.map_mul,
        K.transition_mul_transition i j (Sh.centerChartIndex n a) y ⟨hy, Sh.mem_chart_source_of_bump_ne_zero n a y h0⟩]
  unfold ShellPartitionOfUnity.smoothedSection
  rw [map_smul, hG]

theorem ShellPartitionOfUnity.norm_smoothedSection_sub_le (hf : K.IsAssociatedSection R f) (i : K.chartIndexType) (y : Y) (hy : y ∈ (K.chart i).source) :
    ‖Sh.smoothedSection R i y - f i y‖ ≤ 1 / ((Sh.shellIndex y : ℝ) + 1) := by
  set M := Sh.shellIndex y + 2
  set δ : ℝ := 1 / ((Sh.shellIndex y : ℝ) + 1)
  have hS := Sh.totalBumpSum_pos y
  have key : Sh.totalWeightedSum R i y - Sh.totalBumpSum y • f i y =
      ∑ n ∈ Finset.range M, ∑ a, Sh.bump n a y • (R.toFun (K.transition i (Sh.centerChartIndex n a) y) (Sh.centerValue n a) - f i y) := by
    rw [Sh.totalWeightedSum_eq_sum_range R i y M le_rfl, Sh.totalBumpSum_eq_sum_range y M le_rfl, Finset.sum_smul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold ShellPartitionOfUnity.shellWeightedSum ShellPartitionOfUnity.bumpSum
    rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [smul_sub]
  have term : ∀ n a, ‖Sh.bump n a y • (R.toFun (K.transition i (Sh.centerChartIndex n a) y) (Sh.centerValue n a) - f i y)‖ ≤
      Sh.bump n a y * δ := by
    intro n a
    by_cases h0 : Sh.bump n a y = 0
    · simp [h0]
    have hq := Sh.mem_chart_source_of_bump_ne_zero n a y h0
    rw [norm_smul, Real.norm_of_nonneg (Sh.bump_nonneg n a y)]
    refine mul_le_mul_of_nonneg_left ?_ (Sh.bump_nonneg n a y)
    rw [hf i (Sh.centerChartIndex n a) y ⟨hy, hq⟩, ← map_sub,
      R.norm_map_of_mem_unitary _ (K.transition_mem_unitary i (Sh.centerChartIndex n a) y ⟨hy, hq⟩), norm_sub_rev]
    exact Sh.norm_sub_le_of_bump_ne_zero n a y h0
  have hsum : ‖Sh.totalWeightedSum R i y - Sh.totalBumpSum y • f i y‖ ≤ Sh.totalBumpSum y * δ := by
    rw [key, Sh.totalBumpSum_eq_sum_range y M le_rfl, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
    unfold ShellPartitionOfUnity.bumpSum
    rw [Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => term n a)
  have : Sh.smoothedSection R i y - f i y = (Sh.totalBumpSum y)⁻¹ • (Sh.totalWeightedSum R i y - Sh.totalBumpSum y • f i y) := by
    unfold ShellPartitionOfUnity.smoothedSection
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hS.ne', one_smul]
  rw [this, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hS.le)]
  calc (Sh.totalBumpSum y)⁻¹ * ‖Sh.totalWeightedSum R i y - Sh.totalBumpSum y • f i y‖ ≤ (Sh.totalBumpSum y)⁻¹ * (Sh.totalBumpSum y * δ) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hS.le)
    _ = δ := by field_simp

theorem ShellPartitionOfUnity.isSmoothFamily_smoothedSection : K.IsSmoothFamily (Sh.smoothedSection R) := by
  intro i
  apply contDiffOn_of_locally_contDiffOn
  intro x hx
  set y := (K.chart i).symm x
  obtain ⟨V, hVsub, hVo, hyV⟩ := mem_nhds_iff.1 (Sh.eventually_shellIndex_le_succ y)
  refine ⟨(K.chart i).target ∩ (K.chart i).symm ⁻¹' V, (K.chart i).isOpen_inter_preimage_symm hVo,
    ⟨hx, hyV⟩, ?_⟩
  set M := Sh.shellIndex y + 3
  have hN : ∀ x' ∈ (K.chart i).target ∩ ((K.chart i).target ∩ (K.chart i).symm ⁻¹' V),
      Sh.shellIndex ((K.chart i).symm x') + 2 ≤ M := by
    intro x' hx'
    have := hVsub hx'.2.2
    simp only [mem_ofPred_eq] at this
    omega
  have hT : ContDiffOn ℝ ∞ (fun x' => ∑ n ∈ Finset.range M, Sh.bumpSum n ((K.chart i).symm x'))
      (K.chart i).target := by
    refine ContDiffOn.sum fun n _ => ?_
    unfold ShellPartitionOfUnity.bumpSum
    exact ContDiffOn.sum fun a _ => (Sh.isSmoothFamily_bump n a i : _)
  have hG : ContDiffOn ℝ ∞ (fun x' => ∑ n ∈ Finset.range M, Sh.shellWeightedSum R i n ((K.chart i).symm x'))
      (K.chart i).target := by
    refine ContDiffOn.sum fun n _ => ?_
    unfold ShellPartitionOfUnity.shellWeightedSum
    exact ContDiffOn.sum fun a _ =>
      contDiffOn_bump_smul_transition K R i (Sh.centerChartIndex n a) (Sh.bump n a) (Sh.centerValue n a) (Sh.isSmoothFamily_bump n a) (Sh.tsupport_bump_subset_source n a)
  have hmain : ContDiffOn ℝ ∞ (fun x' => (∑ n ∈ Finset.range M, Sh.bumpSum n ((K.chart i).symm x'))⁻¹ •
      ∑ n ∈ Finset.range M, Sh.shellWeightedSum R i n ((K.chart i).symm x'))
      ((K.chart i).target ∩ ((K.chart i).target ∩ (K.chart i).symm ⁻¹' V)) := by
    refine ((hT.mono inter_subset_left).inv ?_).smul (hG.mono inter_subset_left)
    intro x' hx'
    rw [← Sh.totalBumpSum_eq_sum_range _ M (hN x' hx')]
    exact (Sh.totalBumpSum_pos _).ne'
  refine hmain.congr ?_
  intro x' hx'
  simp only [Function.comp_apply, ShellPartitionOfUnity.smoothedSection]
  rw [Sh.totalBumpSum_eq_sum_range _ M (hN x' hx'), Sh.totalWeightedSum_eq_sum_range R i _ M (hN x' hx')]

theorem ShellPartitionOfUnity.tendsto_inv_shellIndex_cocompact : Tendsto (fun y => 1 / ((Sh.shellIndex y : ℝ) + 1)) (cocompact Y) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
  obtain ⟨C, hC, hCN⟩ := Sh.exists_isCompact_of_shellIndex_le M
  rw [Filter.eventually_iff, Filter.mem_cocompact]
  refine ⟨C, hC, fun y hy => ?_⟩
  have hNy : M < Sh.shellIndex y := by
    by_contra h
    exact hy (hCN y (by omega))
  have hpos : (0 : ℝ) < (Sh.shellIndex y : ℝ) + 1 := by positivity
  simp only [mem_ofPred_eq, Real.dist_eq, sub_zero]
  rw [abs_of_pos (by positivity)]
  refine lt_of_le_of_lt ?_ hM
  apply one_div_le_one_div_of_le (by positivity)
  have : (M : ℝ) < Sh.shellIndex y := by exact_mod_cast hNy
  linarith

end SmoothSectionPartitionOfUnity
end MonopoleEquations
