import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.ScaledSphereEmbeddings
import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.UnitSpeedField

open scoped Manifold Topology ContDiff Bundle EuclideanSpace
open Set Function Filter Metric

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement

open ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

namespace GradientSlabData

variable (S : GradientSlabData I M) {b : ℝ} {p q : M}

def unstableSetInLevel (p : M) (b : ℝ) : Set M := {z | S.heightFunction z = b ∧ Tendsto (fun t => S.cutoffFlow t z) atBot (𝓝 p)}

def stableSetInLevel (q : M) (b : ℝ) : Set M := {z | S.heightFunction z = b ∧ Tendsto (fun t => S.cutoffFlow t z) atTop (𝓝 q)}

variable {S}

theorem disjoint_unstableSetInLevel {p p' : M} (h : p ≠ p') (b : ℝ) : Disjoint (S.unstableSetInLevel p b) (S.unstableSetInLevel p' b) :=
  Set.disjoint_left.2 fun _ hz hz' => h (tendsto_nhds_unique hz.2 hz'.2)

theorem disjoint_stableSetInLevel {q q' : M} (h : q ≠ q') (b : ℝ) : Disjoint (S.stableSetInLevel q b) (S.stableSetInLevel q' b) :=
  Set.disjoint_left.2 fun _ hz hz' => h (tendsto_nhds_unique hz.2 hz'.2)

lemma heightFunction_le_flow_of_tendsto_backward {z : M} (hz : Tendsto (fun t => S.cutoffFlow t z) atBot (𝓝 p)) (t : ℝ) : S.heightFunction p ≤ S.heightFunction (S.cutoffFlow t z) :=
  (S.monotone_heightFunction_flow z).le_of_tendsto ((S.contMDiff_heightFunction.continuous.tendsto p).comp hz) t

lemma heightFunction_flow_le_of_tendsto_atTop {z : M} (hz : Tendsto (fun t => S.cutoffFlow t z) atTop (𝓝 q)) (t : ℝ) : S.heightFunction (S.cutoffFlow t z) ≤ S.heightFunction q :=
  (S.monotone_heightFunction_flow z).ge_of_tendsto ((S.contMDiff_heightFunction.continuous.tendsto q).comp hz) t

lemma tendsto_flow_flow_backward_iff (z : M) (s : ℝ) :
    Tendsto (fun t => S.cutoffFlow t (S.cutoffFlow s z)) atBot (𝓝 p) ↔ Tendsto (fun t => S.cutoffFlow t z) atBot (𝓝 p) := by
  have h : (fun t => S.cutoffFlow t (S.cutoffFlow s z)) = (fun t => S.cutoffFlow t z) ∘ fun t => t + s := by
    funext t; simp only [Function.comp_apply, S.cutoffFlow_add]
  rw [h]
  constructor
  · intro h'
    have := h'.comp (tendsto_atBot_add_const_right atBot (-s) tendsto_id)
    refine this.congr fun t => ?_
    simp only [Function.comp_apply, id, neg_add_cancel_right]
  · intro h'; exact h'.comp (tendsto_atBot_add_const_right atBot s tendsto_id)

lemma tendsto_flow_flow_atTop_iff (z : M) (s : ℝ) :
    Tendsto (fun t => S.cutoffFlow t (S.cutoffFlow s z)) atTop (𝓝 q) ↔ Tendsto (fun t => S.cutoffFlow t z) atTop (𝓝 q) := by
  have h : (fun t => S.cutoffFlow t (S.cutoffFlow s z)) = (fun t => S.cutoffFlow t z) ∘ fun t => t + s := by
    funext t; simp only [Function.comp_apply, S.cutoffFlow_add]
  rw [h]
  constructor
  · intro h'
    have := h'.comp (tendsto_atTop_add_const_right atTop (-s) tendsto_id)
    refine this.congr fun t => ?_
    simp only [Function.comp_apply, id, neg_add_cancel_right]
  · intro h'; exact h'.comp (tendsto_atTop_add_const_right atTop s tendsto_id)

structure CriticalPointBelowLevel (S : GradientSlabData I M) (p : M) (b : ℝ) : Prop where
  isCriticalPoint : IsCriticalPoint I S.heightFunction p
  value_mem_Ioo : S.heightFunction p ∈ Ioo (S.lower + 2 * S.margin) (S.upper - 2 * S.margin)
  value_lt_level : S.heightFunction p < b
  level_lt_upper_sub_margin : b < S.upper - S.margin
  not_isCriticalPoint_of_eq_level : ∀ z, S.heightFunction z = b → ¬ IsCriticalPoint I S.heightFunction z
  mem_orbitsMeetingLevel_of_backward_limit : ∀ z, Tendsto (fun t => S.cutoffFlow t z) atBot (𝓝 p) → z ≠ p → z ∈ S.orbitsMeetingLevel b

structure CriticalPointAboveLevel (S : GradientSlabData I M) (q : M) (b : ℝ) : Prop where
  isCriticalPoint : IsCriticalPoint I S.heightFunction q
  value_mem_Ioo : S.heightFunction q ∈ Ioo (S.lower + 2 * S.margin) (S.upper - 2 * S.margin)
  level_lt_value : b < S.heightFunction q
  lower_add_margin_lt_level : S.lower + S.margin < b
  not_isCriticalPoint_of_eq_level : ∀ z, S.heightFunction z = b → ¬ IsCriticalPoint I S.heightFunction z
  mem_orbitsMeetingLevel_of_tendsto_atTop : ∀ z, Tendsto (fun t => S.cutoffFlow t z) atTop (𝓝 q) → z ≠ q → z ∈ S.orbitsMeetingLevel b

namespace CriticalPointBelowLevel

variable (C : S.CriticalPointBelowLevel p b)
include C

lemma level_mem_Ioo : b ∈ Ioo (S.lower + S.margin) (S.upper - S.margin) :=
  ⟨by linarith [C.value_mem_Ioo.1, C.value_lt_level, S.margin_pos], C.level_lt_upper_sub_margin⟩

lemma heightFunction_mem_Ioo : S.heightFunction p ∈ Ioo (S.lower + S.margin) (S.upper - S.margin) :=
  ⟨by linarith [C.value_mem_Ioo.1, S.margin_pos], by linarith [C.value_mem_Ioo.2, S.margin_pos]⟩

lemma regularInteriorLevel : S.RegularInteriorLevel b where
  level_mem_Ioo := C.level_mem_Ioo
  not_isCriticalPoint := C.not_isCriticalPoint_of_eq_level

end CriticalPointBelowLevel

namespace CriticalPointAboveLevel

variable (A : S.CriticalPointAboveLevel q b)
include A

lemma level_mem_Ioo : b ∈ Ioo (S.lower + S.margin) (S.upper - S.margin) :=
  ⟨A.lower_add_margin_lt_level, by linarith [A.value_mem_Ioo.2, A.level_lt_value, S.margin_pos]⟩

lemma heightFunction_mem_Ioo : S.heightFunction q ∈ Ioo (S.lower + S.margin) (S.upper - S.margin) :=
  ⟨by linarith [A.value_mem_Ioo.1, S.margin_pos], by linarith [A.value_mem_Ioo.2, S.margin_pos]⟩

lemma regularInteriorLevel : S.RegularInteriorLevel b where
  level_mem_Ioo := A.level_mem_Ioo
  not_isCriticalPoint := A.not_isCriticalPoint_of_eq_level

end CriticalPointAboveLevel

namespace AdaptedChart

variable {lam : ℕ}

structure UnstableSphereRadii (Ψ : S.AdaptedChart p lam) (b R ε : ℝ) : Prop where
  radius_pos : 0 < ε
  radius_lt_chartRadius : ε < R
  closedBall_subset_target : closedBall (0 : Fin (Module.finrank ℝ E) → ℝ) R ⊆ Ψ.chart.target
  value_add_sq_lt_level : S.heightFunction p + ε ^ 2 < b
  regularInteriorLevel_value_add_sq : S.RegularInteriorLevel (S.heightFunction p + ε ^ 2)

structure StableSphereRadii (Ψ : S.AdaptedChart q lam) (b R ε : ℝ) : Prop where
  radius_pos : 0 < ε
  radius_lt_chartRadius : ε < R
  closedBall_subset_target : closedBall (0 : Fin (Module.finrank ℝ E) → ℝ) R ⊆ Ψ.chart.target
  level_lt_value_sub_sq : b < S.heightFunction q - ε ^ 2
  regularInteriorLevel_value_sub_sq : S.RegularInteriorLevel (S.heightFunction q - ε ^ 2)

variable (Ψ : S.AdaptedChart p lam) {k : ℕ}

lemma tendsto_backward_flow_unstableChartMap (hk : lam + k = Module.finrank ℝ E) {R ε : ℝ} (hε : 0 < ε) (hεR : ε ≤ R)
    (hball : closedBall (0 : Fin (Module.finrank ℝ E) → ℝ) R ⊆ Ψ.chart.target)
    (u : sphere (0 : EuclideanSpace ℝ (Fin k)) 1) :
    Tendsto (fun t => S.cutoffFlow t (Ψ.unstableChartMap hk ε u)) atBot (𝓝 p) := by
  have hyt : scaledUnstableEmbedding (E := E) hk ε u ∈ Ψ.chart.target := Ψ.scaledUnstableEmbedding_mem_chart_target hk hε hεR hball u
  have hx : Ψ.unstableChartMap hk ε u ∈ Ψ.chart.source := Ψ.chart.map_target hyt
  have hΨx : Ψ.chart (Ψ.unstableChartMap hk ε u) = scaledUnstableEmbedding (E := E) hk ε u := Ψ.chart.right_inv hyt
  have hmem : scaledUnstableEmbedding (E := E) hk ε u ∈ unstableSphere lam ε := by
    rw [scaledUnstableEmbedding_apply]; exact unstableCoordEmbedding_smul_mem_unstableSphere lam k hk hε.le u
  refine Ψ.tendsto_flow_backward_of_memUnstableSubspace hx (hΨx ▸ hmem.1) fun r hr => hball (mem_closedBall_zero_iff.2 ?_)
  rw [hΨx, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.1]
  calc r * ‖scaledUnstableEmbedding (E := E) hk ε u‖ ≤ 1 * ε :=
        mul_le_mul hr.2 (norm_le_of_mem_unstableSphere lam hε.le hmem) (norm_nonneg _) zero_le_one
    _ ≤ R := by rw [one_mul]; exact hεR

variable (Ψ' : S.AdaptedChart q lam)

lemma tendsto_flow_stableChartMap_atTop (hk : lam + k = Module.finrank ℝ E) {R ε : ℝ} (hε : 0 < ε) (hεR : ε ≤ R)
    (hball : closedBall (0 : Fin (Module.finrank ℝ E) → ℝ) R ⊆ Ψ'.chart.target)
    (u : sphere (0 : EuclideanSpace ℝ (Fin lam)) 1) :
    Tendsto (fun t => S.cutoffFlow t (Ψ'.stableChartMap hk ε u)) atTop (𝓝 q) := by
  have hyt : scaledStableEmbedding (E := E) hk ε u ∈ Ψ'.chart.target := Ψ'.scaledStableEmbedding_mem_chart_target hk hε hεR hball u
  have hx : Ψ'.stableChartMap hk ε u ∈ Ψ'.chart.source := Ψ'.chart.map_target hyt
  have hΨx : Ψ'.chart (Ψ'.stableChartMap hk ε u) = scaledStableEmbedding (E := E) hk ε u := Ψ'.chart.right_inv hyt
  have hmem : scaledStableEmbedding (E := E) hk ε u ∈ stableSphere lam ε := by
    rw [scaledStableEmbedding_apply]; exact stableCoordEmbedding_smul_mem_stableSphere lam k hk hε.le u
  refine Ψ'.tendsto_flow_atTop_of_memStableSubspace hx (hΨx ▸ hmem.1) fun r hr => hball (mem_closedBall_zero_iff.2 ?_)
  rw [hΨx, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.1]
  calc r * ‖scaledStableEmbedding (E := E) hk ε u‖ ≤ 1 * ε :=
        mul_le_mul hr.2 (norm_le_of_mem_stableSphere lam hε.le hmem) (norm_nonneg _) zero_le_one
    _ ≤ R := by rw [one_mul]; exact hεR

end AdaptedChart

lemma levelProjection_injOn_of_regularInteriorLevel {b₁ : ℝ} (hreg₁ : S.RegularInteriorLevel b₁) :
    InjOn (S.levelProjection b) (S.heightFunction ⁻¹' {b₁}) := by
  intro z₁ hz₁ z₂ hz₂ heq
  have h1 : z₁ = S.cutoffFlow (-S.crossingTime b z₁) (S.levelProjection b z₁) := (S.flow_neg_crossingTime_levelProjection z₁).symm
  have h2 : z₂ = S.cutoffFlow (-S.crossingTime b z₂) (S.levelProjection b z₁) := by rw [heq]; exact (S.flow_neg_crossingTime_levelProjection z₂).symm
  have hF1 : S.heightFunction (S.cutoffFlow (-S.crossingTime b z₁) (S.levelProjection b z₁)) = b₁ := by rw [← h1]; exact hz₁
  have hF2 : S.heightFunction (S.cutoffFlow (-S.crossingTime b z₂) (S.levelProjection b z₁)) = b₁ := by rw [← h2]; exact hz₂
  have := hreg₁.time_eq_of_heightFunction_flow_eq hF1 hF2
  rw [h1, h2, this]

namespace CriticalPointBelowLevel

variable (C : S.CriticalPointBelowLevel p b) {lam k : ℕ} {Ψ : S.AdaptedChart p lam} {R ε : ℝ}
include C

omit C in
lemma unstableChartMap_mem_levelSetFlowAbove (hk : lam + k = Module.finrank ℝ E) (h : Ψ.UnstableSphereRadii b R ε)
    (u : sphere (0 : EuclideanSpace ℝ (Fin k)) 1) :
    Ψ.unstableChartMap hk ε u ∈ S.levelSetFlowAbove (S.heightFunction p + ε ^ 2) (S.heightFunction p) :=
  Ψ.image_unstableSphere_subset_levelSetFlowAbove h.radius_pos h.radius_lt_chartRadius.le h.closedBall_subset_target
    ⟨_, by rw [GradientSlabData.AdaptedChart.scaledUnstableEmbedding_apply]; exact unstableCoordEmbedding_smul_mem_unstableSphere lam k hk h.radius_pos.le u, rfl⟩

omit C in
lemma unstableChartMap_ne (hk : lam + k = Module.finrank ℝ E) (h : Ψ.UnstableSphereRadii b R ε)
    (u : sphere (0 : EuclideanSpace ℝ (Fin k)) 1) : Ψ.unstableChartMap hk ε u ≠ p := by
  intro he
  have := (CriticalPointBelowLevel.unstableChartMap_mem_levelSetFlowAbove hk h u).1
  rw [he] at this
  nlinarith [h.radius_pos]

lemma unstableChartMap_mem_orbitsMeetingLevel (hk : lam + k = Module.finrank ℝ E) (h : Ψ.UnstableSphereRadii b R ε)
    (u : sphere (0 : EuclideanSpace ℝ (Fin k)) 1) : Ψ.unstableChartMap hk ε u ∈ S.orbitsMeetingLevel b :=
  C.mem_orbitsMeetingLevel_of_backward_limit _ (Ψ.tendsto_backward_flow_unstableChartMap hk h.radius_pos h.radius_lt_chartRadius.le h.closedBall_subset_target u) (CriticalPointBelowLevel.unstableChartMap_ne hk h u)

lemma unstableSphereToLevel_mem_unstableSetInLevel (hk : lam + k = Module.finrank ℝ E) (h : Ψ.UnstableSphereRadii b R ε)
    (u : sphere (0 : EuclideanSpace ℝ (Fin k)) 1) : Ψ.unstableSphereToLevel b hk ε u ∈ S.unstableSetInLevel p b := by
  refine ⟨heightFunction_levelProjection (C.unstableChartMap_mem_orbitsMeetingLevel hk h u), ?_⟩
  rw [GradientSlabData.AdaptedChart.unstableSphereToLevel, GradientSlabData.levelProjection, tendsto_flow_flow_backward_iff]
  exact Ψ.tendsto_backward_flow_unstableChartMap hk h.radius_pos h.radius_lt_chartRadius.le h.closedBall_subset_target u

lemma heightFunction_unstableSphereToLevel (hk : lam + k = Module.finrank ℝ E) (h : Ψ.UnstableSphereRadii b R ε)
    (u : sphere (0 : EuclideanSpace ℝ (Fin k)) 1) : S.heightFunction (Ψ.unstableSphereToLevel b hk ε u) = b :=
  (C.unstableSphereToLevel_mem_unstableSetInLevel hk h u).1

theorem range_unstableSphereToLevel [SigmaCompactSpace M] (hk : lam + k = Module.finrank ℝ E) (h : Ψ.UnstableSphereRadii b R ε) :
    range (Ψ.unstableSphereToLevel b hk ε) = S.unstableSetInLevel p b := by
  refine Subset.antisymm (by rintro _ ⟨u, rfl⟩; exact C.unstableSphereToLevel_mem_unstableSetInLevel hk h u) fun w hw => ?_
  have hε := h.radius_pos
  set b₁ := S.heightFunction p + ε ^ 2 with hb₁
  have hlim : Tendsto (fun t => S.heightFunction (S.cutoffFlow t w)) atBot (𝓝 (S.heightFunction p)) := (S.contMDiff_heightFunction.continuous.tendsto p).comp hw.2
  obtain ⟨t₀, ht₀⟩ := (hlim.eventually (Iio_mem_nhds (show S.heightFunction p < b₁ by rw [hb₁]; nlinarith))).exists
  have hwb₁ : w ∈ S.orbitsMeetingLevel b₁ := by
    have hcont : ContinuousOn (fun t => S.heightFunction (S.cutoffFlow t w)) (Icc (min t₀ 0) 0) :=
      (S.contMDiff_heightFunction.continuous.comp (S.continuous_flow_apply w)).continuousOn
    have ha : S.heightFunction (S.cutoffFlow (min t₀ 0) w) ≤ b₁ := ((S.monotone_heightFunction_flow w) (min_le_left _ _)).trans ht₀.le
    have hb' : b₁ ≤ S.heightFunction (S.cutoffFlow 0 w) := by rw [S.cutoffFlow_zero, hw.1]; exact h.value_add_sq_lt_level.le
    obtain ⟨s, -, hs⟩ := intermediate_value_Icc (min_le_right _ _) hcont ⟨ha, hb'⟩
    exact ⟨s, hs⟩
  set z := S.levelProjection b₁ w with hz
  have hz₁ : z ∈ S.levelSetFlowAbove b₁ (S.heightFunction p) := by
    refine ⟨heightFunction_levelProjection hwb₁, fun t => ?_⟩
    rw [hz, GradientSlabData.levelProjection, ← S.cutoffFlow_add]; exact heightFunction_le_flow_of_tendsto_backward hw.2 _
  have hzconv : Tendsto (fun t => S.cutoffFlow t z) atBot (𝓝 p) := by rw [hz, GradientSlabData.levelProjection, tendsto_flow_flow_backward_iff]; exact hw.2
  have hzmem := Ψ.mem_image_unstableSphere_of_tendsto h.radius_pos h.radius_lt_chartRadius h.closedBall_subset_target h.regularInteriorLevel_value_add_sq hz₁ hzconv
  obtain ⟨y, hy, hyz⟩ := hzmem
  obtain ⟨u, hu⟩ := exists_eq_unstableCoordEmbedding_smul lam k hk h.radius_pos hy
  refine ⟨u, ?_⟩
  have hsm : Ψ.unstableChartMap hk ε u = z := by
    rw [GradientSlabData.AdaptedChart.unstableChartMap, GradientSlabData.AdaptedChart.scaledUnstableEmbedding_apply, hu]; exact hyz
  have hwb : w ∈ S.orbitsMeetingLevel b := ⟨0, by rw [S.cutoffFlow_zero]; exact hw.1⟩
  rw [GradientSlabData.AdaptedChart.unstableSphereToLevel, hsm, hz, C.regularInteriorLevel.levelProjection_levelProjection hwb, C.regularInteriorLevel.levelProjection_eq_self hw.1]

omit C in
theorem unstableSphereToLevel_injective (hk : lam + k = Module.finrank ℝ E) (h : Ψ.UnstableSphereRadii b R ε) :
    Injective (Ψ.unstableSphereToLevel b hk ε) := by
  intro u v huv
  have h1 := levelProjection_injOn_of_regularInteriorLevel (b := b) h.regularInteriorLevel_value_add_sq
    (CriticalPointBelowLevel.unstableChartMap_mem_levelSetFlowAbove hk h u).1 (CriticalPointBelowLevel.unstableChartMap_mem_levelSetFlowAbove hk h v).1 huv
  have h2 := Ψ.chart.symm.injOn (Ψ.scaledUnstableEmbedding_mem_chart_target hk h.radius_pos h.radius_lt_chartRadius.le h.closedBall_subset_target u)
    (Ψ.scaledUnstableEmbedding_mem_chart_target hk h.radius_pos h.radius_lt_chartRadius.le h.closedBall_subset_target v) h1
  exact Subtype.ext (GradientSlabData.AdaptedChart.scaledUnstableEmbedding_injective hk h.radius_pos.ne' h2)

variable {m : ℕ}

theorem contMDiff_unstableSphereToLevel (hk : lam + (m + 1) = Module.finrank ℝ E) (h : Ψ.UnstableSphereRadii b R ε) :
    ContMDiff (𝓡 m) I ∞ (Ψ.unstableSphereToLevel b hk ε) := fun u =>
  ((C.regularInteriorLevel.contMDiffAt_levelProjection (C.unstableChartMap_mem_orbitsMeetingLevel hk h u)).comp (u : EuclideanSpace ℝ (Fin (m + 1)))
    (Ψ.contMDiffAt_unstableChartMap hk h.radius_pos h.radius_lt_chartRadius.le h.closedBall_subset_target u)).comp u (contMDiff_coe_sphere u)

theorem mfderiv_unstableSphereToLevel_injective (hk : lam + (m + 1) = Module.finrank ℝ E) (h : Ψ.UnstableSphereRadii b R ε)
    (u : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    Injective (mfderiv (𝓡 m) I (Ψ.unstableSphereToLevel b hk ε) u) := by
  set b₁ := S.heightFunction p + ε ^ 2 with hb₁
  have hreg₁ : S.RegularInteriorLevel b₁ := h.regularInteriorLevel_value_add_sq
  set ψ : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → M := fun u => Ψ.unstableChartMap hk ε u with hψ
  have hψd : ∀ v, Injective (mfderiv (𝓡 m) I ψ v) := by
    intro v
    have hc := contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin (m + 1))) (n := m) (m := ∞) v
    have h1 := (Ψ.contMDiffAt_unstableChartMap hk h.radius_pos h.radius_lt_chartRadius.le h.closedBall_subset_target v).mdifferentiableAt (by simp)
    have h2 := hc.mdifferentiableAt (by simp)
    rw [hψ, show (fun u : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 => Ψ.unstableChartMap hk ε u) =
      Ψ.unstableChartMap hk ε ∘ Subtype.val from rfl, mfderiv_comp v h1 h2]
    exact (Ψ.mfderiv_unstableChartMap_injective hk h.radius_pos h.radius_lt_chartRadius.le h.closedBall_subset_target v).comp (mfderiv_coe_sphere_injective v)
  have hleft : S.levelProjection b₁ ∘ Ψ.unstableSphereToLevel b hk ε = ψ := by
    ext v
    have hvS₁ : Ψ.unstableChartMap hk ε v ∈ S.orbitsMeetingLevel b₁ := ⟨0, by rw [S.cutoffFlow_zero]; exact (CriticalPointBelowLevel.unstableChartMap_mem_levelSetFlowAbove hk h v).1⟩
    show S.levelProjection b₁ (S.cutoffFlow (S.crossingTime b (Ψ.unstableChartMap hk ε v)) (Ψ.unstableChartMap hk ε v)) = Ψ.unstableChartMap hk ε v
    rw [hreg₁.levelProjection_flow hvS₁, hreg₁.levelProjection_eq_self (CriticalPointBelowLevel.unstableChartMap_mem_levelSetFlowAbove hk h v).1]
  have hf : MDifferentiableAt (𝓡 m) I (Ψ.unstableSphereToLevel b hk ε) u :=
    (C.contMDiff_unstableSphereToLevel hk h u).mdifferentiableAt (by simp)
  have hg : MDifferentiableAt I I (S.levelProjection b₁) (Ψ.unstableSphereToLevel b hk ε u) := by
    refine (hreg₁.contMDiffAt_levelProjection ?_).mdifferentiableAt (by simp)
    rw [GradientSlabData.AdaptedChart.unstableSphereToLevel, GradientSlabData.levelProjection, flow_mem_orbitsMeetingLevel_iff]
    exact ⟨0, by rw [S.cutoffFlow_zero]; exact (CriticalPointBelowLevel.unstableChartMap_mem_levelSetFlowAbove hk h u).1⟩
  have key := mfderiv_comp u hg hf
  rw [hleft] at key
  have hinj := hψd u
  rw [key] at hinj
  intro v₁ v₂ hv
  refine hinj ?_
  change (mfderiv I I (S.levelProjection b₁) (Ψ.unstableSphereToLevel b hk ε u)) ((mfderiv (𝓡 m) I (Ψ.unstableSphereToLevel b hk ε) u) v₁) =
    (mfderiv I I (S.levelProjection b₁) (Ψ.unstableSphereToLevel b hk ε u)) ((mfderiv (𝓡 m) I (Ψ.unstableSphereToLevel b hk ε) u) v₂)
  rw [hv]

end CriticalPointBelowLevel

namespace CriticalPointAboveLevel

variable (A : S.CriticalPointAboveLevel q b) {lam k : ℕ} {Ψ' : S.AdaptedChart q lam} {R ε : ℝ}
include A

omit A in
lemma stableChartMap_mem_levelSetFlowBelow (hk : lam + k = Module.finrank ℝ E) (h : Ψ'.StableSphereRadii b R ε)
    (u : sphere (0 : EuclideanSpace ℝ (Fin lam)) 1) :
    Ψ'.stableChartMap hk ε u ∈ S.levelSetFlowBelow (S.heightFunction q - ε ^ 2) (S.heightFunction q) :=
  Ψ'.image_stableSphere_subset_levelSetFlowBelow h.radius_pos h.radius_lt_chartRadius.le h.closedBall_subset_target
    ⟨_, by rw [GradientSlabData.AdaptedChart.scaledStableEmbedding_apply]; exact stableCoordEmbedding_smul_mem_stableSphere lam k hk h.radius_pos.le u, rfl⟩

omit A in
lemma stableChartMap_ne (hk : lam + k = Module.finrank ℝ E) (h : Ψ'.StableSphereRadii b R ε)
    (u : sphere (0 : EuclideanSpace ℝ (Fin lam)) 1) : Ψ'.stableChartMap hk ε u ≠ q := by
  intro he
  have := (CriticalPointAboveLevel.stableChartMap_mem_levelSetFlowBelow hk h u).1
  rw [he] at this
  nlinarith [h.radius_pos]

lemma stableChartMap_mem_orbitsMeetingLevel (hk : lam + k = Module.finrank ℝ E) (h : Ψ'.StableSphereRadii b R ε)
    (u : sphere (0 : EuclideanSpace ℝ (Fin lam)) 1) : Ψ'.stableChartMap hk ε u ∈ S.orbitsMeetingLevel b :=
  A.mem_orbitsMeetingLevel_of_tendsto_atTop _ (Ψ'.tendsto_flow_stableChartMap_atTop hk h.radius_pos h.radius_lt_chartRadius.le h.closedBall_subset_target u) (CriticalPointAboveLevel.stableChartMap_ne hk h u)

lemma stableSphereToLevel_mem_stableSetInLevel (hk : lam + k = Module.finrank ℝ E) (h : Ψ'.StableSphereRadii b R ε)
    (u : sphere (0 : EuclideanSpace ℝ (Fin lam)) 1) : Ψ'.stableSphereToLevel b hk ε u ∈ S.stableSetInLevel q b := by
  refine ⟨heightFunction_levelProjection (A.stableChartMap_mem_orbitsMeetingLevel hk h u), ?_⟩
  rw [GradientSlabData.AdaptedChart.stableSphereToLevel, GradientSlabData.levelProjection, tendsto_flow_flow_atTop_iff]
  exact Ψ'.tendsto_flow_stableChartMap_atTop hk h.radius_pos h.radius_lt_chartRadius.le h.closedBall_subset_target u

lemma heightFunction_stableSphereToLevel (hk : lam + k = Module.finrank ℝ E) (h : Ψ'.StableSphereRadii b R ε)
    (u : sphere (0 : EuclideanSpace ℝ (Fin lam)) 1) : S.heightFunction (Ψ'.stableSphereToLevel b hk ε u) = b :=
  (A.stableSphereToLevel_mem_stableSetInLevel hk h u).1

theorem range_stableSphereToLevel [SigmaCompactSpace M] (hk : lam + k = Module.finrank ℝ E) (h : Ψ'.StableSphereRadii b R ε) :
    range (Ψ'.stableSphereToLevel b hk ε) = S.stableSetInLevel q b := by
  refine Subset.antisymm (by rintro _ ⟨u, rfl⟩; exact A.stableSphereToLevel_mem_stableSetInLevel hk h u) fun w hw => ?_
  have hε := h.radius_pos
  set b₂ := S.heightFunction q - ε ^ 2 with hb₂
  have hlim : Tendsto (fun t => S.heightFunction (S.cutoffFlow t w)) atTop (𝓝 (S.heightFunction q)) := (S.contMDiff_heightFunction.continuous.tendsto q).comp hw.2
  obtain ⟨t₀, ht₀⟩ := (hlim.eventually (Ioi_mem_nhds (show b₂ < S.heightFunction q by rw [hb₂]; nlinarith))).exists
  have hwb₂ : w ∈ S.orbitsMeetingLevel b₂ := by
    have hcont : ContinuousOn (fun t => S.heightFunction (S.cutoffFlow t w)) (Icc 0 (max t₀ 0)) :=
      (S.contMDiff_heightFunction.continuous.comp (S.continuous_flow_apply w)).continuousOn
    have ha : S.heightFunction (S.cutoffFlow 0 w) ≤ b₂ := by rw [S.cutoffFlow_zero, hw.1]; exact h.level_lt_value_sub_sq.le
    have hb' : b₂ ≤ S.heightFunction (S.cutoffFlow (max t₀ 0) w) := ht₀.le.trans ((S.monotone_heightFunction_flow w) (le_max_left _ _))
    obtain ⟨s, -, hs⟩ := intermediate_value_Icc (le_max_right _ _) hcont ⟨ha, hb'⟩
    exact ⟨s, hs⟩
  set z := S.levelProjection b₂ w with hz
  have hz₂ : z ∈ S.levelSetFlowBelow b₂ (S.heightFunction q) := by
    refine ⟨heightFunction_levelProjection hwb₂, fun t => ?_⟩
    rw [hz, GradientSlabData.levelProjection, ← S.cutoffFlow_add]; exact heightFunction_flow_le_of_tendsto_atTop hw.2 _
  have hzconv : Tendsto (fun t => S.cutoffFlow t z) atTop (𝓝 q) := by rw [hz, GradientSlabData.levelProjection, tendsto_flow_flow_atTop_iff]; exact hw.2
  have hzmem := Ψ'.mem_image_stableSphere_of_tendsto h.radius_pos h.radius_lt_chartRadius h.closedBall_subset_target h.regularInteriorLevel_value_sub_sq hz₂ hzconv
  obtain ⟨y, hy, hyz⟩ := hzmem
  obtain ⟨u, hu⟩ := exists_eq_stableCoordEmbedding_smul lam k hk h.radius_pos hy
  refine ⟨u, ?_⟩
  have hsm : Ψ'.stableChartMap hk ε u = z := by
    rw [GradientSlabData.AdaptedChart.stableChartMap, GradientSlabData.AdaptedChart.scaledStableEmbedding_apply, hu]; exact hyz
  have hwb : w ∈ S.orbitsMeetingLevel b := ⟨0, by rw [S.cutoffFlow_zero]; exact hw.1⟩
  rw [GradientSlabData.AdaptedChart.stableSphereToLevel, hsm, hz, A.regularInteriorLevel.levelProjection_levelProjection hwb, A.regularInteriorLevel.levelProjection_eq_self hw.1]

omit A in
theorem stableSphereToLevel_injective (hk : lam + k = Module.finrank ℝ E) (h : Ψ'.StableSphereRadii b R ε) :
    Injective (Ψ'.stableSphereToLevel b hk ε) := by
  intro u v huv
  have h1 := levelProjection_injOn_of_regularInteriorLevel (b := b) h.regularInteriorLevel_value_sub_sq
    (CriticalPointAboveLevel.stableChartMap_mem_levelSetFlowBelow hk h u).1 (CriticalPointAboveLevel.stableChartMap_mem_levelSetFlowBelow hk h v).1 huv
  have h2 := Ψ'.chart.symm.injOn (Ψ'.scaledStableEmbedding_mem_chart_target hk h.radius_pos h.radius_lt_chartRadius.le h.closedBall_subset_target u)
    (Ψ'.scaledStableEmbedding_mem_chart_target hk h.radius_pos h.radius_lt_chartRadius.le h.closedBall_subset_target v) h1
  exact Subtype.ext (GradientSlabData.AdaptedChart.scaledStableEmbedding_injective hk h.radius_pos.ne' h2)

theorem contMDiff_stableSphereToLevel {l : ℕ} {Ψ' : S.AdaptedChart q (l + 1)} (hk : (l + 1) + k = Module.finrank ℝ E)
    (h : Ψ'.StableSphereRadii b R ε) : ContMDiff (𝓡 l) I ∞ (Ψ'.stableSphereToLevel b hk ε) := fun u =>
  ((A.regularInteriorLevel.contMDiffAt_levelProjection (A.stableChartMap_mem_orbitsMeetingLevel hk h u)).comp (u : EuclideanSpace ℝ (Fin (l + 1)))
    (Ψ'.contMDiffAt_stableChartMap hk h.radius_pos h.radius_lt_chartRadius.le h.closedBall_subset_target u)).comp u (contMDiff_coe_sphere u)

theorem mfderiv_stableSphereToLevel_injective {l : ℕ} {Ψ' : S.AdaptedChart q (l + 1)} (hk : (l + 1) + k = Module.finrank ℝ E)
    (h : Ψ'.StableSphereRadii b R ε) (u : sphere (0 : EuclideanSpace ℝ (Fin (l + 1))) 1) :
    Injective (mfderiv (𝓡 l) I (Ψ'.stableSphereToLevel b hk ε) u) := by
  set b₂ := S.heightFunction q - ε ^ 2 with hb₂
  have hreg₂ : S.RegularInteriorLevel b₂ := h.regularInteriorLevel_value_sub_sq
  set ψ : sphere (0 : EuclideanSpace ℝ (Fin (l + 1))) 1 → M := fun u => Ψ'.stableChartMap hk ε u with hψ
  have hψd : ∀ v, Injective (mfderiv (𝓡 l) I ψ v) := by
    intro v
    have hc := contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin (l + 1))) (n := l) (m := ∞) v
    have h1 := (Ψ'.contMDiffAt_stableChartMap hk h.radius_pos h.radius_lt_chartRadius.le h.closedBall_subset_target v).mdifferentiableAt (by simp)
    have h2 := hc.mdifferentiableAt (by simp)
    rw [hψ, show (fun u : sphere (0 : EuclideanSpace ℝ (Fin (l + 1))) 1 => Ψ'.stableChartMap hk ε u) =
      Ψ'.stableChartMap hk ε ∘ Subtype.val from rfl, mfderiv_comp v h1 h2]
    exact (Ψ'.mfderiv_stableChartMap_injective hk h.radius_pos h.radius_lt_chartRadius.le h.closedBall_subset_target v).comp (mfderiv_coe_sphere_injective v)
  have hleft : S.levelProjection b₂ ∘ Ψ'.stableSphereToLevel b hk ε = ψ := by
    ext v
    have hvS₂ : Ψ'.stableChartMap hk ε v ∈ S.orbitsMeetingLevel b₂ := ⟨0, by rw [S.cutoffFlow_zero]; exact (CriticalPointAboveLevel.stableChartMap_mem_levelSetFlowBelow hk h v).1⟩
    show S.levelProjection b₂ (S.cutoffFlow (S.crossingTime b (Ψ'.stableChartMap hk ε v)) (Ψ'.stableChartMap hk ε v)) = Ψ'.stableChartMap hk ε v
    rw [hreg₂.levelProjection_flow hvS₂, hreg₂.levelProjection_eq_self (CriticalPointAboveLevel.stableChartMap_mem_levelSetFlowBelow hk h v).1]
  have hf : MDifferentiableAt (𝓡 l) I (Ψ'.stableSphereToLevel b hk ε) u :=
    (A.contMDiff_stableSphereToLevel hk h u).mdifferentiableAt (by simp)
  have hg : MDifferentiableAt I I (S.levelProjection b₂) (Ψ'.stableSphereToLevel b hk ε u) := by
    refine (hreg₂.contMDiffAt_levelProjection ?_).mdifferentiableAt (by simp)
    rw [GradientSlabData.AdaptedChart.stableSphereToLevel, GradientSlabData.levelProjection, flow_mem_orbitsMeetingLevel_iff]
    exact ⟨0, by rw [S.cutoffFlow_zero]; exact (CriticalPointAboveLevel.stableChartMap_mem_levelSetFlowBelow hk h u).1⟩
  have key := mfderiv_comp u hg hf
  rw [hleft] at key
  have hinj := hψd u
  rw [key] at hinj
  intro v₁ v₂ hv
  refine hinj ?_
  change (mfderiv I I (S.levelProjection b₂) (Ψ'.stableSphereToLevel b hk ε u)) ((mfderiv (𝓡 l) I (Ψ'.stableSphereToLevel b hk ε) u) v₁) =
    (mfderiv I I (S.levelProjection b₂) (Ψ'.stableSphereToLevel b hk ε u)) ((mfderiv (𝓡 l) I (Ψ'.stableSphereToLevel b hk ε) u) v₂)
  rw [hv]

end CriticalPointAboveLevel

namespace IsolatedCriticalPair

variable (T : S.IsolatedCriticalPair p q b)
include T

lemma mem_orbitsMeetingLevel_of_tendsto_backward [SigmaCompactSpace M] {z : M} (hz : Tendsto (fun t => S.cutoffFlow t z) atBot (𝓝 p)) (hzp : z ≠ p) :
    z ∈ S.orbitsMeetingLevel b := by
  have hge : S.heightFunction p ≤ S.heightFunction z := by simpa using heightFunction_le_flow_of_tendsto_backward hz 0
  rcases hge.eq_or_lt with heq | hlt
  · exfalso
    have hconst : ∀ t ≤ 0, S.heightFunction (S.cutoffFlow t z) = S.heightFunction z := fun t ht =>
      le_antisymm (by simpa using S.monotone_heightFunction_flow z ht) (heq ▸ heightFunction_le_flow_of_tendsto_backward hz t)
    have hcrit : IsCriticalPoint I S.heightFunction z := by
      by_contra hreg
      have hsp := S.derivAlongCutoffField_pos (heq ▸ T.heightFunction_lowerCriticalPoint_mem_Ioo : S.heightFunction z ∈ _) hreg
      have := S.heightFunction_flow_lt_of_derivAlongCutoffField_pos hsp (show (-1 : ℝ) < 0 by norm_num)
      rw [hconst (-1) (by norm_num)] at this
      exact lt_irrefl _ this
    rcases T.eq_or_eq_of_isCriticalPoint z hcrit (heq ▸ T.heightFunction_lowerCriticalPoint_mem_Ioo) with h | h
    · exact hzp h
    · exact T.heightFunction_lowerCriticalPoint_ne_upper (heq.trans (congrArg S.heightFunction h))
  · rcases lt_or_ge (S.heightFunction z) b with hzb | hzb
    · exact T.mem_orbitsMeetingLevel_of_lower_lt_of_lt_level hlt hzb
    · have hlim : Tendsto (fun t => S.heightFunction (S.cutoffFlow t z)) atBot (𝓝 (S.heightFunction p)) := (S.contMDiff_heightFunction.continuous.tendsto p).comp hz
      obtain ⟨t₀, ht₀⟩ := (hlim.eventually (Iio_mem_nhds T.lower_lt_level)).exists
      have hcont : ContinuousOn (fun t => S.heightFunction (S.cutoffFlow t z)) (Icc (min t₀ 0) 0) :=
        (S.contMDiff_heightFunction.continuous.comp (S.continuous_flow_apply z)).continuousOn
      have ha : S.heightFunction (S.cutoffFlow (min t₀ 0) z) ≤ b := ((S.monotone_heightFunction_flow z) (min_le_left _ _)).trans ht₀.le
      have hb' : b ≤ S.heightFunction (S.cutoffFlow 0 z) := by rwa [S.cutoffFlow_zero]
      obtain ⟨s, -, hs⟩ := intermediate_value_Icc (min_le_right _ _) hcont ⟨ha, hb'⟩
      exact ⟨s, hs⟩

lemma mem_orbitsMeetingLevel_of_tendsto_atTop [SigmaCompactSpace M] {z : M} (hz : Tendsto (fun t => S.cutoffFlow t z) atTop (𝓝 q)) (hzq : z ≠ q) :
    z ∈ S.orbitsMeetingLevel b := by
  have hle : S.heightFunction z ≤ S.heightFunction q := by simpa using heightFunction_flow_le_of_tendsto_atTop hz 0
  rcases hle.eq_or_lt with heq | hlt
  · exfalso
    have hconst : ∀ t, 0 ≤ t → S.heightFunction (S.cutoffFlow t z) = S.heightFunction z := fun t ht =>
      le_antisymm (heq ▸ heightFunction_flow_le_of_tendsto_atTop hz t) (by simpa using S.monotone_heightFunction_flow z ht)
    have hcrit : IsCriticalPoint I S.heightFunction z := by
      by_contra hreg
      have hsp := S.derivAlongCutoffField_pos (heq ▸ T.heightFunction_upperCriticalPoint_mem_Ioo : S.heightFunction z ∈ _) hreg
      have := S.lt_heightFunction_flow_of_derivAlongCutoffField_pos hsp (show (0 : ℝ) < 1 by norm_num)
      rw [hconst 1 (by norm_num)] at this
      exact lt_irrefl _ this
    rcases T.eq_or_eq_of_isCriticalPoint z hcrit (heq ▸ T.heightFunction_upperCriticalPoint_mem_Ioo) with h | h
    · exact T.heightFunction_lowerCriticalPoint_ne_upper ((congrArg S.heightFunction h).symm.trans heq)
    · exact hzq h
  · rcases lt_or_ge b (S.heightFunction z) with hzb | hzb
    · exact T.mem_orbitsMeetingLevel_of_level_lt_of_lt_upper hzb hlt
    · have hlim : Tendsto (fun t => S.heightFunction (S.cutoffFlow t z)) atTop (𝓝 (S.heightFunction q)) := (S.contMDiff_heightFunction.continuous.tendsto q).comp hz
      obtain ⟨t₀, ht₀⟩ := (hlim.eventually (Ioi_mem_nhds T.level_lt_upper)).exists
      have hcont : ContinuousOn (fun t => S.heightFunction (S.cutoffFlow t z)) (Icc 0 (max t₀ 0)) :=
        (S.contMDiff_heightFunction.continuous.comp (S.continuous_flow_apply z)).continuousOn
      have ha : S.heightFunction (S.cutoffFlow 0 z) ≤ b := by rwa [S.cutoffFlow_zero]
      have hb' : b ≤ S.heightFunction (S.cutoffFlow (max t₀ 0) z) := ht₀.le.trans ((S.monotone_heightFunction_flow z) (le_max_left _ _))
      obtain ⟨s, -, hs⟩ := intermediate_value_Icc (le_max_right _ _) hcont ⟨ha, hb'⟩
      exact ⟨s, hs⟩

theorem criticalPointBelowLevel [SigmaCompactSpace M] : S.CriticalPointBelowLevel p b where
  isCriticalPoint := T.isCriticalPoint_lower
  value_mem_Ioo := T.lower_mem_innerWindow
  value_lt_level := T.lower_lt_level
  level_lt_upper_sub_margin := T.level_mem_Ioo.2
  not_isCriticalPoint_of_eq_level := T.regularInteriorLevel_level.not_isCriticalPoint
  mem_orbitsMeetingLevel_of_backward_limit _ hz hzp := T.mem_orbitsMeetingLevel_of_tendsto_backward hz hzp

theorem criticalPointAboveLevel [SigmaCompactSpace M] : S.CriticalPointAboveLevel q b where
  isCriticalPoint := T.isCriticalPoint_upper
  value_mem_Ioo := T.upper_mem_innerWindow
  level_lt_value := T.level_lt_upper
  lower_add_margin_lt_level := T.level_mem_Ioo.1
  not_isCriticalPoint_of_eq_level := T.regularInteriorLevel_level.not_isCriticalPoint
  mem_orbitsMeetingLevel_of_tendsto_atTop _ hz hzq := T.mem_orbitsMeetingLevel_of_tendsto_atTop hz hzq

variable {lam : ℕ} {R ε : ℝ}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
theorem IsAdmissibleRadiusBelow.toUnstableSphereRadii {Ψ : S.AdaptedChart p lam} (h : T.IsAdmissibleRadiusBelow Ψ R ε) : Ψ.UnstableSphereRadii b R ε where
  radius_pos := h.radius_pos
  radius_lt_chartRadius := h.radius_lt
  closedBall_subset_target := h.closedBall_subset_target
  value_add_sq_lt_level := h.value_add_sq_lt_level
  regularInteriorLevel_value_add_sq := (T.of_level (by nlinarith [h.radius_pos]) (h.value_add_sq_lt_level.trans T.level_lt_upper)).regularInteriorLevel_level

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
theorem IsAdmissibleRadiusAbove.toStableSphereRadii {Ψ' : S.AdaptedChart q lam} (h : T.IsAdmissibleRadiusAbove Ψ' R ε) : Ψ'.StableSphereRadii b R ε where
  radius_pos := h.radius_pos
  radius_lt_chartRadius := h.radius_lt
  closedBall_subset_target := h.closedBall_subset_target
  level_lt_value_sub_sq := h.level_lt_value_sub_sq
  regularInteriorLevel_value_sub_sq := (T.of_level (T.lower_lt_level.trans h.level_lt_value_sub_sq) (by nlinarith [h.radius_pos])).regularInteriorLevel_level

end IsolatedCriticalPair

section

lemma isCriticalPoint_of_omegaLimit {x y : M} (hx : x ∈ S.orbitsBelowLevel b) (hb : b < S.upper - S.margin) (hxw : S.lower + S.margin < S.heightFunction x)
    {ts : ℕ → ℝ} (hts : Tendsto ts atTop atTop) (hy : Tendsto (fun n => S.cutoffFlow (ts n) x) atTop (𝓝 y)) :
    S.heightFunction y = S.forwardLimit x ∧ IsCriticalPoint I S.heightFunction y := by
  have hFy : S.heightFunction y = S.forwardLimit x :=
    tendsto_nhds_unique ((S.contMDiff_heightFunction.continuous.tendsto y).comp hy) ((S.tendsto_heightFunction_flow_atTop x).comp hts)
  refine ⟨hFy, ?_⟩
  by_contra hreg
  have hhi : S.forwardLimit x ≤ b := S.forwardLimit_le_of_forall_le fun t => (hx t).le
  have hyw : S.heightFunction y ∈ Ioo (S.lower + S.margin) (S.upper - S.margin) := by
    rw [hFy]; exact ⟨hxw.trans_le (S.heightFunction_le_forwardLimit x), hhi.trans_lt hb⟩
  have hlt : S.forwardLimit x < S.heightFunction (S.cutoffFlow 1 y) := hFy ▸ S.lt_heightFunction_flow_of_derivAlongCutoffField_pos (S.derivAlongCutoffField_pos hyw hreg) one_pos
  have hev : ∀ᶠ n in atTop, S.forwardLimit x < S.heightFunction (S.cutoffFlow 1 (S.cutoffFlow (ts n) x)) :=
    ((S.contMDiff_heightFunction.continuous.comp (S.continuous_flow 1)).continuousAt.tendsto.comp hy).eventually (Ioi_mem_nhds hlt)
  obtain ⟨n, hn⟩ := hev.exists
  rw [← S.cutoffFlow_add] at hn
  exact absurd (S.heightFunction_flow_le_forwardLimit x _) (not_le.2 hn)

lemma isCriticalPoint_of_alphaLimit {x y : M} (hx : x ∈ S.orbitsAboveLevel b) (hb : S.lower + S.margin < b) (hxw : S.heightFunction x < S.upper - S.margin)
    {ts : ℕ → ℝ} (hts : Tendsto ts atTop atBot) (hy : Tendsto (fun n => S.cutoffFlow (ts n) x) atTop (𝓝 y)) :
    S.heightFunction y = S.backwardLimit x ∧ IsCriticalPoint I S.heightFunction y := by
  have hFy : S.heightFunction y = S.backwardLimit x :=
    tendsto_nhds_unique ((S.contMDiff_heightFunction.continuous.tendsto y).comp hy) ((S.tendsto_heightFunction_flow_backwardLimit x).comp hts)
  refine ⟨hFy, ?_⟩
  by_contra hreg
  have hlo : b ≤ S.backwardLimit x := S.le_backwardLimit_of_forall_le fun t => (hx t).le
  have hyw : S.heightFunction y ∈ Ioo (S.lower + S.margin) (S.upper - S.margin) := by
    rw [hFy]; exact ⟨hb.trans_le hlo, (S.backwardLimit_le_heightFunction x).trans_lt hxw⟩
  have hlt : S.heightFunction (S.cutoffFlow (-1) y) < S.backwardLimit x := hFy ▸ S.heightFunction_flow_lt_of_derivAlongCutoffField_pos (S.derivAlongCutoffField_pos hyw hreg) (by norm_num)
  have hev : ∀ᶠ n in atTop, S.heightFunction (S.cutoffFlow (-1) (S.cutoffFlow (ts n) x)) < S.backwardLimit x :=
    ((S.contMDiff_heightFunction.continuous.comp (S.continuous_flow (-1))).continuousAt.tendsto.comp hy).eventually (Iio_mem_nhds hlt)
  obtain ⟨n, hn⟩ := hev.exists
  rw [← S.cutoffFlow_add] at hn
  exact absurd (S.backwardLimit_le_heightFunction_flow x _) (not_le.2 hn)

lemma flow_mem_preimage_Icc {x : M} (hxw : S.heightFunction x ∈ Ioo (S.lower + S.margin) (S.upper - S.margin)) (t : ℝ) : S.cutoffFlow t x ∈ S.heightFunction ⁻¹' Icc S.lower S.upper :=
  ⟨by linarith [(S.heightFunction_flow_mem_window hxw t).1, S.margin_pos], by linarith [(S.heightFunction_flow_mem_window hxw t).2, S.margin_pos]⟩

theorem exists_tendsto_flow_atTop_of_mem_orbitsBelowLevel [SigmaCompactSpace M] {x : M} (hx : x ∈ S.orbitsBelowLevel b) (hb : b < S.upper - S.margin) (hxw : S.lower + S.margin < S.heightFunction x) :
    ∃ c, IsCriticalPoint I S.heightFunction c ∧ S.heightFunction c = S.forwardLimit x ∧ Tendsto (fun t => S.cutoffFlow t x) atTop (𝓝 c) := by
  letI := Manifold.metrizableSpace I M
  letI : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  have hxw' : S.heightFunction x ∈ Ioo (S.lower + S.margin) (S.upper - S.margin) := ⟨hxw, (hx 0).trans_le' (by rw [S.cutoffFlow_zero]) |>.trans hb⟩
  have hK : IsCompact (S.heightFunction ⁻¹' Icc S.lower S.upper) := S.isCompact_preimage_Icc
  obtain ⟨c, -, φ, hφ, hc⟩ := hK.tendsto_subseq (fun n : ℕ => S.flow_mem_preimage_Icc hxw' (n : ℝ))
  have hφ' : Tendsto (fun n => ((φ n : ℕ) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
  obtain ⟨hFc, hcrit⟩ := S.isCriticalPoint_of_omegaLimit hx hb hxw hφ' hc
  refine ⟨c, hcrit, hFc, ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (S.isGradientLike.eventually_not_isCriticalPoint_of_ne hcrit)
  by_contra hnot
  obtain ⟨V, hV, hfreq⟩ := not_tendsto_iff_exists_frequently_notMem.1 hnot
  obtain ⟨ρ, hρ, hρV⟩ := Metric.mem_nhds_iff.1 hV
  set ρ' := min ρ r / 2 with hρ'
  have hρ'pos : 0 < ρ' := by positivity
  have hρ'lt : ρ' < min ρ r := by rw [hρ']; linarith [lt_min hρ hr]
  have hcross : ∀ k : ℕ, ∃ t : ℝ, (k : ℝ) ≤ t ∧ dist (S.cutoffFlow t x) c = ρ' := by
    intro k
    have h1 : ∃ n, (k : ℝ) ≤ (φ n : ℝ) ∧ dist (S.cutoffFlow (φ n) x) c < ρ' := by
      have := (hφ'.eventually (eventually_ge_atTop (k : ℝ))).and (hc.eventually (Metric.ball_mem_nhds c hρ'pos))
      obtain ⟨n, hn1, hn2⟩ := this.exists
      exact ⟨n, hn1, hn2⟩
    obtain ⟨n, hn1, hn2⟩ := h1
    obtain ⟨t₂, hout, ht₂⟩ := (hfreq.and_eventually (eventually_ge_atTop ((φ n : ℕ) : ℝ))).exists
    have hd₂ : ρ' ≤ dist (S.cutoffFlow t₂ x) c := by
      by_contra hlt
      exact hout (hρV (Metric.mem_ball.2 (lt_of_lt_of_le (not_le.1 hlt) (hρ'lt.le.trans (min_le_left _ _)))))
    have hcont : ContinuousOn (fun t => dist (S.cutoffFlow t x) c) (Icc ((φ n : ℕ) : ℝ) t₂) :=
      ((S.continuous_flow_apply x).dist continuous_const).continuousOn
    obtain ⟨t, ht, hteq⟩ := intermediate_value_Icc ht₂ hcont ⟨hn2.le, hd₂⟩
    exact ⟨t, hn1.trans ht.1, hteq⟩
  choose r' hr'ge hr'eq using hcross
  obtain ⟨y, -, ψ, hψ, hy⟩ := hK.tendsto_subseq (fun k : ℕ => S.flow_mem_preimage_Icc hxw' (r' k))
  have hr'top : Tendsto (fun k => r' (ψ k)) atTop atTop :=
    tendsto_atTop_mono (fun k => hr'ge (ψ k)) (tendsto_natCast_atTop_atTop.comp hψ.tendsto_atTop)
  obtain ⟨-, hycrit⟩ := S.isCriticalPoint_of_omegaLimit hx hb hxw hr'top hy
  have hdy : dist y c = ρ' := by
    have h1 : Tendsto (fun k => dist (S.cutoffFlow (r' (ψ k)) x) c) atTop (𝓝 (dist y c)) := (continuous_id.dist continuous_const).continuousAt.tendsto.comp hy
    have h2 : Tendsto (fun k => dist (S.cutoffFlow (r' (ψ k)) x) c) atTop (𝓝 ρ') := by
      simp only [hr'eq]; exact tendsto_const_nhds
    exact tendsto_nhds_unique h1 h2
  have hyc : y ≠ c := by intro h; rw [h, dist_self] at hdy; exact hρ'pos.ne hdy
  have hyU := hball (Metric.mem_ball.2 (by rw [hdy]; exact hρ'lt.trans_le (min_le_right _ _)))
  exact hyU hyc hycrit

theorem exists_tendsto_backward_flow_of_mem_orbitsAboveLevel [SigmaCompactSpace M] {x : M} (hx : x ∈ S.orbitsAboveLevel b) (hb : S.lower + S.margin < b) (hxw : S.heightFunction x < S.upper - S.margin) :
    ∃ c, IsCriticalPoint I S.heightFunction c ∧ S.heightFunction c = S.backwardLimit x ∧ Tendsto (fun t => S.cutoffFlow t x) atBot (𝓝 c) := by
  letI := Manifold.metrizableSpace I M
  letI : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  have hxw' : S.heightFunction x ∈ Ioo (S.lower + S.margin) (S.upper - S.margin) := ⟨hb.trans ((hx 0).trans_le (by rw [S.cutoffFlow_zero])), hxw⟩
  have hK : IsCompact (S.heightFunction ⁻¹' Icc S.lower S.upper) := S.isCompact_preimage_Icc
  obtain ⟨c, -, φ, hφ, hc⟩ := hK.tendsto_subseq (fun n : ℕ => S.flow_mem_preimage_Icc hxw' (-(n : ℝ)))
  have hφ' : Tendsto (fun n => -((φ n : ℕ) : ℝ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
  obtain ⟨hFc, hcrit⟩ := S.isCriticalPoint_of_alphaLimit hx hb hxw hφ' hc
  refine ⟨c, hcrit, hFc, ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (S.isGradientLike.eventually_not_isCriticalPoint_of_ne hcrit)
  by_contra hnot
  obtain ⟨V, hV, hfreq⟩ := not_tendsto_iff_exists_frequently_notMem.1 hnot
  obtain ⟨ρ, hρ, hρV⟩ := Metric.mem_nhds_iff.1 hV
  set ρ' := min ρ r / 2 with hρ'
  have hρ'pos : 0 < ρ' := by positivity
  have hρ'lt : ρ' < min ρ r := by rw [hρ']; linarith [lt_min hρ hr]
  have hcross : ∀ k : ℕ, ∃ t : ℝ, t ≤ -(k : ℝ) ∧ dist (S.cutoffFlow t x) c = ρ' := by
    intro k
    have h1 : ∃ n, -((φ n : ℕ) : ℝ) ≤ -(k : ℝ) ∧ dist (S.cutoffFlow (-(φ n : ℕ)) x) c < ρ' := by
      have := (hφ'.eventually (eventually_le_atBot (-(k : ℝ)))).and (hc.eventually (Metric.ball_mem_nhds c hρ'pos))
      obtain ⟨n, hn1, hn2⟩ := this.exists
      exact ⟨n, hn1, hn2⟩
    obtain ⟨n, hn1, hn2⟩ := h1
    obtain ⟨t₂, hout, ht₂⟩ := (hfreq.and_eventually (eventually_le_atBot (-((φ n : ℕ) : ℝ)))).exists
    have hd₂ : ρ' ≤ dist (S.cutoffFlow t₂ x) c := by
      by_contra hlt
      exact hout (hρV (Metric.mem_ball.2 (lt_of_lt_of_le (not_le.1 hlt) (hρ'lt.le.trans (min_le_left _ _)))))
    have hcont : ContinuousOn (fun t => dist (S.cutoffFlow t x) c) (Icc t₂ (-((φ n : ℕ) : ℝ))) :=
      ((S.continuous_flow_apply x).dist continuous_const).continuousOn
    obtain ⟨t, ht, hteq⟩ := intermediate_value_Icc' ht₂ hcont ⟨hn2.le, hd₂⟩
    exact ⟨t, ht.2.trans hn1, hteq⟩
  choose r' hr'le hr'eq using hcross
  obtain ⟨y, -, ψ, hψ, hy⟩ := hK.tendsto_subseq (fun k : ℕ => S.flow_mem_preimage_Icc hxw' (r' k))
  have hr'lim : Tendsto (fun k => r' (ψ k)) atTop atBot :=
    tendsto_atBot_mono (fun k => hr'le (ψ k))
      (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.comp hψ.tendsto_atTop))
  obtain ⟨-, hycrit⟩ := S.isCriticalPoint_of_alphaLimit hx hb hxw hr'lim hy
  have hdy : dist y c = ρ' := by
    have h1 : Tendsto (fun k => dist (S.cutoffFlow (r' (ψ k)) x) c) atTop (𝓝 (dist y c)) := (continuous_id.dist continuous_const).continuousAt.tendsto.comp hy
    have h2 : Tendsto (fun k => dist (S.cutoffFlow (r' (ψ k)) x) c) atTop (𝓝 ρ') := by
      simp only [hr'eq]; exact tendsto_const_nhds
    exact tendsto_nhds_unique h1 h2
  have hyc : y ≠ c := by intro h; rw [h, dist_self] at hdy; exact hρ'pos.ne hdy
  have hyU := hball (Metric.mem_ball.2 (by rw [hdy]; exact hρ'lt.trans_le (min_le_right _ _)))
  exact hyU hyc hycrit

end

section

lemma mem_orbitsMeetingLevel_of_tendsto_backward_of_le {z : M} (hz : Tendsto (fun t => S.cutoffFlow t z) atBot (𝓝 p)) (hpb : S.heightFunction p < b)
    (hbz : b ≤ S.heightFunction z) : z ∈ S.orbitsMeetingLevel b := by
  have hlim : Tendsto (fun t => S.heightFunction (S.cutoffFlow t z)) atBot (𝓝 (S.heightFunction p)) := (S.contMDiff_heightFunction.continuous.tendsto p).comp hz
  obtain ⟨t₀, ht₀⟩ := (hlim.eventually (Iio_mem_nhds hpb)).exists
  have hcont : ContinuousOn (fun t => S.heightFunction (S.cutoffFlow t z)) (Icc (min t₀ 0) 0) :=
    (S.contMDiff_heightFunction.continuous.comp (S.continuous_flow_apply z)).continuousOn
  have ha : S.heightFunction (S.cutoffFlow (min t₀ 0) z) ≤ b := ((S.monotone_heightFunction_flow z) (min_le_left _ _)).trans ht₀.le
  have hb' : b ≤ S.heightFunction (S.cutoffFlow 0 z) := by rwa [S.cutoffFlow_zero]
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc (min_le_right _ _) hcont ⟨ha, hb'⟩
  exact ⟨s, hs⟩

lemma mem_orbitsMeetingLevel_of_tendsto_atTop_of_le {z : M} (hz : Tendsto (fun t => S.cutoffFlow t z) atTop (𝓝 q)) (hbq : b < S.heightFunction q)
    (hzb : S.heightFunction z ≤ b) : z ∈ S.orbitsMeetingLevel b := by
  have hlim : Tendsto (fun t => S.heightFunction (S.cutoffFlow t z)) atTop (𝓝 (S.heightFunction q)) := (S.contMDiff_heightFunction.continuous.tendsto q).comp hz
  obtain ⟨t₀, ht₀⟩ := (hlim.eventually (Ioi_mem_nhds hbq)).exists
  have hcont : ContinuousOn (fun t => S.heightFunction (S.cutoffFlow t z)) (Icc 0 (max t₀ 0)) :=
    (S.contMDiff_heightFunction.continuous.comp (S.continuous_flow_apply z)).continuousOn
  have ha : S.heightFunction (S.cutoffFlow 0 z) ≤ b := by rwa [S.cutoffFlow_zero]
  have hb' : b ≤ S.heightFunction (S.cutoffFlow (max t₀ 0) z) := ht₀.le.trans ((S.monotone_heightFunction_flow z) (le_max_left _ _))
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc (le_max_right _ _) hcont ⟨ha, hb'⟩
  exact ⟨s, hs⟩

lemma heightFunction_lt_of_tendsto_backward_flow (hp : S.heightFunction p ∈ Ioo (S.lower + S.margin) (S.upper - S.margin)) {z : M}
    (hz : Tendsto (fun t => S.cutoffFlow t z) atBot (𝓝 p)) (hzp : z ≠ p) : S.heightFunction p < S.heightFunction z := by
  have hge : S.heightFunction p ≤ S.heightFunction z := by simpa using heightFunction_le_flow_of_tendsto_backward hz 0
  rcases hge.eq_or_lt with heq | hlt
  · exfalso
    have hcrit : ¬ IsCriticalPoint I S.heightFunction z := by
      intro hc
      have : Tendsto (fun _ : ℝ => z) atBot (𝓝 p) := hz.congr fun t => S.flow_eq_self_of_isCriticalPoint hc t
      exact hzp (tendsto_nhds_unique this tendsto_const_nhds).symm
    have hsp := S.derivAlongCutoffField_pos (heq ▸ hp : S.heightFunction z ∈ _) hcrit
    have h1 := S.heightFunction_flow_lt_of_derivAlongCutoffField_pos hsp (show (-1 : ℝ) < 0 by norm_num)
    have h2 := heightFunction_le_flow_of_tendsto_backward hz (-1)
    rw [heq] at h2
    exact absurd h1 (not_lt.2 h2)
  · exact hlt

lemma lt_heightFunction_of_tendsto_flow_atTop (hq : S.heightFunction q ∈ Ioo (S.lower + S.margin) (S.upper - S.margin)) {z : M}
    (hz : Tendsto (fun t => S.cutoffFlow t z) atTop (𝓝 q)) (hzq : z ≠ q) : S.heightFunction z < S.heightFunction q := by
  have hle : S.heightFunction z ≤ S.heightFunction q := by simpa using heightFunction_flow_le_of_tendsto_atTop hz 0
  rcases hle.eq_or_lt with heq | hlt
  · exfalso
    have hcrit : ¬ IsCriticalPoint I S.heightFunction z := by
      intro hc
      have : Tendsto (fun _ : ℝ => z) atTop (𝓝 q) := hz.congr fun t => S.flow_eq_self_of_isCriticalPoint hc t
      exact hzq (tendsto_nhds_unique this tendsto_const_nhds).symm
    have hsp := S.derivAlongCutoffField_pos (heq ▸ hq : S.heightFunction z ∈ _) hcrit
    have h1 := S.lt_heightFunction_flow_of_derivAlongCutoffField_pos hsp (show (0 : ℝ) < 1 by norm_num)
    have h2 := heightFunction_flow_le_of_tendsto_atTop hz 1
    rw [heq] at h1
    exact absurd h1 (not_lt.2 h2)
  · exact hlt

theorem CriticalPointBelowLevel.of_noConnectingTrajectory [SigmaCompactSpace M] (hp : IsCriticalPoint I S.heightFunction p) (hpm : S.heightFunction p ∈ Ioo (S.lower + 2 * S.margin) (S.upper - 2 * S.margin))
    (hpb : S.heightFunction p < b) (hb : b ≤ S.upper - 2 * S.margin) (hreg : ∀ z, S.heightFunction z = b → ¬ IsCriticalPoint I S.heightFunction z)
    (hno : ∀ c, IsCriticalPoint I S.heightFunction c → S.heightFunction c ∈ Ioo (S.heightFunction p) b → NoConnectingTrajectory S.vectorField p c) : S.CriticalPointBelowLevel p b where
  isCriticalPoint := hp
  value_mem_Ioo := hpm
  value_lt_level := hpb
  level_lt_upper_sub_margin := by linarith [S.margin_pos]
  not_isCriticalPoint_of_eq_level := hreg
  mem_orbitsMeetingLevel_of_backward_limit z hz hzp := by
    have hp' : S.heightFunction p ∈ Ioo (S.lower + S.margin) (S.upper - S.margin) := ⟨by linarith [hpm.1, S.margin_pos], by linarith [hpm.2, S.margin_pos]⟩
    have hFz : S.heightFunction p < S.heightFunction z := heightFunction_lt_of_tendsto_backward_flow hp' hz hzp
    rcases le_or_gt b (S.heightFunction z) with hbz | hzb
    · exact mem_orbitsMeetingLevel_of_tendsto_backward_of_le hz hpb hbz
    by_contra hSat
    have hBelow : z ∈ S.orbitsBelowLevel b := by
      intro t
      by_contra hge
      rcases (not_lt.1 hge).eq_or_lt with he | hgt
      · exact hSat ⟨t, he.symm⟩
      · have h0 : S.heightFunction (S.cutoffFlow 0 z) < b := by rwa [S.cutoffFlow_zero]
        rcases le_or_gt 0 t with ht | ht
        · have hcont : ContinuousOn (fun s => S.heightFunction (S.cutoffFlow s z)) (Icc 0 t) :=
            (S.contMDiff_heightFunction.continuous.comp (S.continuous_flow_apply z)).continuousOn
          obtain ⟨s, -, hs⟩ := intermediate_value_Icc ht hcont ⟨h0.le, hgt.le⟩
          exact hSat ⟨s, hs⟩
        · have := (S.monotone_heightFunction_flow z) ht.le
          exact absurd (hgt.trans_le (this.trans_lt h0).le) (lt_irrefl _)
    obtain ⟨c, hc, hFc, hconv⟩ := S.exists_tendsto_flow_atTop_of_mem_orbitsBelowLevel hBelow (by linarith [S.margin_pos]) (hp'.1.trans hFz)
    have hFc1 : S.heightFunction p < S.heightFunction c := hFz.trans_le (hFc ▸ S.heightFunction_le_forwardLimit z)
    have hFc2 : S.heightFunction c ≤ b := hFc ▸ S.forwardLimit_le_of_forall_le fun t => (hBelow t).le
    have hFc3 : S.heightFunction c < b := lt_of_le_of_ne hFc2 fun h => hreg c h hc
    refine hno c hc ⟨hFc1, hFc3⟩ ⟨fun t => S.cutoffFlow t z, fun t => ?_, hz, hconv⟩
    have h := S.isMIntegralCurve_cutoffFlow z t
    have hcut : S.cutoff (S.heightFunction (S.cutoffFlow t z)) = 1 :=
      S.cutoff_eq_one ⟨hpm.1.le.trans (heightFunction_le_flow_of_tendsto_backward hz t), ((hBelow t).le.trans hb)⟩
    have hY : S.cutoffField (S.cutoffFlow t z) = S.vectorField (S.cutoffFlow t z) := by rw [S.cutoffField_apply, hcut, one_smul]
    rwa [hY] at h

theorem CriticalPointAboveLevel.of_noConnectingTrajectory [SigmaCompactSpace M] (hq : IsCriticalPoint I S.heightFunction q) (hqm : S.heightFunction q ∈ Ioo (S.lower + 2 * S.margin) (S.upper - 2 * S.margin))
    (hbq : b < S.heightFunction q) (hb : S.lower + 2 * S.margin ≤ b) (hreg : ∀ z, S.heightFunction z = b → ¬ IsCriticalPoint I S.heightFunction z)
    (hno : ∀ c, IsCriticalPoint I S.heightFunction c → S.heightFunction c ∈ Ioo b (S.heightFunction q) → NoConnectingTrajectory S.vectorField c q) : S.CriticalPointAboveLevel q b where
  isCriticalPoint := hq
  value_mem_Ioo := hqm
  level_lt_value := hbq
  lower_add_margin_lt_level := by linarith [S.margin_pos]
  not_isCriticalPoint_of_eq_level := hreg
  mem_orbitsMeetingLevel_of_tendsto_atTop z hz hzq := by
    have hq' : S.heightFunction q ∈ Ioo (S.lower + S.margin) (S.upper - S.margin) := ⟨by linarith [hqm.1, S.margin_pos], by linarith [hqm.2, S.margin_pos]⟩
    have hFz : S.heightFunction z < S.heightFunction q := lt_heightFunction_of_tendsto_flow_atTop hq' hz hzq
    rcases le_or_gt (S.heightFunction z) b with hzb | hbz
    · exact mem_orbitsMeetingLevel_of_tendsto_atTop_of_le hz hbq hzb
    by_contra hSat
    have hAbove : z ∈ S.orbitsAboveLevel b := by
      intro t
      by_contra hge
      rcases (not_lt.1 hge).eq_or_lt with he | hlt
      · exact hSat ⟨t, he⟩
      · have h0 : b < S.heightFunction (S.cutoffFlow 0 z) := by rwa [S.cutoffFlow_zero]
        rcases le_or_gt t 0 with ht | ht
        · have hcont : ContinuousOn (fun s => S.heightFunction (S.cutoffFlow s z)) (Icc t 0) :=
            (S.contMDiff_heightFunction.continuous.comp (S.continuous_flow_apply z)).continuousOn
          obtain ⟨s, -, hs⟩ := intermediate_value_Icc ht hcont ⟨hlt.le, h0.le⟩
          exact hSat ⟨s, hs⟩
        · have := (S.monotone_heightFunction_flow z) ht.le
          exact absurd (h0.trans_le (this.trans hlt.le)) (lt_irrefl _)
    obtain ⟨c, hc, hFc, hconv⟩ := S.exists_tendsto_backward_flow_of_mem_orbitsAboveLevel hAbove (by linarith [S.margin_pos]) (hFz.trans hq'.2)
    have hFc1 : S.heightFunction c < S.heightFunction q := (hFc ▸ S.backwardLimit_le_heightFunction z).trans_lt hFz
    have hFc2 : b ≤ S.heightFunction c := hFc ▸ S.le_backwardLimit_of_forall_le fun t => (hAbove t).le
    have hFc3 : b < S.heightFunction c := lt_of_le_of_ne hFc2 fun h => hreg c h.symm hc
    refine hno c hc ⟨hFc3, hFc1⟩ ⟨fun t => S.cutoffFlow t z, fun t => ?_, hconv, hz⟩
    have h := S.isMIntegralCurve_cutoffFlow z t
    have hcut : S.cutoff (S.heightFunction (S.cutoffFlow t z)) = 1 :=
      S.cutoff_eq_one ⟨hb.trans (hAbove t).le, (heightFunction_flow_le_of_tendsto_atTop hz t).trans hqm.2.le⟩
    have hY : S.cutoffField (S.cutoffFlow t z) = S.vectorField (S.cutoffFlow t z) := by rw [S.cutoffField_apply, hcut, one_smul]
    rwa [hY] at h

end

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
lemma RegularInteriorLevel.of_forall_heightFunction_ne {c : ℝ} (hc : c ∈ Ioo (S.lower + S.margin) (S.upper - S.margin))
    (h : ∀ z, IsCriticalPoint I S.heightFunction z → S.heightFunction z ≠ c) : S.RegularInteriorLevel c where
  level_mem_Ioo := hc
  not_isCriticalPoint z hz hcrit := h z hcrit hz

end GradientSlabData

end

section

open ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.RegularValuePreimage

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M]
  [IsManifold (𝓡 (n + 1)) ∞ M] [T2Space M]

namespace GradientSlabData

variable {S : GradientSlabData (𝓡 (n + 1)) M} {b : ℝ}

namespace CriticalPointBelowLevel

variable {p : M} (C : S.CriticalPointBelowLevel p b) {lam m : ℕ} {Ψ : S.AdaptedChart p lam} {R ε : ℝ}
include C

def unstableSphere (C : S.CriticalPointBelowLevel p b) (Ψ : S.AdaptedChart p lam)
    (hk : lam + (m + 1) = Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) (h : Ψ.UnstableSphereRadii b R ε)
    (u : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) : ↥(S.heightFunction ⁻¹' {b}) :=
  ⟨Ψ.unstableSphereToLevel b hk ε u, C.heightFunction_unstableSphereToLevel hk h u⟩

variable [IsRegularValue n S.heightFunction b] (hk : lam + (m + 1) = Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))
  (h : Ψ.UnstableSphereRadii b R ε)

omit [IsRegularValue n S.heightFunction b] in
@[simp] lemma unstableSphere_coe (u : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    ((C.unstableSphere Ψ hk h u : ↥(S.heightFunction ⁻¹' {b})) : M) = Ψ.unstableSphereToLevel b hk ε u := rfl

theorem contMDiff_unstableSphere : ContMDiff (𝓡 m) (𝓡 n) ∞ (C.unstableSphere Ψ hk h) :=
  (C.contMDiff_unstableSphereToLevel hk h).codRestrict_preimage _

omit [IsRegularValue n S.heightFunction b] in
theorem unstableSphere_injective : Injective (C.unstableSphere Ψ hk h) :=
  fun _ _ huv => CriticalPointBelowLevel.unstableSphereToLevel_injective hk h (congrArg Subtype.val huv)

theorem mfderiv_unstableSphere_injective (u : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    Injective (mfderiv (𝓡 m) (𝓡 n) (C.unstableSphere Ψ hk h) u) := by
  have h1 : MDifferentiableAt (𝓡 m) (𝓡 n) (C.unstableSphere Ψ hk h) u :=
    (C.contMDiff_unstableSphere hk h u).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt (𝓡 n) (𝓡 (n + 1)) (Subtype.val : ↥(S.heightFunction ⁻¹' {b}) → M) (C.unstableSphere Ψ hk h u) :=
    (RegularValuePreimage.contMDiff_levelSet_inclusion _).mdifferentiableAt (by simp)
  have key := mfderiv_comp u h2 h1
  have hinj := C.mfderiv_unstableSphereToLevel_injective hk h u
  rw [show Ψ.unstableSphereToLevel b hk ε = Subtype.val ∘ C.unstableSphere Ψ hk h from rfl, key] at hinj
  intro v₁ v₂ hv
  refine hinj ?_
  change (mfderiv (𝓡 n) (𝓡 (n + 1)) Subtype.val (C.unstableSphere Ψ hk h u)) ((mfderiv (𝓡 m) (𝓡 n) (C.unstableSphere Ψ hk h) u) v₁) =
    (mfderiv (𝓡 n) (𝓡 (n + 1)) Subtype.val (C.unstableSphere Ψ hk h u)) ((mfderiv (𝓡 m) (𝓡 n) (C.unstableSphere Ψ hk h) u) v₂)
  rw [hv]

omit [IsRegularValue n S.heightFunction b] in
theorem image_range_unstableSphere [SigmaCompactSpace M] :
    Subtype.val '' range (C.unstableSphere Ψ hk h) = S.unstableSetInLevel p b := by
  rw [← range_comp]; exact C.range_unstableSphereToLevel hk h

omit [IsRegularValue n S.heightFunction b] in
theorem range_unstableSphere [SigmaCompactSpace M] :
    range (C.unstableSphere Ψ hk h) = Subtype.val ⁻¹' S.unstableSetInLevel p b := by
  rw [← C.image_range_unstableSphere hk h, Subtype.val_injective.preimage_image]

end CriticalPointBelowLevel

namespace CriticalPointAboveLevel

variable {q : M} (A : S.CriticalPointAboveLevel q b) {l k : ℕ} {Ψ' : S.AdaptedChart q (l + 1)} {R ε : ℝ}
include A

def stableSphere (A : S.CriticalPointAboveLevel q b) (Ψ' : S.AdaptedChart q (l + 1))
    (hk' : (l + 1) + k = Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) (h' : Ψ'.StableSphereRadii b R ε)
    (u : sphere (0 : EuclideanSpace ℝ (Fin (l + 1))) 1) : ↥(S.heightFunction ⁻¹' {b}) :=
  ⟨Ψ'.stableSphereToLevel b hk' ε u, A.heightFunction_stableSphereToLevel hk' h' u⟩

variable [IsRegularValue n S.heightFunction b] (hk' : (l + 1) + k = Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))
  (h' : Ψ'.StableSphereRadii b R ε)

omit [IsRegularValue n S.heightFunction b] in
@[simp] lemma coe_stableSphere (u : sphere (0 : EuclideanSpace ℝ (Fin (l + 1))) 1) :
    ((A.stableSphere Ψ' hk' h' u : ↥(S.heightFunction ⁻¹' {b})) : M) = Ψ'.stableSphereToLevel b hk' ε u := rfl

theorem contMDiff_stableSphere : ContMDiff (𝓡 l) (𝓡 n) ∞ (A.stableSphere Ψ' hk' h') :=
  (A.contMDiff_stableSphereToLevel hk' h').codRestrict_preimage _

omit [IsRegularValue n S.heightFunction b] in
theorem stableSphere_injective : Injective (A.stableSphere Ψ' hk' h') :=
  fun _ _ huv => CriticalPointAboveLevel.stableSphereToLevel_injective hk' h' (congrArg Subtype.val huv)

theorem mfderiv_stableSphere_injective (u : sphere (0 : EuclideanSpace ℝ (Fin (l + 1))) 1) :
    Injective (mfderiv (𝓡 l) (𝓡 n) (A.stableSphere Ψ' hk' h') u) := by
  have h1 : MDifferentiableAt (𝓡 l) (𝓡 n) (A.stableSphere Ψ' hk' h') u :=
    (A.contMDiff_stableSphere hk' h' u).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt (𝓡 n) (𝓡 (n + 1)) (Subtype.val : ↥(S.heightFunction ⁻¹' {b}) → M) (A.stableSphere Ψ' hk' h' u) :=
    (RegularValuePreimage.contMDiff_levelSet_inclusion _).mdifferentiableAt (by simp)
  have key := mfderiv_comp u h2 h1
  have hinj := A.mfderiv_stableSphereToLevel_injective hk' h' u
  rw [show Ψ'.stableSphereToLevel b hk' ε = Subtype.val ∘ A.stableSphere Ψ' hk' h' from rfl, key] at hinj
  intro v₁ v₂ hv
  refine hinj ?_
  change (mfderiv (𝓡 n) (𝓡 (n + 1)) Subtype.val (A.stableSphere Ψ' hk' h' u)) ((mfderiv (𝓡 l) (𝓡 n) (A.stableSphere Ψ' hk' h') u) v₁) =
    (mfderiv (𝓡 n) (𝓡 (n + 1)) Subtype.val (A.stableSphere Ψ' hk' h' u)) ((mfderiv (𝓡 l) (𝓡 n) (A.stableSphere Ψ' hk' h') u) v₂)
  rw [hv]

theorem isSmoothEmbedding_stableSphere :
    Manifold.IsSmoothEmbedding (𝓡 l) (𝓡 n) ∞ (A.stableSphere Ψ' hk' h') :=
  ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.isSmoothEmbedding_of_injective_mfderiv_of_compactSpace (by simp)
    (A.contMDiff_stableSphere hk' h') (A.mfderiv_stableSphere_injective hk' h') (A.stableSphere_injective hk' h')

omit [IsRegularValue n S.heightFunction b] in
theorem image_range_stableSphere [SigmaCompactSpace M] :
    Subtype.val '' range (A.stableSphere Ψ' hk' h') = S.stableSetInLevel q b := by
  rw [← range_comp]; exact A.range_stableSphereToLevel hk' h'

omit [IsRegularValue n S.heightFunction b] in
theorem range_stableSphere [SigmaCompactSpace M] :
    range (A.stableSphere Ψ' hk' h') = Subtype.val ⁻¹' S.stableSetInLevel q b := by
  rw [← A.image_range_stableSphere hk' h', Subtype.val_injective.preimage_image]

end CriticalPointAboveLevel

namespace IsolatedCriticalPair

variable {p q : M} (T : S.IsolatedCriticalPair p q b)

theorem unstableSphere_eq_criticalPointBelowLevel_unstableSphere [SigmaCompactSpace M] {lam m : ℕ} (Ψ : S.AdaptedChart p lam)
    (hk : lam + (m + 1) = Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) {R ε : ℝ} (h : T.IsAdmissibleRadiusBelow Ψ R ε) :
    T.unstableSphere Ψ hk h = T.criticalPointBelowLevel.unstableSphere Ψ hk h.toUnstableSphereRadii := rfl

theorem stableSphere_eq_criticalPointAboveLevel_stableSphere [SigmaCompactSpace M] {l k : ℕ} (Ψ' : S.AdaptedChart q (l + 1))
    (hk' : (l + 1) + k = Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) {R ε : ℝ} (h' : T.IsAdmissibleRadiusAbove Ψ' R ε) :
    T.stableSphere Ψ' hk' h' = T.criticalPointAboveLevel.stableSphere Ψ' hk' h'.toStableSphereRadii := rfl

end IsolatedCriticalPair

end GradientSlabData

end

end ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement
