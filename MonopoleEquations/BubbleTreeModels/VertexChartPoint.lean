import MonopoleEquations.BubbleTreeModels.JointDistBoundCoordinateFields
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion NNReal ENNReal
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.CoordinateDistControl
open MonopoleEquations.MomentDistControlledDependence

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜} {𝒟 : DeformationPath B} {p : ThickeningChoice 𝒜 r s V} {F : DistControlledTreeFamilyData B p} {ε₀ : ℝ}

def DistControlledTreeFamilyData.vertexChartPoint (F : DistControlledTreeFamilyData B p) (x : StandardInnerSpace F.paramDim) (v : Fin F.numVertices) : RealFourSpace := 𝒜.chart (F.chart v) (F.basePoint x v)

theorem exists_norm_vertexChartPoint_sub_le_mul_dist (hH : F.Hypotheses 𝒟 ε₀) : ∃ L, 0 ≤ L ∧ ∀ v, ∀ x ∈ F.domain, ∀ x' ∈ F.domain,
    ‖F.vertexChartPoint x v - F.vertexChartPoint x' v‖ ≤ L * dist x x' := by
  obtain ⟨L, hL0, hL⟩ := exists_abs_time_sub_le_mul_dist hH
  refine ⟨L, hL0, fun v => ?_⟩
  induction v using WellFoundedLT.induction with
  | ind v ih =>
  intro x hx x' hx'
  cases hp : F.parent v with
  | none =>
    have e1 : F.vertexChartPoint x v = F.attachPoint x v := ((hH.tree_isAdmissible x hx).basePoint_mem_chart_source v).2 hp |>.symm
    have e2 : F.vertexChartPoint x' v = F.attachPoint x' v := ((hH.tree_isAdmissible x' hx').basePoint_mem_chart_source v).2 hp |>.symm
    rw [e1, e2]; exact (hL x hx x' hx').2 v
  | some u =>
    obtain ⟨hu, h1, h2, -⟩ := (hH.tree_isAdmissible x hx).parent_lt_and_basePoint_eq v u hp
    obtain ⟨-, h1', -, -⟩ := (hH.tree_isAdmissible x' hx').parent_lt_and_basePoint_eq v u hp
    have e1 : F.vertexChartPoint x v = F.vertexChartPoint x u := by
      unfold DistControlledTreeFamilyData.vertexChartPoint; rw [show F.chart v = F.chart u from h2]; exact congrArg _ h1
    have e2 : F.vertexChartPoint x' v = F.vertexChartPoint x' u := by
      unfold DistControlledTreeFamilyData.vertexChartPoint; rw [show F.chart v = F.chart u from h2]; exact congrArg _ h1'
    rw [e1, e2]; exact ih u hu x hx x' hx'

theorem basePoint_eq_chart_symm_vertexChartPoint (hH : F.Hypotheses 𝒟 ε₀) {x : StandardInnerSpace F.paramDim} (hx : x ∈ F.domain) (v : Fin F.numVertices) :
    F.basePoint x v = (𝒜.chart (F.chart v)).symm (F.vertexChartPoint x v) :=
  ((𝒜.chart (F.chart v)).left_inv ((hH.tree_isAdmissible x hx).basePoint_mem_chart_source v).1).symm

theorem vertexChartPoint_mem_chartTarget (hH : F.Hypotheses 𝒟 ε₀) {x : StandardInnerSpace F.paramDim} (hx : x ∈ F.domain) (v : Fin F.numVertices) :
    F.vertexChartPoint x v ∈ 𝒜.chartTarget (F.chart v) := (𝒜.chart (F.chart v)).map_source ((hH.tree_isAdmissible x hx).basePoint_mem_chart_source v).1

def IsVertexInCutoffSupport (F : DistControlledTreeFamilyData B p) (C : ChartCutoffs 𝒜) (x : StandardInnerSpace F.paramDim) (a : Fin 𝒜.numCharts) (v : Fin F.numVertices) : Prop :=
  F.basePoint x v ∈ (𝒜.chart a).source ∧ C.innerCutoff a (𝒜.chart a (F.basePoint x v)) ≠ 0

theorem vertexChartPoint_mem_overlap_of_isVertexInCutoffSupport (hH : F.Hypotheses 𝒟 ε₀) {C : ChartCutoffs 𝒜} {x : StandardInnerSpace F.paramDim} (hx : x ∈ F.domain) {a : Fin 𝒜.numCharts} {v : Fin F.numVertices}
    (h : IsVertexInCutoffSupport F C x a v) : F.vertexChartPoint x v ∈ 𝒜.overlap (F.chart v) a :=
  ⟨vertexChartPoint_mem_chartTarget hH hx v, mem_preimage.2 (by rw [← basePoint_eq_chart_symm_vertexChartPoint hH hx v]; exact h.1)⟩

theorem liftedTransition_vertexChartPoint_mem_unitary (hH : F.Hypotheses 𝒟 ε₀) {C : ChartCutoffs 𝒜} {x : StandardInnerSpace F.paramDim} (hx : x ∈ F.domain) {a : Fin 𝒜.numCharts} {v : Fin F.numVertices}
    (h : IsVertexInCutoffSupport F C x a v) : F.bundleClass.1.liftedTransition (F.chart v) a (F.vertexChartPoint x v) ∈ unitary (SpinGaugeMonoid r s) :=
  F.bundleClass.1.liftedTransition_mem_unitary _ _ _ (vertexChartPoint_mem_overlap_of_isVertexInCutoffSupport hH hx h)

variable [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X]

theorem exists_mem_nhdsWithin_norm_liftedTransition_sub_le [Fact AtlasPropertiesHold] (hH : F.Hypotheses 𝒟 ε₀) (C : ChartCutoffs 𝒜) {x₀ : StandardInnerSpace F.paramDim} (hx₀ : x₀ ∈ F.domain) (a : Fin 𝒜.numCharts)
    (v : Fin F.numVertices) : ∃ U ∈ 𝓝[F.domain] x₀, ∃ L, ∀ x ∈ U, ∀ x' ∈ U, IsVertexInCutoffSupport F C x a v → IsVertexInCutoffSupport F C x' a v →
      ‖F.bundleClass.1.liftedTransition (F.chart v) a (F.vertexChartPoint x v) - F.bundleClass.1.liftedTransition (F.chart v) a (F.vertexChartPoint x' v)‖ ≤ L * dist x x' ∧
      ‖𝒜.chart a (F.basePoint x v) - 𝒜.chart a (F.basePoint x' v)‖ ≤ L * dist x x' := by
  have hA : 𝒜.IsAdmissible := (Fact.out (p := AtlasPropertiesHold)) 𝒜
  obtain ⟨Lp, hLp0, hLp⟩ := exists_norm_vertexChartPoint_sub_le_mul_dist hH
  set KX := (𝒜.chart a).symm '' tsupport (C.innerCutoff a)
  have hKXc : IsCompact KX := (BubbleTreeContinuity.isCompact_tsupport_innerCutoff C a).image_of_continuousOn
    ((𝒜.chart a).continuousOn_symm.mono fun y hy => (C.hasCompactSupport_outerCutoff a).2 (BubbleTreeContinuity.tsupport_innerCutoff_subset_outerCutoff C a hy))
  have hcont : ContinuousWithinAt (fun x => (𝒜.chart (F.chart v)).symm (F.vertexChartPoint x v)) F.domain x₀ := by
    have h1 : ContinuousWithinAt (fun x => F.vertexChartPoint x v) F.domain x₀ := by
      refine Metric.continuousWithinAt_iff.2 fun ε hε => ⟨ε / (Lp + 1), by positivity, fun {x} hx hd => ?_⟩
      rw [dist_eq_norm]
      calc ‖F.vertexChartPoint x v - F.vertexChartPoint x₀ v‖ ≤ Lp * dist x x₀ := hLp v x hx x₀ hx₀
        _ ≤ (Lp + 1) * dist x x₀ := by nlinarith [dist_nonneg (x := x) (y := x₀)]
        _ < (Lp + 1) * (ε / (Lp + 1)) := by gcongr
        _ = ε := by field_simp
    exact ContinuousAt.comp_continuousWithinAt (f := fun x => F.vertexChartPoint x v)
      ((𝒜.chart (F.chart v)).continuousAt_symm (vertexChartPoint_mem_chartTarget hH hx₀ v)) h1
  by_cases hin : F.basePoint x₀ v ∈ KX
  · have hs : F.basePoint x₀ v ∈ (𝒜.chart a).source := by
      obtain ⟨y, hy, e⟩ := hin
      rw [← e]; exact (𝒜.chart a).map_target ((C.hasCompactSupport_outerCutoff a).2 (BubbleTreeContinuity.tsupport_innerCutoff_subset_outerCutoff C a hy))
    have hov : F.vertexChartPoint x₀ v ∈ 𝒜.overlap (F.chart v) a := ⟨vertexChartPoint_mem_chartTarget hH hx₀ v,
      mem_preimage.2 (by rw [← basePoint_eq_chart_symm_vertexChartPoint hH hx₀ v]; exact hs)⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hA.isOpen_overlap _ _) _ hov
    have hcb : closedBall (F.vertexChartPoint x₀ v) (ε / 2) ⊆ 𝒜.overlap (F.chart v) a :=
      (closedBall_subset_ball (by linarith)).trans hball
    obtain ⟨Lk, hLk0, hLk⟩ := exists_norm_sub_le_mul_of_contDiffOn_of_isCompact (hA.isOpen_overlap _ _) ((F.bundleClass.1.contDiffOn_liftedTransition (F.chart v) a).of_le (by simp))
      (isCompact_closedBall _ _) hcb
    obtain ⟨Lψ, hLψ0, hLψ⟩ := exists_norm_sub_le_mul_of_contDiffOn_of_isCompact (hA.isOpen_overlap _ _) ((hA.contDiffOn_transition (F.chart v) a).of_le (by simp))
      (isCompact_closedBall _ _) hcb
    refine ⟨F.domain ∩ ball x₀ (ε / 2 / (Lp + 1)), inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (by positivity))), max Lk Lψ * Lp,
      fun x hx x' hx' _ _ => ?_⟩
    have mem : ∀ y ∈ F.domain ∩ ball x₀ (ε / 2 / (Lp + 1)), F.vertexChartPoint y v ∈ closedBall (F.vertexChartPoint x₀ v) (ε / 2) := by
      intro y hy
      rw [mem_closedBall, dist_eq_norm]
      have h1 := hLp v y hy.1 x₀ hx₀
      have h2 : dist y x₀ < ε / 2 / (Lp + 1) := hy.2
      have h3 : (Lp + 1) * dist y x₀ ≤ ε / 2 := by
        rw [lt_div_iff₀ (by positivity)] at h2; linarith
      nlinarith [dist_nonneg (x := y) (y := x₀)]
    have hP := hLp v x hx.1 x' hx'.1
    have hd := dist_nonneg (x := x) (y := x')
    refine ⟨(hLk _ (mem x hx) _ (mem x' hx')).trans ?_, ?_⟩
    · calc Lk * ‖F.vertexChartPoint x v - F.vertexChartPoint x' v‖ ≤ Lk * (Lp * dist x x') := mul_le_mul_of_nonneg_left hP hLk0
        _ ≤ max Lk Lψ * Lp * dist x x' := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · have e : ∀ y ∈ F.domain, 𝒜.chart a (F.basePoint y v) = 𝒜.transition (F.chart v) a (F.vertexChartPoint y v) := fun y hy => by
        simp only [FiniteAtlas.transition, Function.comp_apply, ← basePoint_eq_chart_symm_vertexChartPoint hH hy v]
      rw [e x hx.1, e x' hx'.1]
      refine (hLψ _ (mem x hx) _ (mem x' hx')).trans ?_
      calc Lψ * ‖F.vertexChartPoint x v - F.vertexChartPoint x' v‖ ≤ Lψ * (Lp * dist x x') := mul_le_mul_of_nonneg_left hP hLψ0
        _ ≤ max Lk Lψ * Lp * dist x x' := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · have hO : KXᶜ ∈ 𝓝 ((𝒜.chart (F.chart v)).symm (F.vertexChartPoint x₀ v)) := by
      rw [← basePoint_eq_chart_symm_vertexChartPoint hH hx₀ v]; exact hKXc.isClosed.isOpen_compl.mem_nhds hin
    refine ⟨F.domain ∩ (fun x => (𝒜.chart (F.chart v)).symm (F.vertexChartPoint x v)) ⁻¹' KXᶜ,
      inter_mem self_mem_nhdsWithin (hcont.preimage_mem_nhdsWithin hO), 0, fun x hx x' _ hn _ => ?_⟩
    exfalso
    refine hx.2 ?_
    show (𝒜.chart (F.chart v)).symm (F.vertexChartPoint x v) ∈ KX
    rw [← basePoint_eq_chart_symm_vertexChartPoint hH hx.1 v]
    exact ⟨_, subset_tsupport _ hn.2, (𝒜.chart a).left_inv hn.1⟩

end MonopoleEquations.CoordinateDistControl
