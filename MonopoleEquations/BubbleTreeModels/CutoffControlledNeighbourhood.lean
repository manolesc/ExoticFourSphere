import MonopoleEquations.BubbleTreeModels.QuaternionMultiplicationCharts
import MonopoleEquations.BubbleTreeModels.LocalModelRegularity
open scoped ContDiff Topology RealInnerProductSpace NNReal Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.WeightDistControl

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] {P : QuaternionicRepresentation r s V}
  {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} {𝒟 : DeformationPath B} {p : ThickeningChoice 𝒜 r s V} {ε₀ : ℝ} {k d n : ℕ} {D : Set (StandardInnerSpace d)}
  {B₀ : B.EquivalentOffFinite} {par : Fin n → Option (Fin n)} {ch : Fin n → Fin 𝒜.numCharts} {g : Fin n → RealFourSpace → GaugeAmbientAlgebra r s}
  {z : StandardInnerSpace d → StabilizedConfiguration 𝒜 r s V p.numWords} {pt : StandardInnerSpace d → Fin n → X} {att : StandardInnerSpace d → Fin n → RealFourSpace}
  {vx : StandardInnerSpace d → Fin n → TwoChartConnection r s} {χ0 : StandardInnerSpace d → Fin k → ThickenedTargetSpace 𝒜 V p.numWords} {χv : StandardInnerSpace d → Fin k → Fin n → RealFourSpace → V}
  {x₀ : StandardInnerSpace d}

open Classical in
def chartExtendByZero (𝒜 : FiniteAtlas X) (a : Fin 𝒜.numCharts) (f : RealFourSpace → ℝ) (q : X) : ℝ := if q ∈ (𝒜.chart a).source then f (𝒜.chart a q) else 0

def ChartExtensionControlledAtVertex (𝒜 : FiniteAtlas X) (ch : Fin n → Fin 𝒜.numCharts) (pt : StandardInnerSpace d → Fin n → X) (U : Set (StandardInnerSpace d))
    (v : Fin n) (a : Fin 𝒜.numCharts) (f : RealFourSpace → ℝ) : Prop :=
  ∃ S : Set RealFourSpace, IsCompact S ∧ S ⊆ 𝒜.overlap (ch v) a ∧
    (∀ x ∈ U, chartExtendByZero 𝒜 a f (pt x v) ≠ 0 → 𝒜.chart (ch v) (pt x v) ∈ S) ∧
    ∀ {Θ : Type} (G : StandardInnerSpace d → Θ → Prop), BoundedWithLinearDistBoundWhere U G (fun x _ => chartExtendByZero 𝒜 a f (pt x v))

theorem exists_linearDistBoundOn_chart_point (hF : DistControlledTreeFamily (N := p.numWords) (k := k) D B₀ n par ch g z pt att vx χ0 χv)
    (hadm : ∀ x ∈ D, (MomentDistControlledDependence.treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).IsAdmissible 𝒟 ε₀) (hx₀ : x₀ ∈ D) (v : Fin n) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun x => 𝒜.chart (ch v) (pt x v)) D := by
  obtain ⟨w, hw⟩ := exists_chart_point_eq_attachment hadm hx₀ v
  obtain ⟨K, -, hK, -⟩ := exists_linearDistBoundOn_time_attachment_energy hF
  refine ⟨K, LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  simp only [(hw x hx).2, (hw y hy).2]
  exact (hK w).dist_le_mul x hx y hy

theorem exists_nhds_chartExtensionControlledAtVertex (h𝒜 : 𝒜.IsAdmissible) (hF : DistControlledTreeFamily (N := p.numWords) (k := k) D B₀ n par ch g z pt att vx χ0 χv)
    (hadm : ∀ x ∈ D, (MomentDistControlledDependence.treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).IsAdmissible 𝒟 ε₀) (hx₀ : x₀ ∈ D) (v : Fin n) (a : Fin 𝒜.numCharts) {f : RealFourSpace → ℝ}
    (hf : ContDiff ℝ ∞ f) (hfc : IsCompact (tsupport f)) (hfU : tsupport f ⊆ 𝒜.chartTarget a) :
    ∃ W ∈ 𝓝[D] x₀, ∀ U ⊆ W ∩ (D ∩ ball x₀ 1), ChartExtensionControlledAtVertex 𝒜 ch pt U v a f := by
  obtain ⟨w, hw⟩ := exists_chart_point_eq_attachment hadm hx₀ v
  obtain ⟨K, hK⟩ := exists_linearDistBoundOn_chart_point hF hadm hx₀ v
  obtain ⟨W, hW, S, hS, hSo, h⟩ := exists_nhds_chartExtendByZero_eq_zero_or_eq_transition h𝒜 (a := a) (b := ch v) (f := f) hfc hfU
    (q := fun x => pt x v) (Ev := fun x => 𝒜.chart (ch v) (pt x v)) (fun x hx => ⟨(hw x hx).1, rfl⟩)
    hK.continuousOn hx₀
  refine ⟨W, hW, fun U hU => ⟨S, hS, hSo, ?_, fun G => ?_⟩⟩
  · rcases h with h | h
    · exact fun x hx h0 => absurd (h x (hU hx).1) h0
    · exact fun x hx _ => (h x (hU hx).1).1
  · rcases h with h | h
    · exact (boundedWithLinearDistBoundWhere_const (U := U) (G := G) (0 : ℝ)).congr_of_forall_eq fun θ x hx _ => (h x (hU hx).1).symm
    · have hg : BoundedWithLinearDistBoundWhere U G (fun x _ => 𝒜.chart (ch v) (pt x v)) := boundedWithLinearDistBoundWhere_of_linearDistBoundOn hK hx₀ fun x hx => (hU hx).2
      have hsm : ContDiffOn ℝ 1 (fun u => f (𝒜.transition (ch v) a u)) (𝒜.overlap (ch v) a) :=
        (hf.comp_contDiffOn (h𝒜.contDiffOn_transition _ _)).of_le (by simp)
      exact (hg.comp_contDiffOn (h𝒜.isOpen_overlap _ _) hsm hS hSo fun θ x hx _ => (h x (hU hx).1).1).congr_of_forall_eq
        fun θ x hx _ => (h x (hU hx).1).2.symm

structure CutoffControlledNeighbourhood (𝒜 : FiniteAtlas X) (C : ChartCutoffs 𝒜) (D : Set (StandardInnerSpace d)) (ch : Fin n → Fin 𝒜.numCharts) (pt : StandardInnerSpace d → Fin n → X)
    (x₀ : StandardInnerSpace d) (U : Set (StandardInnerSpace d)) : Prop where
  subset_inter_ball : U ⊆ D ∩ ball x₀ 1
  cutoff_controlled : ∀ v a, ChartExtensionControlledAtVertex 𝒜 ch pt U v a (C.innerCutoff a)
  outerCutoff_controlled : ∀ v a, ChartExtensionControlledAtVertex 𝒜 ch pt U v a (C.outerCutoff a)

theorem exists_cutoffControlledNeighbourhood (h𝒜 : 𝒜.IsAdmissible) (C : ChartCutoffs 𝒜) (hF : DistControlledTreeFamily (N := p.numWords) (k := k) D B₀ n par ch g z pt att vx χ0 χv)
    (hadm : ∀ x ∈ D, (MomentDistControlledDependence.treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).IsAdmissible 𝒟 ε₀) (hx₀ : x₀ ∈ D) :
    ∃ U ∈ 𝓝[D] x₀, CutoffControlledNeighbourhood 𝒜 C D ch pt x₀ U := by
  have h1 : ∀ v a, ∃ W ∈ 𝓝[D] x₀, ∀ U ⊆ W ∩ (D ∩ ball x₀ 1), ChartExtensionControlledAtVertex 𝒜 ch pt U v a (C.innerCutoff a) := fun v a =>
    exists_nhds_chartExtensionControlledAtVertex h𝒜 hF hadm hx₀ v a (C.contDiff_innerCutoff_outerCutoff a).1 (BubbleTreeContinuity.isCompact_tsupport_innerCutoff C a)
      ((BubbleTreeContinuity.tsupport_innerCutoff_subset_outerCutoff C a).trans (C.hasCompactSupport_outerCutoff a).2)
  have h2 : ∀ v a, ∃ W ∈ 𝓝[D] x₀, ∀ U ⊆ W ∩ (D ∩ ball x₀ 1), ChartExtensionControlledAtVertex 𝒜 ch pt U v a (C.outerCutoff a) := fun v a =>
    exists_nhds_chartExtensionControlledAtVertex h𝒜 hF hadm hx₀ v a (C.contDiff_innerCutoff_outerCutoff a).2 (C.hasCompactSupport_outerCutoff a).1 (C.hasCompactSupport_outerCutoff a).2
  choose W1 hW1 h1 using h1
  choose W2 hW2 h2 using h2
  set W := (⋂ v, ⋂ a, W1 v a ∩ W2 v a) ∩ (D ∩ ball x₀ 1)
  have hW : W ∈ 𝓝[D] x₀ := inter_mem (iInter_mem.2 fun v => iInter_mem.2 fun a => inter_mem (hW1 v a) (hW2 v a))
    (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ one_pos)))
  refine ⟨W, hW, inter_subset_right, fun v a => h1 v a W fun x hx => ⟨?_, hx.2⟩,
    fun v a => h2 v a W fun x hx => ⟨?_, hx.2⟩⟩
  · exact (mem_iInter.1 (mem_iInter.1 hx.1 v) a).1
  · exact (mem_iInter.1 (mem_iInter.1 hx.1 v) a).2

end MonopoleEquations.WeightDistControl
