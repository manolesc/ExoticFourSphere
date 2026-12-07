import MonopoleEquations.BubbleTreeModels.VertexDensityAtomDecomposition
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
  {x₀ : StandardInnerSpace d} {U : Set (StandardInnerSpace d)} {Θ : Type} {G : StandardInnerSpace d → Θ → Prop}

def LocalModelControlledAt (C : ChartCutoffs 𝒜) (pt : StandardInnerSpace d → Fin n → X) (a : Fin 𝒜.numCharts) : Option (Fin n) → StandardInnerSpace d → RealFourSpace → Prop
  | none, _, y => y ∈ tsupport (C.innerCutoff a)
  | some v, x, _ => chartExtendByZero 𝒜 a (C.innerCutoff a) (pt x v) ≠ 0

theorem nonempty_densityAtomDecomposition_localModel [Fact LeftRightMulIsDoubleCover] (h𝒜 : 𝒜.IsAdmissible) (C : ChartCutoffs 𝒜)
    (hF : DistControlledTreeFamily (N := p.numWords) (k := k) D B₀ n par ch g z pt att vx χ0 χv)
    (hadm : ∀ x ∈ D, (MomentDistControlledDependence.treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).IsAdmissible 𝒟 ε₀) (hx₀ : x₀ ∈ D)
    (hU : CutoffControlledNeighbourhood 𝒜 C D ch pt x₀ U) (a : Fin 𝒜.numCharts)
    (o : Option (Fin n)) {y : StandardInnerSpace d → Θ → RealFourSpace} {lam : Θ → ℝ}
    (hyO : ∀ θ, ∀ x ∈ U, G x θ → LocalModelControlledAt C pt a o x (y x θ)) (hy : BoundedWithLinearDistBoundWhere U G y) {l0 l1 : ℝ} (hl0 : 0 < l0)
    (hlam : ∀ θ, ∀ x ∈ U, G x θ → l0 ≤ lam θ) (hlam1 : ∀ θ, ∀ x ∈ U, G x θ → lam θ ≤ l1) :
    Nonempty (DensityAtomDecomposition (fun x => (MomentDistControlledDependence.treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).localModel 𝒟.metric C a o)
      U G y lam) := by
  cases o with
  | none => exact nonempty_densityAtomDecomposition_root h𝒜 C hF hadm hx₀ hU a hy hyO hl0 hlam
  | some v => exact nonempty_densityAtomDecomposition_vertex h𝒜 C hF hadm hx₀ hU a v (fun θ x hx q => hyO θ x hx q) hy hl0 hlam hlam1

theorem boundedWithLinearDistBoundWhere_localModelFrame [Fact LeftRightMulIsDoubleCover] (h𝒜 : 𝒜.IsAdmissible) (C : ChartCutoffs 𝒜)
    (hF : DistControlledTreeFamily (N := p.numWords) (k := k) D B₀ n par ch g z pt att vx χ0 χv)
    (hadm : ∀ x ∈ D, (MomentDistControlledDependence.treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).IsAdmissible 𝒟 ε₀) (hx₀ : x₀ ∈ D)
    (hU : CutoffControlledNeighbourhood 𝒜 C D ch pt x₀ U) (a : Fin 𝒜.numCharts)
    (o : Option (Fin n)) {y : StandardInnerSpace d → Θ → RealFourSpace} (hyO : ∀ θ, ∀ x ∈ U, G x θ → LocalModelControlledAt C pt a o x (y x θ))
    (hy : BoundedWithLinearDistBoundWhere U G y) :
    BoundedWithLinearDistBoundWhere U G (fun x θ =>
      (((MomentDistControlledDependence.treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).localModel 𝒟.metric C a o).frame (y x θ)).inverse) ∧
    BoundedWithLinearDistBoundWhere U G (fun x θ =>
      ((MomentDistControlledDependence.treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).localModel 𝒟.metric C a o).frame.volumeDensity (y x θ)) ∧
    ∀ θ, ∀ x ∈ U, G x θ →
      (((MomentDistControlledDependence.treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).localModel 𝒟.metric C a o).frame
        (y x θ)).IsInvertible := by
  cases o with
  | none =>
    refine ⟨(boundedWithLinearDistBoundWhere_rootFrame h𝒜 C hF hx₀ hU.subset_inter_ball a hy hyO).1, (boundedWithLinearDistBoundWhere_rootFrame h𝒜 C hF hx₀ hU.subset_inter_ball a hy hyO).2,
      fun θ x hx q => ?_⟩
    have hyO' : y x θ ∈ tsupport (C.innerCutoff a) := hyO θ x hx q
    exact ((𝒟.metric (z x).time).frame_isSmoothOn a).isInvertible _ ((BubbleTreeContinuity.tsupport_innerCutoff_subset_outerCutoff C a).trans (C.hasCompactSupport_outerCutoff a).2 hyO')
  | some v =>
    obtain ⟨h1, -, h3⟩ := boundedWithLinearDistBoundWhere_vertexFrame_and_isometry h𝒜 C hF hadm hx₀ hU a v (fun θ x hx q => hyO θ x hx q) y
    refine ⟨h1, (boundedWithLinearDistBoundWhere_const (W := ℝ) (U := U) (G := G) 1).congr_of_forall_eq fun θ x hx q => (h3 θ x hx q _).symm,
      fun θ x hx q => BubbleTreeContinuity.isInvertible_of_norm_map_eq fun w => ?_⟩
    have hv : pt x v ∈ (𝒜.chart a).source := mem_chart_source_of_chartExtendByZero_ne_zero (hyO θ x hx q)
    exact BubbleTreeContinuity.norm_localModel_frame_apply_vertex C (hadm x (hU.subset_inter_ball hx).1) hv _ w

end MonopoleEquations.WeightDistControl
