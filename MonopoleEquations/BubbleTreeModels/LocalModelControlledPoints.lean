import MonopoleEquations.BubbleTreeModels.UnitQuaternionInverse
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
  {x₀ : StandardInnerSpace d} {U : Set (StandardInnerSpace d)} {C : ChartCutoffs 𝒜} {σ : BubbleTreeShape 𝒜} {as : Fin σ.numNodes → Option (Fin n)}
  {K : Set (σ.ParameterSpace r s)} {G : StandardInnerSpace d → σ.ParameterSpace r s → Prop}

theorem localModel_vertex_innerCutoff_eq (x : StandardInnerSpace d) (a : Fin 𝒜.numCharts) (c : Fin n) (y : RealFourSpace) :
    ((MomentDistControlledDependence.treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).localModel 𝒟.metric C a (some c)).innerCutoff y
      = chartExtendByZero 𝒜 a (C.innerCutoff a) (pt x c) := rfl
theorem localModel_none_innerCutoff (x : StandardInnerSpace d) (a : Fin 𝒜.numCharts) (y : RealFourSpace) :
    ((MomentDistControlledDependence.treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).localModel 𝒟.metric C a none).innerCutoff y = C.innerCutoff a y := rfl

theorem chart_mem_tsupport_of_chartExtendByZero_ne_zero {a : Fin 𝒜.numCharts} {f : RealFourSpace → ℝ} {q : X} (h : chartExtendByZero 𝒜 a f q ≠ 0) : 𝒜.chart a q ∈ tsupport f := by
  have hs := mem_chart_source_of_chartExtendByZero_ne_zero h
  simp only [chartExtendByZero, if_pos hs] at h
  exact subset_tsupport _ h

variable (hG : ∀ θ, ∀ x ∈ U, G x θ → θ ∈ K ∧ (MomentDistControlledDependence.treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).IsParentCompatible σ as ∧
  ∀ i, ((MomentDistControlledDependence.treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).localModel 𝒟.metric C (σ.chartIndex i) (as i)).innerCutoff (θ.2 i).1 ≠ 0)
include hG

theorem localModelControlledAt_basePoint (i : Fin σ.numNodes) : ∀ θ, ∀ x ∈ U, G x θ → LocalModelControlledAt C pt (σ.chartIndex i) (as i) x (θ.2 i).1 := by
  intro θ x hx q
  have h := (hG θ x hx q).2.2 i
  cases e : as i with
  | none => rw [e] at h; change C.innerCutoff (σ.chartIndex i) (θ.2 i).1 ≠ 0 at h; exact subset_tsupport _ h
  | some v => rw [e] at h; change chartExtendByZero 𝒜 (σ.chartIndex i) (C.innerCutoff (σ.chartIndex i)) (pt x v) ≠ 0 at h; exact h

theorem footPoint_mem_tsupport_innerCutoff_of_parent_eq_none (i : Fin σ.numNodes) (hp : (σ.parent i).bind as = none) :
    ∀ θ, ∀ x ∈ U, G x θ → (MomentDistControlledDependence.treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).footPoint σ as θ i
      ∈ tsupport (C.innerCutoff (σ.chartIndex i)) := by
  intro θ x hx q
  obtain ⟨-, hadm, hρ⟩ := hG θ x hx q
  have hpas : (MomentDistControlledDependence.treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).parentVertex σ as i = none := hp
  by_cases e : as i = (MomentDistControlledDependence.treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).parentVertex σ as i
  · have h := hρ i
    have hf : (MomentDistControlledDependence.treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).footPoint σ as θ i = (θ.2 i).1 := by
      have hcr : (MomentDistControlledDependence.treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).neckCrossingVertex σ as i = none := by
        unfold BubbleTree.neckCrossingVertex; exact if_pos e
      simp only [BubbleTree.footPoint, hcr, Option.map_none, Option.getD_none]
    rw [hf]
    rw [e, hpas] at h
    change C.innerCutoff (σ.chartIndex i) (θ.2 i).1 ≠ 0 at h
    exact subset_tsupport _ h
  · obtain ⟨c, hc, hpc⟩ := (hadm i).resolve_left e
    have hpc' : par c = none := hpc.trans hpas
    have hcr : (MomentDistControlledDependence.treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).neckCrossingVertex σ as i = some c := by
      unfold BubbleTree.neckCrossingVertex; exact (if_neg e).trans hc
    have hf : (MomentDistControlledDependence.treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).footPoint σ as θ i
        = 𝒜.chart (σ.chartIndex i) (pt x c) := by
      simp only [BubbleTree.footPoint, hcr, Option.map_some, Option.getD_some, BubbleTree.attachingPointInChart]
      rw [if_pos (show (MomentDistControlledDependence.treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).parent c = none from hpc')]; rfl
    have h := hρ i
    rw [hc] at h
    change chartExtendByZero 𝒜 (σ.chartIndex i) (C.innerCutoff (σ.chartIndex i)) (pt x c) ≠ 0 at h
    rw [hf]
    exact chart_mem_tsupport_of_chartExtendByZero_ne_zero h

theorem localModelControlledAt_footPoint (hσ : σ.IsAdmissible) (i : Fin σ.numNodes) :
    ∀ θ, ∀ x ∈ U, G x θ → LocalModelControlledAt C pt (σ.chartIndex i) ((σ.parent i).bind as) x
      ((MomentDistControlledDependence.treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).footPoint σ as θ i) := by
  intro θ x hx q
  cases hb : (σ.parent i).bind as with
  | none => exact footPoint_mem_tsupport_innerCutoff_of_parent_eq_none hG i hb θ x hx q
  | some w =>
    obtain ⟨j, hj, hjw⟩ := Option.bind_eq_some_iff.1 hb
    have h := (hG θ x hx q).2.2 j
    rw [hjw] at h
    change chartExtendByZero 𝒜 (σ.chartIndex j) (C.innerCutoff (σ.chartIndex j)) (pt x w) ≠ 0 at h
    show chartExtendByZero 𝒜 (σ.chartIndex i) (C.innerCutoff (σ.chartIndex i)) (pt x w) ≠ 0
    rw [(hσ.2 i j hj).2]; exact h

end MonopoleEquations.WeightDistControl
