import MonopoleEquations.BubbleTreeModels.LocalModelControlledPoints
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
  {K : Set (σ.ParameterSpace r s)} {G : StandardInnerSpace d → σ.ParameterSpace r s → Prop} {RK l0 : ℝ}

variable (h𝒜 : 𝒜.IsAdmissible) (hF : DistControlledTreeFamily (N := p.numWords) (k := k) D B₀ n par ch g z pt att vx χ0 χv)
  (hadmD : ∀ x ∈ D, (MomentDistControlledDependence.treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).IsAdmissible 𝒟 ε₀) (hx₀ : x₀ ∈ D)
  (hU : CutoffControlledNeighbourhood 𝒜 C D ch pt x₀ U)
  (hG : ∀ θ, ∀ x ∈ U, G x θ → θ ∈ K ∧
    (MomentDistControlledDependence.treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).IsParentCompatible σ as ∧
    ∀ i, ((MomentDistControlledDependence.treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).localModel 𝒟.metric C (σ.chartIndex i) (as i)).innerCutoff
      (θ.2 i).1 ≠ 0)
  (hRK : ∀ θ ∈ K, ∀ i, ‖(θ.2 i).1‖ ≤ RK)
include h𝒜 hF hadmD hx₀ hU hG hRK

theorem boundedWithLinearDistBoundWhere_basePoint (j : Fin σ.numNodes) : BoundedWithLinearDistBoundWhere U G (fun (_ : StandardInnerSpace d) (θ : σ.ParameterSpace r s) => (θ.2 j).1) :=
  boundedWithLinearDistBoundWhere_of_forall_norm_le RK fun θ x hx q => hRK θ (hG θ x hx q).1 j

theorem boundedWithLinearDistBoundWhere_footPoint (i : Fin σ.numNodes) :
    BoundedWithLinearDistBoundWhere U G (fun x θ => (MomentDistControlledDependence.treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).footPoint σ as θ i) := by
  by_cases e : as i = (σ.parent i).bind as
  · refine (boundedWithLinearDistBoundWhere_basePoint h𝒜 hF hadmD hx₀ hU hG hRK i).congr_of_forall_eq fun θ x hx q => ?_
    have hcr : (MomentDistControlledDependence.treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).neckCrossingVertex σ as i = none := by
      unfold BubbleTree.neckCrossingVertex; exact if_pos e
    simp only [BubbleTree.footPoint, hcr, Option.map_none, Option.getD_none]
  by_cases hc : ∃ c, as i = some c ∧ par c = (σ.parent i).bind as
  swap
  · exact boundedWithLinearDistBoundWhere_of_forall_not fun θ x hx q => by
      obtain ⟨-, hadm, -⟩ := hG θ x hx q
      exact hc ((hadm i).resolve_left e)
  obtain ⟨c, hc, hpc⟩ := hc
  have hcr : ∀ x, (MomentDistControlledDependence.treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).neckCrossingVertex σ as i = some c :=
    fun x => by unfold BubbleTree.neckCrossingVertex; exact (if_neg e).trans hc
  by_cases h0 : par c = none
  · refine (boundedWithLinearDistBoundWhere_chart_point_of_ne_zero h𝒜 hF hadmD hx₀ hU.subset_inter_ball c (σ.chartIndex i) (hU.cutoff_controlled c (σ.chartIndex i)) fun θ x hx q => ?_).congr_of_forall_eq
      fun θ x hx q => ?_
    · have h := (hG θ x hx q).2.2 i
      rw [hc] at h
      exact h
    · simp only [BubbleTree.footPoint, hcr x]
      show _ = (MomentDistControlledDependence.treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).attachingPointInChart (σ.chartIndex i) c
      unfold BubbleTree.attachingPointInChart
      exact (if_pos h0).symm
  · refine (boundedWithLinearDistBoundWhere_attachment hF hx₀ hU.subset_inter_ball c).congr_of_forall_eq fun θ x hx q => ?_
    simp only [BubbleTree.footPoint, hcr x]
    show _ = (MomentDistControlledDependence.treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).attachingPointInChart (σ.chartIndex i) c
    unfold BubbleTree.attachingPointInChart
    exact (if_neg h0).symm

end MonopoleEquations.WeightDistControl
