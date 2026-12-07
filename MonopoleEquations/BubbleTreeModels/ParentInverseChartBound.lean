import MonopoleEquations.BubbleTreeModels.BasePointFootPointBounds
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
  {K : Set (σ.ParameterSpace r s)} {G : StandardInnerSpace d → σ.ParameterSpace r s → Prop} {RK l0 l1 : ℝ}

variable [Fact LeftRightMulIsDoubleCover] (h𝒜 : 𝒜.IsAdmissible) (hF : DistControlledTreeFamily (N := p.numWords) (k := k) D B₀ n par ch g z pt att vx χ0 χv)
  (hadm : ∀ x ∈ D, (MomentDistControlledDependence.treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).IsAdmissible 𝒟 ε₀) (hx₀ : x₀ ∈ D)
  (hU : CutoffControlledNeighbourhood 𝒜 C D ch pt x₀ U)
  (hG : ∀ θ, ∀ x ∈ U, G x θ → θ ∈ K ∧ (MomentDistControlledDependence.treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).IsParentCompatible σ as ∧
    ∀ i, ((MomentDistControlledDependence.treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).localModel 𝒟.metric C (σ.chartIndex i) (as i)).innerCutoff
      (θ.2 i).1 ≠ 0)
  (hRK : ∀ θ ∈ K, ∀ i, ‖(θ.2 i).1‖ ≤ RK) (hσ : σ.IsAdmissible) (hl0 : 0 < l0)
  (hlam : ∀ θ ∈ K, ∀ i, l0 ≤ (θ.2 i).2.1 ∧ (θ.2 i).2.1 ≤ l1)
include h𝒜 hF hadm hx₀ hU hG hRK hσ hl0 hlam

theorem boundedWithLinearDistBoundWhere_parentInverseChart (i : Fin σ.numNodes) :
    BoundedWithLinearDistBoundWhere U G (fun x θ => (MomentDistControlledDependence.treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).parentInverseChart 𝒟.metric C σ as θ i
      ((MomentDistControlledDependence.treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).footPoint σ as θ i)) := by
  have hfo := boundedWithLinearDistBoundWhere_footPoint h𝒜 hF hadm hx₀ hU hG hRK i
  cases hp : σ.parent i with
  | none =>
    refine hfo.congr_of_forall_eq fun θ x hx q => ?_
    simp only [BubbleTree.parentInverseChart, hp, Option.map_none, Option.getD_none]
  | some j =>
    have hch : σ.chartIndex i = σ.chartIndex j := (hσ.2 i j hp).2
    have hO : ∀ θ, ∀ x ∈ U, G x θ → LocalModelControlledAt C pt (σ.chartIndex i) (as j) x (θ.2 j).1 := fun θ x hx q => by
      rw [hch]; exact localModelControlledAt_basePoint hG j θ x hx q
    have hyj := boundedWithLinearDistBoundWhere_basePoint h𝒜 hF hadm hx₀ hU hG hRK j
    obtain ⟨hFi, -, hinv⟩ := boundedWithLinearDistBoundWhere_localModelFrame h𝒜 C hF hadm hx₀ hU (σ.chartIndex i) (as j) hO hyj
    have hl : BoundedWithLinearDistBoundWhere U G (fun (_ : StandardInnerSpace d) (θ : σ.ParameterSpace r s) => ((θ.2 j).2.1)⁻¹) :=
      boundedWithLinearDistBoundWhere_inv_of_le hl0 fun θ x hx q => (hlam θ (hG θ x hx q).1 j).1
    have hr : BoundedWithLinearDistBoundWhere U G (fun (_ : StandardInnerSpace d) (θ : σ.ParameterSpace r s) => leftRightMulCLM (star ((θ.2 j).2.2.1.1.1 0)) 1) :=
      boundedWithLinearDistBoundWhere_of_forall_norm_le 1 fun θ x hx q => norm_leftRightMulCLM_star_one_le_one _
    refine (hl.smul (hr.apply (hFi.apply (hfo.sub hyj)))).congr_of_forall_eq fun θ x hx q => ?_
    have hne : (θ.2 j).2.1 ≠ 0 := (hl0.trans_le (hlam θ (hG θ x hx q).1 j).1).ne'
    simp only [BubbleTree.parentInverseChart, hp, Option.map_some, Option.getD_some]
    rw [inverse_linearPart_apply _ _ hne (hinv θ x hx q)]

end MonopoleEquations.WeightDistControl
