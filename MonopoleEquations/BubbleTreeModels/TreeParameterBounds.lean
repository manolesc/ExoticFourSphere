import MonopoleEquations.BubbleTreeModels.CutoffControlledNeighbourhood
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

theorem boundedWithLinearDistBoundWhere_subtreeEnergy (hF : DistControlledTreeFamily (N := p.numWords) (k := k) D B₀ n par ch g z pt att vx χ0 χv) (hx₀ : x₀ ∈ D)
    (hU : U ⊆ D ∩ ball x₀ 1) (c : Fin n) :
    BoundedWithLinearDistBoundWhere U G (fun x _ => (MomentDistControlledDependence.treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).descendantEnergy c) := by
  obtain ⟨K, -, -, hK⟩ := exists_linearDistBoundOn_time_attachment_energy hF
  classical
  have : BoundedWithLinearDistBoundWhere U G (fun x (_ : Θ) => ∑ w : Fin n,
      if Relation.ReflTransGen (fun a b => par a = some b) w c then (vx x w).energy else 0) := by
    refine BoundedWithLinearDistBoundWhere.sum Finset.univ fun w _ => ?_
    by_cases h : Relation.ReflTransGen (fun a b => par a = some b) w c
    · simpa [h] using boundedWithLinearDistBoundWhere_of_linearDistBoundOn (G := G) (hK w) hx₀ hU
    · simpa [h] using boundedWithLinearDistBoundWhere_const (W := ℝ) (U := U) (G := G) (0 : ℝ)
  refine this.congr_of_forall_eq fun θ x hx q => ?_
  simp only [BubbleTree.descendantEnergy, MomentDistControlledDependence.treeAt]
  congr

theorem boundedWithLinearDistBoundWhere_time (hF : DistControlledTreeFamily (N := p.numWords) (k := k) D B₀ n par ch g z pt att vx χ0 χv) (hx₀ : x₀ ∈ D)
    (hU : U ⊆ D ∩ ball x₀ 1) : BoundedWithLinearDistBoundWhere U G (fun x _ => (z x).time) := by
  obtain ⟨K, hK, -, -⟩ := exists_linearDistBoundOn_time_attachment_energy hF
  exact boundedWithLinearDistBoundWhere_of_linearDistBoundOn hK hx₀ hU

theorem boundedWithLinearDistBoundWhere_attachment (hF : DistControlledTreeFamily (N := p.numWords) (k := k) D B₀ n par ch g z pt att vx χ0 χv) (hx₀ : x₀ ∈ D)
    (hU : U ⊆ D ∩ ball x₀ 1) (c : Fin n) : BoundedWithLinearDistBoundWhere U G (fun x _ => att x c) := by
  obtain ⟨K, -, hK, -⟩ := exists_linearDistBoundOn_time_attachment_energy hF
  exact boundedWithLinearDistBoundWhere_of_linearDistBoundOn (hK c) hx₀ hU

theorem boundedWithLinearDistBoundWhere_vertexChart_point (hF : DistControlledTreeFamily (N := p.numWords) (k := k) D B₀ n par ch g z pt att vx χ0 χv)
    (hadm : ∀ x ∈ D, (MomentDistControlledDependence.treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).IsAdmissible 𝒟 ε₀) (hx₀ : x₀ ∈ D)
    (hU : U ⊆ D ∩ ball x₀ 1) (c : Fin n) :
    BoundedWithLinearDistBoundWhere U G (fun x _ => 𝒜.chart (ch c) (pt x c)) := by
  obtain ⟨K, hK⟩ := exists_linearDistBoundOn_chart_point hF hadm hx₀ c
  exact boundedWithLinearDistBoundWhere_of_linearDistBoundOn hK hx₀ hU

theorem boundedWithLinearDistBoundWhere_chart_point_of_ne_zero (h𝒜 : 𝒜.IsAdmissible) (hF : DistControlledTreeFamily (N := p.numWords) (k := k) D B₀ n par ch g z pt att vx χ0 χv)
    (hadm : ∀ x ∈ D, (MomentDistControlledDependence.treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).IsAdmissible 𝒟 ε₀) (hx₀ : x₀ ∈ D)
    (hU : U ⊆ D ∩ ball x₀ 1) (c : Fin n) (a : Fin 𝒜.numCharts)
    {f : RealFourSpace → ℝ} (he : ChartExtensionControlledAtVertex 𝒜 ch pt U c a f) (hG : ∀ θ, ∀ x ∈ U, G x θ → chartExtendByZero 𝒜 a f (pt x c) ≠ 0) :
    BoundedWithLinearDistBoundWhere U G (fun x _ => 𝒜.chart a (pt x c)) := by
  obtain ⟨S, hS, hSo, hm, -⟩ := he
  refine ((boundedWithLinearDistBoundWhere_vertexChart_point hF hadm hx₀ hU c).comp_contDiffOn (h𝒜.isOpen_overlap _ _) ((h𝒜.contDiffOn_transition (ch c) a).of_le (by simp)) hS hSo
    fun θ x hx q => hm x hx (hG θ x hx q)).congr_of_forall_eq fun θ x hx q => ?_
  show 𝒜.chart a ((𝒜.chart (ch c)).symm (𝒜.chart (ch c) (pt x c))) = _
  rw [(𝒜.chart (ch c)).left_inv (show pt x c ∈ (𝒜.chart (ch c)).source from ((hadm x (hU hx).1).basePoint_mem_chart_source c).1)]

end MonopoleEquations.WeightDistControl
