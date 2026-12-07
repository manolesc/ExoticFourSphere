import MonopoleEquations.BubbleTreeModels.NodeFactorBound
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
  {K : Set (σ.ParameterSpace r s)} {RK l0 l1 : ℝ}

open Classical in
def weightCutoffFactor (T : BubbleTree B p.numWords k) (C : ChartCutoffs 𝒜) (σ : BubbleTreeShape 𝒜) (as : Fin σ.numNodes → Option (Fin T.numVertices)) (θ : σ.ParameterSpace r s) : ℝ :=
  if T.IsParentCompatible σ as then (∏ a, if (∃ x, x ∈ 𝒜.chartTarget a) then C.innerCutoff a (θ.1 a).1 else unitBallBump (θ.1 a).1) *
    ∏ i, (T.localModel 𝒟.metric C (σ.chartIndex i) (as i)).innerCutoff (θ.2 i).1 else 0

def weightNodeFactor (T : BubbleTree B p.numWords k) (C : ChartCutoffs 𝒜) (σ : BubbleTreeShape 𝒜) (as : Fin σ.numNodes → Option (Fin T.numVertices)) (θ : σ.ParameterSpace r s)
    (ε₀ : ℝ) : ℝ := ∏ i,
  (T.localModel 𝒟.metric C (σ.chartIndex i) (as i)).frame.volumeDensity (θ.2 i).1 / (θ.2 i).2.1 ^ 5 *
    (1 - smoothStepDown 1 2 (σ.bound * (T.localModel 𝒟.metric C (σ.chartIndex i) (as i)).energySpread (θ.2 i).1 (θ.2 i).2.1)) *
    smoothStepDown (1 / 4) (1 / 2) (T.scaleRatio σ as θ i) * unitBallBump (σ.bound⁻¹ • T.parentInverseChart 𝒟.metric C σ as θ i (T.footPoint σ as θ i)) *
    smoothStepDown (ε₀ / 4) (ε₀ / 2) (T.neckEnergy 𝒟.metric C σ as θ i)

theorem weightDensity_eq_cutoffFactor_mul_nodeFactor (T : BubbleTree B p.numWords k) (C : ChartCutoffs 𝒜) (σ : BubbleTreeShape 𝒜) (as : Fin σ.numNodes → Option (Fin T.numVertices))
    (θ : σ.ParameterSpace r s) : T.weightDensity 𝒟.metric C σ as θ ε₀ = weightCutoffFactor (𝒟 := 𝒟) T C σ as θ * weightNodeFactor (𝒟 := 𝒟) T C σ as θ ε₀ := by
  unfold BubbleTree.weightDensity weightCutoffFactor weightNodeFactor
  split_ifs
  · rw [mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only []
    ring
  · simp

theorem boundedWithLinearDistBoundWhere_weightCutoffFactor (hU : CutoffControlledNeighbourhood 𝒜 C D ch pt x₀ U) :
    BoundedWithLinearDistBoundWhere U (fun _ θ => θ ∈ K)
      (fun x θ => weightCutoffFactor (𝒟 := 𝒟) (MomentDistControlledDependence.treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x) C σ as θ) := by
  classical
  by_cases hadm : (MomentDistControlledDependence.treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x₀).IsParentCompatible σ as
  swap
  · refine (boundedWithLinearDistBoundWhere_const (W := ℝ) (U := U) (G := fun _ θ => θ ∈ K) 0).congr_of_forall_eq fun θ x hx q => ?_
    unfold weightCutoffFactor
    exact (if_neg (show ¬ (MomentDistControlledDependence.treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).IsParentCompatible σ as from hadm)).symm
  have h1 : BoundedWithLinearDistBoundWhere U (fun _ θ => θ ∈ K) (fun (_ : StandardInnerSpace d) (θ : σ.ParameterSpace r s) =>
      ∏ a, if (∃ x, x ∈ 𝒜.chartTarget a) then C.innerCutoff a (θ.1 a).1 else unitBallBump (θ.1 a).1) := by
    refine BoundedWithLinearDistBoundWhere.prod _ fun a _ => boundedWithLinearDistBoundWhere_of_forall_norm_le 1 fun θ x hx q => ?_
    split_ifs
    · rw [Real.norm_eq_abs, abs_of_nonneg (C.cutoffs_nonneg_le_one a _).1]; exact (C.cutoffs_nonneg_le_one a _).2.1
    · rw [Real.norm_eq_abs, abs_of_nonneg (BubbleTreeContinuity.unitBallBump_nonneg _)]; exact BubbleTreeContinuity.unitBallBump_le_one _
  have h2 : ∀ i, BoundedWithLinearDistBoundWhere U (fun _ θ => θ ∈ K) (fun x θ =>
      ((MomentDistControlledDependence.treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).localModel 𝒟.metric C (σ.chartIndex i) (as i)).innerCutoff (θ.2 i).1) := by
    intro i
    cases e : as i with
    | none =>
      refine (boundedWithLinearDistBoundWhere_of_forall_norm_le (f := fun θ => C.innerCutoff (σ.chartIndex i) (θ.2 i).1) 1 fun θ x hx q => ?_).congr_of_forall_eq
        fun θ x hx q => rfl
      rw [Real.norm_eq_abs, abs_of_nonneg (C.cutoffs_nonneg_le_one _ _).1]; exact (C.cutoffs_nonneg_le_one _ _).2.1
    | some v =>
      obtain ⟨-, -, -, -, hg⟩ := hU.cutoff_controlled v (σ.chartIndex i)
      exact (hg _).congr_of_forall_eq fun θ x hx q => rfl
  refine (h1.mul (BoundedWithLinearDistBoundWhere.prod Finset.univ fun i _ => h2 i)).congr_of_forall_eq fun θ x hx q => ?_
  unfold weightCutoffFactor
  exact (if_pos (show (MomentDistControlledDependence.treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).IsParentCompatible σ as from hadm)).symm

theorem boundedWithLinearDistBoundWhere_weightDensity [Fact LeftRightMulIsDoubleCover] (h𝒜 : 𝒜.IsAdmissible) (hF : DistControlledTreeFamily (N := p.numWords) (k := k) D B₀ n par ch g z pt att vx χ0 χv)
    (hadmD : ∀ x ∈ D, (MomentDistControlledDependence.treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).IsAdmissible 𝒟 ε₀) (hx₀ : x₀ ∈ D)
    (hU : CutoffControlledNeighbourhood 𝒜 C D ch pt x₀ U) (hσ : σ.IsAdmissible)
    (hRK : ∀ θ ∈ K, ∀ i, ‖(θ.2 i).1‖ ≤ RK) (hl0 : 0 < l0)
    (hlam : ∀ θ ∈ K, ∀ i, l0 ≤ (θ.2 i).2.1 ∧ (θ.2 i).2.1 ≤ l1) :
    BoundedWithLinearDistBoundWhere U (fun _ θ => θ ∈ K)
      (fun x θ => (MomentDistControlledDependence.treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).weightDensity 𝒟.metric C σ as θ ε₀) := by
  have hc := boundedWithLinearDistBoundWhere_weightCutoffFactor (𝒟 := 𝒟) (K := K) (σ := σ) (as := as) (p := p) (k := k) (B₀ := B₀) (par := par)
    (z := z) (att := att) (vx := vx) (χ0 := χ0) (χv := χv) hU
  have hG : ∀ θ, ∀ x ∈ U, (θ ∈ K ∧
      weightCutoffFactor (𝒟 := 𝒟) (MomentDistControlledDependence.treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x) C σ as θ ≠ 0) →
      θ ∈ K ∧ (MomentDistControlledDependence.treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).IsParentCompatible σ as ∧
      ∀ i, ((MomentDistControlledDependence.treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).localModel 𝒟.metric C (σ.chartIndex i) (as i)).innerCutoff
        (θ.2 i).1 ≠ 0 := by
    intro θ x hx ⟨hθ, hne⟩
    unfold weightCutoffFactor at hne
    split_ifs at hne with hadm
    · exact ⟨hθ, hadm, fun i => Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hne) i (Finset.mem_univ _)⟩
    · exact absurd rfl hne
  have hr : BoundedWithLinearDistBoundWhere U (fun x θ => θ ∈ K ∧
      weightCutoffFactor (𝒟 := 𝒟) (MomentDistControlledDependence.treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x) C σ as θ ≠ 0)
      (fun x θ => weightNodeFactor (𝒟 := 𝒟) (MomentDistControlledDependence.treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x) C σ as θ ε₀) :=
    (BoundedWithLinearDistBoundWhere.prod Finset.univ fun i _ => boundedWithLinearDistBoundWhere_nodeFactor h𝒜 hF hadmD hx₀ hU hG hRK hσ hl0 hlam i).congr_of_forall_eq
      fun θ x hx q => rfl
  exact (hc.smul_of_right_where_ne_zero hr).congr_of_forall_eq fun θ x hx q =>
    (weightDensity_eq_cutoffFactor_mul_nodeFactor (𝒟 := 𝒟) (ε₀ := ε₀) (MomentDistControlledDependence.treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x) C σ as θ).symm

end MonopoleEquations.WeightDistControl
