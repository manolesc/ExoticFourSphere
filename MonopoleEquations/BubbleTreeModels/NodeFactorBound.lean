import MonopoleEquations.BubbleTreeModels.ParentInverseChartBound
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

theorem parentScale_mem_Icc_of_scale_mem_Icc {θ : σ.ParameterSpace r s} (hlam : ∀ i, l0 ≤ (θ.2 i).2.1 ∧ (θ.2 i).2.1 ≤ l1) (i : Fin σ.numNodes) :
    min l0 1 ≤ BubbleTree.parentScale σ θ i ∧ BubbleTree.parentScale σ θ i ≤ max l1 1 := by
  unfold BubbleTree.parentScale
  cases σ.parent i with
  | none => exact ⟨min_le_right _ _, le_max_right _ _⟩
  | some j => exact ⟨(min_le_left _ _).trans (hlam j).1, (hlam j).2.trans (le_max_left _ _)⟩

variable [Fact LeftRightMulIsDoubleCover] (h𝒜 : 𝒜.IsAdmissible) (hF : DistControlledTreeFamily (N := p.numWords) (k := k) D B₀ n par ch g z pt att vx χ0 χv)
  (hadm : ∀ x ∈ D, (MomentDistControlledDependence.treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).IsAdmissible 𝒟 ε₀)
  (hx₀ : x₀ ∈ D) (hU : CutoffControlledNeighbourhood 𝒜 C D ch pt x₀ U)
  (hG : ∀ θ, ∀ x ∈ U, G x θ → θ ∈ K ∧ (MomentDistControlledDependence.treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).IsParentCompatible σ as ∧
    ∀ i, ((MomentDistControlledDependence.treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).localModel 𝒟.metric C (σ.chartIndex i) (as i)).innerCutoff (θ.2 i).1 ≠ 0)
  (hRK : ∀ θ ∈ K, ∀ i, ‖(θ.2 i).1‖ ≤ RK) (hσ : σ.IsAdmissible) (hl0 : 0 < l0)
  (hlam : ∀ θ ∈ K, ∀ i, l0 ≤ (θ.2 i).2.1 ∧ (θ.2 i).2.1 ≤ l1)
include h𝒜 hF hadm hx₀ hU hG hRK hσ hl0 hlam

theorem boundedWithLinearDistBoundWhere_nodeFactor (i : Fin σ.numNodes) : BoundedWithLinearDistBoundWhere U G (fun x θ =>
    ((MomentDistControlledDependence.treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).localModel 𝒟.metric C (σ.chartIndex i) (as i)).frame.volumeDensity (θ.2 i).1 / (θ.2 i).2.1 ^ 5 *
      (1 - smoothStepDown 1 2 (σ.bound * ((MomentDistControlledDependence.treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).localModel 𝒟.metric C (σ.chartIndex i) (as i)).energySpread (θ.2 i).1 (θ.2 i).2.1)) *
      smoothStepDown (1 / 4) (1 / 2) ((MomentDistControlledDependence.treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).scaleRatio σ as θ i) *
      unitBallBump (σ.bound⁻¹ • (MomentDistControlledDependence.treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).parentInverseChart 𝒟.metric C σ as θ i ((MomentDistControlledDependence.treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).footPoint σ as θ i)) *
      smoothStepDown (ε₀ / 4) (ε₀ / 2) ((MomentDistControlledDependence.treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).neckEnergy 𝒟.metric C σ as θ i)) := by
  have hN : 1 ≤ σ.bound := hσ.1
  have hN0 : 0 < σ.bound := one_pos.trans_le hN
  have hyi := boundedWithLinearDistBoundWhere_basePoint h𝒜 hF hadm hx₀ hU hG hRK i
  have hOi := localModelControlledAt_basePoint hG i
  have hK : ∀ θ, ∀ x ∈ U, G x θ → l0 ≤ (θ.2 i).2.1 ∧ (θ.2 i).2.1 ≤ l1 :=
    fun θ x hx q => hlam θ (hG θ x hx q).1 i
  obtain ⟨R1⟩ := nonempty_densityAtomDecomposition_localModel h𝒜 C hF hadm hx₀ hU (σ.chartIndex i) (as i) hOi hyi (lam := fun θ => (θ.2 i).2.1) hl0
    (fun θ x hx q => (hK θ x hx q).1) (fun θ x hx q => (hK θ x hx q).2)
  obtain ⟨R2⟩ := nonempty_densityAtomDecomposition_localModel h𝒜 C hF hadm hx₀ hU (σ.chartIndex i) (as i) hOi hyi (lam := fun θ => σ.bound * (θ.2 i).2.1)
    (l1 := σ.bound * l1) hl0 (fun θ x hx q => (hK θ x hx q).1.trans (le_mul_of_one_le_left (hl0.le.trans
      (hK θ x hx q).1) hN)) (fun θ x hx q => mul_le_mul_of_nonneg_left (hK θ x hx q).2 hN0.le)
  have hpl : ∀ θ, ∀ x ∈ U, G x θ → min l0 1 ≤ BubbleTree.parentScale σ θ i ∧ BubbleTree.parentScale σ θ i ≤ max l1 1 :=
    fun θ x hx q => parentScale_mem_Icc_of_scale_mem_Icc (hlam θ (hG θ x hx q).1) i
  obtain ⟨R3⟩ := nonempty_densityAtomDecomposition_localModel h𝒜 C hF hadm hx₀ hU (σ.chartIndex i) ((σ.parent i).bind as) (localModelControlledAt_footPoint hG hσ i)
    (boundedWithLinearDistBoundWhere_footPoint h𝒜 hF hadm hx₀ hU hG hRK i) (lam := fun θ => BubbleTree.parentScale σ θ i / σ.bound) (l0 := min l0 1 / σ.bound)
    (l1 := max l1 1 / σ.bound) (div_pos (lt_min hl0 one_pos) hN0)
    (fun θ x hx q => div_le_div_of_nonneg_right (hpl θ x hx q).1 hN0.le)
    (fun θ x hx q => div_le_div_of_nonneg_right (hpl θ x hx q).2 hN0.le)
  have hvol := (boundedWithLinearDistBoundWhere_localModelFrame h𝒜 C hF hadm hx₀ hU (σ.chartIndex i) (as i) hOi hyi).2.1
  have h5 : BoundedWithLinearDistBoundWhere U G (fun (_ : StandardInnerSpace d) (θ : σ.ParameterSpace r s) => ((θ.2 i).2.1 ^ 5)⁻¹) :=
    boundedWithLinearDistBoundWhere_inv_of_le (pow_pos hl0 5) fun θ x hx q => pow_le_pow_left₀ hl0.le (hK θ x hx q).1 5
  obtain ⟨Kb, Cbump, hKb, -, -⟩ := exists_linearDistBound_unitBallBump_mul (ψ := fun _ => 1) contDiff_const
  simp only [mul_one] at hKb
  have hbmp := BoundedWithLinearDistBoundWhere.comp_of_linearDistBound ((boundedWithLinearDistBoundWhere_const (σ.bound⁻¹ : ℝ)).smul (boundedWithLinearDistBoundWhere_parentInverseChart h𝒜 hF hadm hx₀ hU hG hRK hσ hl0 hlam i)) hKb
  have hcr : BoundedWithLinearDistBoundWhere U G (fun x θ => smoothStepDown (1 / 4) (1 / 2)
      ((MomentDistControlledDependence.treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).scaleRatio σ as θ i)) :=
    (boundedWithLinearDistBoundWhere_of_forall_norm_le (f := fun θ => smoothStepDown (1 / 4) (1 / 2)
      ((MomentDistControlledDependence.treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x₀).scaleRatio σ as θ i)) 1
      fun θ x hx q => norm_smoothStepDown_le_one _ _ _).congr_of_forall_eq fun θ x hx q => rfl
  refine (((((hvol.mul h5).mul ((boundedWithLinearDistBoundWhere_const 1).sub (((boundedWithLinearDistBoundWhere_const σ.bound).mul R1.boundedWithLinearDistBoundWhere_energySpread).smoothStepDown_comp 1 2))).mul hcr).mul
    hbmp).mul ((R3.boundedWithLinearDistBoundWhere_localMass.sub R2.boundedWithLinearDistBoundWhere_localMass).smoothStepDown_comp (ε₀ / 4) (ε₀ / 2))).congr_of_forall_eq fun θ x hx q => ?_
  simp only [div_eq_mul_inv]
  rfl

end MonopoleEquations.WeightDistControl
