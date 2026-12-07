import MonopoleEquations.BubbleTreeModels.TransitionIsometryInverse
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

theorem boundedWithLinearDistBoundWhere_vertexFrame_and_isometry [Fact LeftRightMulIsDoubleCover] (h𝒜 : 𝒜.IsAdmissible) (C : ChartCutoffs 𝒜)
    (hF : DistControlledTreeFamily (N := p.numWords) (k := k) D B₀ n par ch g z pt att vx χ0 χv)
    (hadm : ∀ x ∈ D, (MomentDistControlledDependence.treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).IsAdmissible 𝒟 ε₀) (hx₀ : x₀ ∈ D)
    (hU : CutoffControlledNeighbourhood 𝒜 C D ch pt x₀ U) (a : Fin 𝒜.numCharts) (v : Fin n)
    (hG : ∀ θ, ∀ x ∈ U, G x θ → chartExtendByZero 𝒜 a (C.innerCutoff a) (pt x v) ≠ 0) (y : StandardInnerSpace d → Θ → RealFourSpace) :
    BoundedWithLinearDistBoundWhere U G (fun x θ => (((MomentDistControlledDependence.treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).localModel 𝒟.metric C a (some v)).frame (y x θ)).inverse) ∧
    (∀ θ, ∀ x ∈ U, G x θ → ∀ u w, ‖(((MomentDistControlledDependence.treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).localModel 𝒟.metric C a (some v)).frame u).inverse w‖ = ‖w‖) ∧
    (∀ θ, ∀ x ∈ U, G x θ → ∀ u, ((MomentDistControlledDependence.treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).localModel 𝒟.metric C a (some v)).frame.volumeDensity u = 1) := by
  obtain ⟨S, hS, hSo, hm, -⟩ := hU.cutoff_controlled v a
  have hmem : ∀ θ, ∀ x ∈ U, G x θ → 𝒜.chart (ch v) (pt x v) ∈ 𝒜.overlap (ch v) a :=
    fun θ x hx q => hSo (hm x hx (hG θ x hx q))
  refine ⟨((boundedWithLinearDistBoundWhere_vertexChart_point hF hadm hx₀ hU.subset_inter_ball v).comp_contDiffOn (h𝒜.isOpen_overlap _ _)
      ((contDiffOn_inverse_leftRightMulCLM_liftedTransition (B₀ := B₀) a (ch v) h𝒜).of_le (by simp)) hS hSo
      fun θ x hx q => hm x hx (hG θ x hx q)).congr_of_forall_eq fun θ x hx q => rfl, fun θ x hx q u w => ?_,
    fun θ x hx q u => ?_⟩
  · exact norm_inverse_apply_of_isometry (norm_leftRightMulCLM_liftedTransition_and_det_eq_one (B₀ := B₀) (hmem θ x hx q)).1 w
  · show |(leftRightMulCLM (1 * (B₀.1.liftedTransition (ch v) a (𝒜.chart (ch v) (pt x v))).1)
      (1 * (B₀.1.liftedTransition (ch v) a (𝒜.chart (ch v) (pt x v))).2.1)).det|⁻¹ = 1
    rw [(norm_leftRightMulCLM_liftedTransition_and_det_eq_one (B₀ := B₀) (hmem θ x hx q)).2]; simp

theorem nonempty_densityAtomDecomposition_vertex [Fact LeftRightMulIsDoubleCover] (h𝒜 : 𝒜.IsAdmissible) (C : ChartCutoffs 𝒜)
    (hF : DistControlledTreeFamily (N := p.numWords) (k := k) D B₀ n par ch g z pt att vx χ0 χv)
    (hadm : ∀ x ∈ D, (MomentDistControlledDependence.treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).IsAdmissible 𝒟 ε₀) (hx₀ : x₀ ∈ D)
    (hU : CutoffControlledNeighbourhood 𝒜 C D ch pt x₀ U) (a : Fin 𝒜.numCharts) (v : Fin n)
    (hG : ∀ θ, ∀ x ∈ U, G x θ → chartExtendByZero 𝒜 a (C.innerCutoff a) (pt x v) ≠ 0) {y : StandardInnerSpace d → Θ → RealFourSpace} {lam : Θ → ℝ}
    (hy : BoundedWithLinearDistBoundWhere U G y) {l0 l1 : ℝ} (hl0 : 0 < l0) (hlam : ∀ θ, ∀ x ∈ U, G x θ → l0 ≤ lam θ)
    (hlam1 : ∀ θ, ∀ x ∈ U, G x θ → lam θ ≤ l1) :
    Nonempty (DensityAtomDecomposition (fun x => (MomentDistControlledDependence.treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).localModel 𝒟.metric C a (some v)) U G y lam) := by
  classical
  obtain ⟨hFr, hiso, -⟩ := boundedWithLinearDistBoundWhere_vertexFrame_and_isometry h𝒜 C hF hadm hx₀ hU a v hG y
  obtain ⟨My, -, hMy⟩ := hy.exists_norm_le
  have hQ : IsCompact (closedBall (0 : RealFourSpace) (My + 2 * l1)) := isCompact_closedBall _ _
  obtain ⟨h0, h1⟩ := boundedWithLinearDistBoundWhere_and_fderiv_of_isCompact (hF.bubble_iteratedFDerivTwoDistBounded v).2.1 isOpen_univ hQ (subset_univ _) hx₀
    ((hadm x₀ hx₀).bubble_isInstanton v).contDiff_potential.contDiffOn hU.subset_inter_ball
  have hen := boundedWithLinearDistBoundWhere_antiSelfDualEnergyDensity (E := fun _ => ContinuousLinearMap.id ℝ RealFourSpace) isOpen_univ contDiffOn_const
    (fun _ _ => ⟨ContinuousLinearEquiv.refl ℝ RealFourSpace, rfl⟩) hQ (subset_univ _) (τ := fun _ => 0) (boundedWithLinearDistBoundWhere_const _)
    h0 h1 fun x hx u _ => (((hadm x (hU.subset_inter_ball hx).1).bubble_isInstanton v).contDiff_potential.differentiable (by simp)) u
  refine ⟨⟨Fin n, inferInstance, fun x u => (vx x v).energyDensity u,
      fun c x _ => if par c = some v then (MomentDistControlledDependence.treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).descendantEnergy c else 0,
      fun c x _ => att x c,
      closedBall 0 (My + 2 * l1), l0, hl0, hlam, ?_, hQ, ?_, hen, ?_, ?_, ?_, hFr, hy⟩⟩
  · intro θ x hx q φ
    simp only [BubbleTree.localModel, MomentDistControlledDependence.treeAt]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases h : par c = some v <;> simp [h]
  · intro x hx
    have hs := BubbleTreeContinuity.contDiffOn_fieldStrength (Frame.isSmoothOn_flat isOpen_univ) ((hadm x (hU.subset_inter_ball hx).1).bubble_isInstanton v).contDiff_potential.contDiffOn
    exact ((antiSelfDualComponents (InfinitesimalGaugeAlgebra r s)).continuous.comp (continuousOn_univ.1 hs.continuousOn)).norm.pow 2
  · intro θ x hx q u hu hlt
    exfalso
    apply hu
    have hl := hlam θ x hx q
    have hl1 := hlam1 θ x hx q
    have hpos : 0 < lam θ := hl0.trans_le hl
    rw [norm_smul, hiso θ x hx q, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hpos), inv_mul_lt_iff₀ hpos] at hlt
    rw [mem_closedBall_zero_iff]
    have := norm_le_norm_sub_add u (y x θ)
    linarith [hMy θ x hx q]
  · intro c
    by_cases h : par c = some v
    · simpa [h] using boundedWithLinearDistBoundWhere_subtreeEnergy (G := G) hF hx₀ hU.subset_inter_ball c
    · simpa [h] using boundedWithLinearDistBoundWhere_const (W := ℝ) (U := U) (G := G) (0 : ℝ)
  · intro c
    exact (boundedWithLinearDistBoundWhere_attachment hF hx₀ hU.subset_inter_ball c).mono subset_rfl fun x θ _ q => q.1

end MonopoleEquations.WeightDistControl
