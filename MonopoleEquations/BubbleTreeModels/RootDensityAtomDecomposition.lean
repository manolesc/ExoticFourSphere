import MonopoleEquations.BubbleTreeModels.TreeParameterBounds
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

theorem boundedWithLinearDistBoundWhere_rootFrame (h𝒜 : 𝒜.IsAdmissible) (C : ChartCutoffs 𝒜) (hF : DistControlledTreeFamily (N := p.numWords) (k := k) D B₀ n par ch g z pt att vx χ0 χv)
    (hx₀ : x₀ ∈ D) (hU : U ⊆ D ∩ ball x₀ 1) (a : Fin 𝒜.numCharts) {y : StandardInnerSpace d → Θ → RealFourSpace} (hy : BoundedWithLinearDistBoundWhere U G y)
    (hyQ : ∀ θ, ∀ x ∈ U, G x θ → y x θ ∈ tsupport (C.innerCutoff a)) :
    BoundedWithLinearDistBoundWhere U G (fun x θ => (((MomentDistControlledDependence.treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).localModel 𝒟.metric C a none).frame (y x θ)).inverse) ∧
    BoundedWithLinearDistBoundWhere U G (fun x θ => ((MomentDistControlledDependence.treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).localModel 𝒟.metric C a none).frame.volumeDensity (y x θ)) := by
  have hinv : ∀ q ∈ (univ : Set ℝ) ×ˢ 𝒜.chartTarget a, ((𝒟.metric q.1).frame a q.2).IsInvertible :=
    fun q hq => ((𝒟.metric q.1).frame_isSmoothOn a).isInvertible q.2 hq.2
  have hQ := BubbleTreeContinuity.isCompact_tsupport_innerCutoff C a
  have hQU := (BubbleTreeContinuity.tsupport_innerCutoff_subset_outerCutoff C a).trans (C.hasCompactSupport_outerCutoff a).2
  have hτ : BoundedWithLinearDistBoundWhere U G (fun x _ => (z x).time) := boundedWithLinearDistBoundWhere_time hF hx₀ hU
  exact ⟨BoundedWithLinearDistBoundWhere.comp_prod_contDiffOn (Φ := fun q : ℝ × RealFourSpace => ((𝒟.metric q.1).frame a q.2).inverse) (h𝒜.isOpen_chartTarget a)
      ((contDiffOn_inverse (E := fun q : ℝ × RealFourSpace => (𝒟.metric q.1).frame a q.2) (𝒟.isSmoothFamily_metric a) hinv).of_le (by simp)) hQ hQU hτ hy hyQ,
    BoundedWithLinearDistBoundWhere.comp_prod_contDiffOn (Φ := fun q : ℝ × RealFourSpace => Frame.volumeDensity (fun u => (𝒟.metric q.1).frame a u) q.2) (h𝒜.isOpen_chartTarget a)
      ((contDiffOn_volumeDensity (E := fun q : ℝ × RealFourSpace => (𝒟.metric q.1).frame a q.2) (h𝒜.isOpen_chartTarget a) (𝒟.isSmoothFamily_metric a) hinv).of_le (by simp))
      hQ hQU hτ hy hyQ⟩

theorem nonempty_densityAtomDecomposition_root (h𝒜 : 𝒜.IsAdmissible) (C : ChartCutoffs 𝒜) (hF : DistControlledTreeFamily (N := p.numWords) (k := k) D B₀ n par ch g z pt att vx χ0 χv)
    (hadm : ∀ x ∈ D, (MomentDistControlledDependence.treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).IsAdmissible 𝒟 ε₀) (hx₀ : x₀ ∈ D)
    (hU : CutoffControlledNeighbourhood 𝒜 C D ch pt x₀ U) (a : Fin 𝒜.numCharts)
    {y : StandardInnerSpace d → Θ → RealFourSpace} {lam : Θ → ℝ} (hy : BoundedWithLinearDistBoundWhere U G y) (hyQ : ∀ θ, ∀ x ∈ U, G x θ → y x θ ∈ tsupport (C.innerCutoff a))
    {l0 : ℝ} (hl0 : 0 < l0) (hlam : ∀ θ, ∀ x ∈ U, G x θ → l0 ≤ lam θ) :
    Nonempty (DensityAtomDecomposition (fun x => (MomentDistControlledDependence.treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).localModel 𝒟.metric C a none) U G y lam) := by
  classical
  have hinv : ∀ q ∈ (univ : Set ℝ) ×ˢ 𝒜.chartTarget a, ((𝒟.metric q.1).frame a q.2).IsInvertible :=
    fun q hq => ((𝒟.metric q.1).frame_isSmoothOn a).isInvertible q.2 hq.2
  have hOU : IsOpen (𝒜.chartTarget a) := h𝒜.isOpen_chartTarget a
  have hsm : ∀ x ∈ U, ContDiffOn ℝ ∞ ((z x).configuration.potential a) (𝒜.chartTarget a) := fun x hx =>
    (hadm x (hU.subset_inter_ball hx).1).isSolution.isSmoothConfiguration.isConnection.smooth a
  obtain ⟨h0, h1⟩ := boundedWithLinearDistBoundWhere_and_fderiv_of_isCompact (hF.base_iteratedFDerivTwoDistBounded a).1 hOU (C.hasCompactSupport_outerCutoff a).1 (C.hasCompactSupport_outerCutoff a).2 hx₀
    ((hadm x₀ hx₀).isSolution.isSmoothConfiguration.isConnection.smooth a) hU.subset_inter_ball
  have hτ : BoundedWithLinearDistBoundWhere U (fun _ (u : RealFourSpace) => u ∈ tsupport (C.outerCutoff a)) (fun x _ => (z x).time) := boundedWithLinearDistBoundWhere_time hF hx₀ hU.subset_inter_ball
  have hen := boundedWithLinearDistBoundWhere_antiSelfDualEnergyDensity (E := fun q : ℝ × RealFourSpace => (𝒟.metric q.1).frame a q.2) hOU (𝒟.isSmoothFamily_metric a) hinv (C.hasCompactSupport_outerCutoff a).1 (C.hasCompactSupport_outerCutoff a).2
    hτ h0 h1 fun x hx u hu => ((hsm x hx).contDiffAt (hOU.mem_nhds ((C.hasCompactSupport_outerCutoff a).2 hu))).differentiableAt (by simp)
  have hu : BoundedWithLinearDistBoundWhere U (fun _ (u : RealFourSpace) => u ∈ tsupport (C.outerCutoff a)) (fun _ u => u) := by
    obtain ⟨R, hR⟩ := (C.hasCompactSupport_outerCutoff a).1.isBounded.subset_closedBall 0
    exact boundedWithLinearDistBoundWhere_of_forall_norm_le R fun u x _ hu => mem_closedBall_zero_iff.1 (hR hu)
  have hvol := BoundedWithLinearDistBoundWhere.comp_prod_contDiffOn (Φ := fun q : ℝ × RealFourSpace => Frame.volumeDensity (fun u => (𝒟.metric q.1).frame a u) q.2) hOU
    ((contDiffOn_volumeDensity (E := fun q : ℝ × RealFourSpace => (𝒟.metric q.1).frame a q.2) hOU (𝒟.isSmoothFamily_metric a) hinv).of_le (by simp))
    (C.hasCompactSupport_outerCutoff a).1 (C.hasCompactSupport_outerCutoff a).2 hτ hu fun u _ _ hu => hu
  have hrt : BoundedWithLinearDistBoundWhere U (fun _ (u : RealFourSpace) => u ∈ tsupport (C.outerCutoff a)) (fun _ u => C.outerCutoff a u) :=
    boundedWithLinearDistBoundWhere_of_forall_norm_le 1 fun u _ _ _ => by rw [Real.norm_eq_abs, abs_of_nonneg (C.cutoffs_nonneg_le_one a u).2.2.1]; exact (C.cutoffs_nonneg_le_one a u).2.2.2
  refine ⟨⟨Fin n, inferInstance,
      fun x u => C.outerCutoff a u * antiSelfDualEnergyDensity ((𝒟.metric (z x).time).frame a) ((z x).configuration.potential a) u * ((𝒟.metric (z x).time).frame a).volumeDensity u,
      fun c x _ => if par c = none then
        (MomentDistControlledDependence.treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).descendantEnergy c * chartExtendByZero 𝒜 a (C.outerCutoff a) (pt x c) else 0,
      fun c x _ => 𝒜.chart a (pt x c), tsupport (C.outerCutoff a), l0, hl0, hlam, ?_, (C.hasCompactSupport_outerCutoff a).1, ?_,
      (hrt.mul hen).mul hvol, ?_, ?_, ?_, (boundedWithLinearDistBoundWhere_rootFrame h𝒜 C hF hx₀ hU.subset_inter_ball a hy hyQ).1, hy⟩⟩
  · intro θ x hx q φ
    simp only [BubbleTree.localModel, MomentDistControlledDependence.treeAt]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases h1 : par c = none <;> by_cases h2 : pt x c ∈ (𝒜.chart a).source <;> simp [h1, h2, chartExtendByZero] <;> ring
  · intro x hx
    have he := (𝒟.metric (z x).time).frame_isSmoothOn a
    refine continuous_iff_continuousAt.2 fun u => ?_
    simp only [mul_assoc]
    refine BubbleTreeContinuity.continuousAt_comp_smul_of_mem_tsupport (C.contDiff_innerCutoff_outerCutoff a).2.continuous continuousAt_id fun hu => ?_
    have hu := he.isOpen.mem_nhds ((C.hasCompactSupport_outerCutoff a).2 hu)
    exact (((antiSelfDualComponents (InfinitesimalGaugeAlgebra r s)).continuous.continuousAt.comp
      ((BubbleTreeContinuity.contDiffOn_fieldStrength he (hsm x hx)).continuousOn.continuousAt hu)).norm.pow 2).mul
        (he.contDiffOn_volumeDensity.continuousOn.continuousAt hu)
  · intro θ x hx q u hu _
    simp [image_eq_zero_of_notMem_tsupport hu]
  · intro c
    obtain ⟨-, -, -, -, hgbl⟩ := hU.outerCutoff_controlled c a
    by_cases h : par c = none
    · simpa [h] using (boundedWithLinearDistBoundWhere_subtreeEnergy hF hx₀ hU.subset_inter_ball c).mul (hgbl G)
    · simpa [h] using boundedWithLinearDistBoundWhere_const (W := ℝ) (U := U) (G := G) (0 : ℝ)
  · intro c
    refine boundedWithLinearDistBoundWhere_chart_point_of_ne_zero h𝒜 hF hadm hx₀ hU.subset_inter_ball c a (hU.outerCutoff_controlled c a) fun θ x hx q => ?_
    have := q.2
    by_cases h : par c = none
    · simp only [h, if_true] at this; exact right_ne_zero_of_mul this
    · simp [h] at this

end MonopoleEquations.WeightDistControl
