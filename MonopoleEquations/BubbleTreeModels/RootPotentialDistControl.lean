import MonopoleEquations.BubbleTreeModels.CutoffSupportBounds
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion NNReal ENNReal
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.MomentDistControlledDependence

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}
  {𝒟 : DeformationPath B}

theorem exists_isBoundedDistControlledOn_rootPotential_and_field (hS : StandingHypotheses 𝒟) (p : ThickeningChoice 𝒜 r s V) {ε₀ : ℝ} {k : ℕ} {d : ℕ} {D : Set (StandardInnerSpace d)} {B₀ : B.EquivalentOffFinite}
    {n : ℕ} {par : Fin n → Option (Fin n)} {ch : Fin n → Fin 𝒜.numCharts} {g : Fin n → RealFourSpace → GaugeAmbientAlgebra r s}
    {z : StandardInnerSpace d → StabilizedConfiguration 𝒜 r s V p.numWords} {pt : StandardInnerSpace d → Fin n → X} {att : StandardInnerSpace d → Fin n → RealFourSpace} {vx : StandardInnerSpace d → Fin n → TwoChartConnection r s}
    {χ0 : StandardInnerSpace d → Fin k → ThickenedTargetSpace 𝒜 V p.numWords} {χv : StandardInnerSpace d → Fin k → Fin n → RealFourSpace → V}
    (hF : DistControlledTreeFamily D B₀ n par ch g z pt att vx χ0 χv)
    (hadm : ∀ x ∈ D, (treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).IsAdmissible 𝒟 ε₀) {x₀ : StandardInnerSpace d} (hx₀ : x₀ ∈ D)
    (a : Fin 𝒜.numCharts) (j : Fin k) {H : Set RealFourSpace} (hH : IsCompact H) (hHU : H ⊆ 𝒜.chartTarget a) :
    ∃ ε > 0, ∃ MA Mu, IsBoundedDistControlledOn (D ∩ ball x₀ ε) H (fun x w => coordinatePotential ((𝒟.metric (z x).time).frame a) ((z x).configuration.potential a) w) MA ∧
      IsBoundedDistControlledOn (D ∩ ball x₀ ε) H (fun x w => (χ0 x j).1 a w) Mu := by
  obtain ⟨Cf, hCf⟩ := hF.exists_dist_le_mul_dist_finiteData
  have hτ := abs_fst_sub_le_of_dist_controlled_prod hCf
  have ht := abs_sub_le_one_of_mem_inter_ball hτ hx₀
  have hO : IsOpen (𝒜.chartTarget a) := (𝒜.chart a).open_target
  obtain ⟨Mco, hco⟩ := exists_isBoundedDistControlledOn_comp_time hO ((contDiffOn_frame_inverse 𝒟.metric 𝒟.isSmoothFamily_metric a).of_le (by simp)) hH hHU
    (U := D ∩ ball x₀ (min 1 (1 / (Cf + 1)))) (τ := fun x => (z x).time) (t₀ := (z x₀).time)
    (fun x hx x' hx' => hτ x hx.1 x' hx'.1) ht
  obtain ⟨MAr, hAr⟩ := exists_isBoundedDistControlledOn_ball_of_jets (hF.base_iteratedFDerivTwoDistBounded a).1 hO (fun x hx =>
    (((hadm x hx).isSolution.isSmoothConfiguration.isConnection.smooth a).of_le (by simp))) hH hHU hx₀
  obtain ⟨Mu, hu⟩ := exists_isBoundedDistControlledOn_ball_of_jets ((hF.base_iteratedFDerivTwoDistBounded a).2.2 j) hO (fun x hx =>
    ((((hadm x hx).component_mem j).1.1.1.1 a).of_le (by simp))) hH hHU hx₀
  have hsub : D ∩ ball x₀ (min 1 (1 / (Cf + 1))) ⊆ D ∩ ball x₀ 1 :=
    inter_subset_inter_right _ (ball_subset_ball (min_le_left _ _))
  refine ⟨min 1 (1 / (Cf + 1)), lt_min one_pos (by positivity), _, Mu,
    isBoundedDistControlledOn_bilinear (cotangentTensorMapCLM (InfinitesimalGaugeAlgebra r s)) hco (hAr.mono hsub le_rfl le_rfl), hu.mono hsub le_rfl le_rfl⟩

end MonopoleEquations.MomentDistControlledDependence
