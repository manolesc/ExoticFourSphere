import MonopoleEquations.BubbleTreeModels.MomentIntegralDistBound
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion NNReal ENNReal
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.MomentDistControlledDependence

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}
  {𝒟 : DeformationPath B}

theorem exists_dist_momentFunctional_le_mul_dist (hB : GaugeEquivalentOffFinite B B) (hS : StandingHypotheses 𝒟) (hTC : ContinuousWeightDensityOnTree) (hCB : SampleFunctionalsBounded) (hH : ExistsInvariantMeasuresAndCutoffs) (h1 : WeightSupportLocallyUniformlyCompact)
    (h2 : WeightLocallyDistControlled) (h3 : MomentCoordinateLocallyDistBounded) (h4 : SampleFunctionalLocallyDistControlled) (p : ThickeningChoice 𝒜 r s V) {ε₀ : ℝ} (hε : 0 < ε₀) {k : ℕ} (C : ChartCutoffs 𝒜)
    (H : InvariantProbabilityMeasures r s) {d : ℕ} {D : Set (StandardInnerSpace d)} {B₀ : B.EquivalentOffFinite} {n : ℕ} {par : Fin n → Option (Fin n)}
    {ch : Fin n → Fin 𝒜.numCharts} {g : Fin n → RealFourSpace → GaugeAmbientAlgebra r s} {z : StandardInnerSpace d → StabilizedConfiguration 𝒜 r s V p.numWords} {pt : StandardInnerSpace d → Fin n → X}
    {att : StandardInnerSpace d → Fin n → RealFourSpace} {vx : StandardInnerSpace d → Fin n → TwoChartConnection r s} {χ0 : StandardInnerSpace d → Fin k → ThickenedTargetSpace 𝒜 V p.numWords}
    {χv : StandardInnerSpace d → Fin k → Fin n → RealFourSpace → V} (hF : DistControlledTreeFamily D B₀ n par ch g z pt att vx χ0 χv)
    (hadm : ∀ x ∈ D, (treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).IsAdmissible 𝒟 ε₀) {x₀ : StandardInnerSpace d} (hx₀ : x₀ ∈ D)
    (α : MomentFunctionalIndex 𝒜 r s V p.numWords) :
    ∃ L, ∃ U ∈ 𝓝[D] x₀, LipschitzOnWith L (fun y => (treeAt p.numWords k B₀ par ch z pt att vx χ0 χv y).momentFunctional 𝒟.metric C H ε₀ α) U := by
  have key := fun as : Fin α.shape.numNodes → Option (Fin n) =>
    exists_dist_integral_weight_smul_moments_le hB hS hTC hCB hH h1 h2 h3 h4 p hε C H hF hadm hx₀ α as
  choose U hU L hL using key
  set F : (Fin α.shape.numNodes → Option (Fin n)) → StandardInnerSpace d → MomentSpaceUpToOrder k α.numSampleFunctionals α.momentOrder := fun as y =>
    ∫ θ, (treeAt p.numWords k B₀ par ch z pt att vx χ0 χv y).weight 𝒟.metric C ε₀ α as θ •
      FrameSamples.moments α.momentOrder ((treeAt p.numWords k B₀ par ch z pt att vx χ0 χv y).samples 𝒟.metric C α as θ) ∂(α.shape.parameterMeasure H) with hFdef
  have e : (fun y => (treeAt p.numWords k B₀ par ch z pt att vx χ0 χv y).momentFunctional 𝒟.metric C H ε₀ α) =
      fun y => ∑ as, F as y := rfl
  obtain ⟨L', hL'⟩ := exists_nnreal_dist_controlled_of_dist_le (f := fun y => ∑ as, F as y)
    (U := ⋂ as, U as) (L := ∑ as, L as) (dist_sum_le_sum_mul Finset.univ F _ L fun as _ y hy y' hy' =>
      hL as y (mem_iInter.1 hy as) y' (mem_iInter.1 hy' as))
  rw [e]
  exact ⟨L', ⋂ as, U as, iInter_mem.2 hU, hL'⟩

theorem momentFunctional_distControlled_of_hypotheses (hTC : ContinuousWeightDensityOnTree) (hCB : SampleFunctionalsBounded) (hH : ExistsInvariantMeasuresAndCutoffs) (h1 : WeightSupportLocallyUniformlyCompact) (h2 : WeightLocallyDistControlled) (h3 : MomentCoordinateLocallyDistBounded)
    (h4 : SampleFunctionalLocallyDistControlled) (h5 : SectionCoordsLocallyDistControlled) : MomentFunctionalLocallyDistControlled := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ _ P 𝒜 B hB 𝒟 hS p ε₀ k C H hε d D B₀ n par ch g z pt att vx χ0 χv hF
  dsimp only
  intro hadm x₀ hx₀
  exact ⟨h5 r s V X P 𝒜 B hB 𝒟 hS p ε₀ k C d D B₀ n par ch g z pt att vx χ0 χv hε hF hadm x₀ hx₀,
    fun α => exists_dist_momentFunctional_le_mul_dist hB hS hTC hCB hH h1 h2 h3 h4 p hε C H hF hadm hx₀ α⟩

end MonopoleEquations.MomentDistControlledDependence
