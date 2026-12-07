import MonopoleEquations.BubbleTreeModels.ChartPairingLocalBound
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion NNReal ENNReal
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.MomentDistControlledDependence

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}
  {𝒟 : DeformationPath B}

theorem exists_nhds_abs_evalSampleFunctional_fst_snd_sub_le (p : ThickeningChoice 𝒜 r s V) {ε₀ : ℝ} {k : ℕ} (C : ChartCutoffs 𝒜) {d : ℕ} {D : Set (StandardInnerSpace d)} {B₀ : B.EquivalentOffFinite}
    {n : ℕ} {par : Fin n → Option (Fin n)} {ch : Fin n → Fin 𝒜.numCharts} {g : Fin n → RealFourSpace → GaugeAmbientAlgebra r s}
    {z : StandardInnerSpace d → StabilizedConfiguration 𝒜 r s V p.numWords} {pt : StandardInnerSpace d → Fin n → X} {att : StandardInnerSpace d → Fin n → RealFourSpace} {vx : StandardInnerSpace d → Fin n → TwoChartConnection r s}
    {χ0 : StandardInnerSpace d → Fin k → ThickenedTargetSpace 𝒜 V p.numWords} {χv : StandardInnerSpace d → Fin k → Fin n → RealFourSpace → V}
    (hF : DistControlledTreeFamily D B₀ n par ch g z pt att vx χ0 χv) (x₀ : StandardInnerSpace d)
    (σ : BubbleTreeShape 𝒜) (as : Fin σ.numNodes → Option (Fin n)) (j : Fin k) (c : LinearCoordinate σ V p.numWords) (m : Fin p.numWords)
    (hc : c = .fstCoord m ∨ c = .sndCoord m) :
    ∃ U ∈ 𝓝[D] x₀, ∃ L : ℝ, ∀ x ∈ U, ∀ x' ∈ U, ∀ θ : σ.ParameterSpace r s,
      |(treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).evalSampleFunctional 𝒟.metric C σ as θ j c -
        (treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x').evalSampleFunctional 𝒟.metric C σ as θ j c| ≤ L * dist x x' := by
  obtain ⟨Cf, hCf⟩ := hF.exists_dist_le_mul_dist_finiteData
  refine ⟨D, self_mem_nhdsWithin, Cf, fun x hx x' hx' θ => ?_⟩
  have e := hCf.dist_le_mul x hx x' hx'
  have h1 : dist (χ0 x j).2 (χ0 x' j).2 ≤ Cf * dist x x' := by
    refine le_trans ?_ e
    rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
    refine le_trans ?_ (le_max_right _ _)
    refine le_trans ?_ (le_max_right _ _)
    refine le_trans ?_ (le_max_right _ _)
    refine le_trans ?_ (le_max_left _ _)
    exact dist_le_pi_dist (fun j => (χ0 x j).2) (fun j => (χ0 x' j).2) j
  rw [Prod.dist_eq] at h1
  rcases hc with rfl | rfl
  · have h2 := (le_max_left _ _).trans h1
    rw [EuclideanSpace.dist_eq] at h2
    refine le_trans ?_ h2
    rw [← Real.dist_eq]
    exact (Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i => dist ((χ0 x j).2.1 i) ((χ0 x' j).2.1 i) ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ m))).trans_eq' (by rw [Real.sqrt_sq dist_nonneg]; rfl)
  · have h2 := (le_max_right _ _).trans h1
    rw [EuclideanSpace.dist_eq] at h2
    refine le_trans ?_ h2
    rw [← Real.dist_eq]
    exact (Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i => dist ((χ0 x j).2.2 i) ((χ0 x' j).2.2 i) ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ m))).trans_eq' (by rw [Real.sqrt_sq dist_nonneg]; rfl)

theorem exists_nonneg_norm_le_of_isCompact {Θ W : Type} [TopologicalSpace Θ] [SeminormedAddCommGroup W] {K : Set Θ} (hK : IsCompact K)
    {f : Θ → W} (hf : Continuous f) : ∃ M, 0 ≤ M ∧ ∀ θ ∈ K, ‖f θ‖ ≤ M := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨max M 0, le_max_right _ _, fun θ hθ => (hM θ hθ).trans (le_max_left _ _)⟩

end MonopoleEquations.MomentDistControlledDependence
