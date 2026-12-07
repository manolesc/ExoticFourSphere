import MonopoleEquations.ThinTubeGluing.SolutionCount
import MonopoleEquations.ConnectionsAndCurvature.AssociatedBundleStructure
import MonopoleEquations.ConnectionsAndCurvature.LocalConfigurationsAndPullback
import MonopoleEquations.BubblingCompactness.LocalConfigurationEnergy
import MonopoleEquations.GaugeRepresentations.ExplicitMomentMaps
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace LocalSolutionFamilies

structure ModelGluingData (δ₀ : ℝ) (n : RepresentationSpace → RankTwoGaugeAlgebra) (θ₀ δ₂ δc K R₁ R₂ : ℝ) (e : ℂ → BoundedPolynomialMap) (θe Rc : ℝ) (I : Type)
    (y : I → Fin 4 → ℝ) (z c' : I → ℂ → FieldSpace) (J r θ' ρ₀ ρ₁ θ₁ : ℝ) (Z : I → ℂ → FieldSpace)
    (w : I → ℂ → MatterSpace → EquationSpace) : Prop where
  orbit_tube : OrbitTubularNeighborhood δ₀ n
  tolerance_pos_le_half : 0 < θ₀ ∧ θ₀ ≤ 1 / 2
  closeness_width_pos : 0 < δ₂
  near_radius_pos_le_tolerance : 0 < δc ∧ δc ≤ θ₀
  radii_ordered : 2 ≤ R₁ ∧ R₁ ≤ R₂ ∧ R₂ + 4 ≤ Rc
  model_solution_enumeration : ModelSolutionEnumeration R₁ R₂ e (2 * δ₂) δc Rc I y z c'
  nonempty_index : Nonempty I
  perturbation_size_bounds : 0 ≤ θe ∧ θe ≤ θ₀ ∧ θe ≤ 1 / 4 ∧ θe ^ 2 * (∫ u in {u : ℂ | ‖threeHalvesPow u‖ ≤ R₂}, branchedCoverMetric.volumeDensity u) ≤ 1 / 4
  cutoff_jetBoundedBy : JetBoundedBy 12 (fun _ => θe) (fibreCutoffPolynomial e)
  cutoff_admissible : AnnularEquivariantPerturbation R₁ R₂ (fibreCutoffPolynomial e)
  model_cutoff : ∀ i, CutoffModelSolution e (y i) δc Rc θe ρ₁ (z i) (Z i) (w i)
  cutRadius_add_two_le_boxRadius : Rc + 2 ≤ J
  closeness_radii_pos : 0 < r ∧ 0 < θ' ∧ θ' ≤ r / 2
  tube_length_bounds : J + 1 ≤ ρ₁ ∧ ρ₀ + 1 ≤ ρ₁ ∧ Rc ≤ ρ₁ ∧ R₁ + 2 ≤ ρ₁
  mesh_bound_pos : 0 < θ₁ ∧ θ₁ ≤ θ' ∧ θ₁ ≤ 1 / (ρ₁ + 1)
  index_eq_of_isGaugeNearModel : ∀ (c : RealFourSpace → FieldSpace) i j, ContDiffOn ℝ ∞ c (tube J) → IsGaugeNearModel J r c (z i) → IsGaugeNearModel J r c (z j) → i = j
  irreducible_regular_of_isGluedSolution : ∀ i, ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
    [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜)
    (S : ConformalStructureData B) (Ω : Set X) (L : DeckLattice) (ρ : ℝ) (T : TubeCoveringChart S.metric Ω L ρ),
    ConnectedSpace X → B.deformationPair.index S.metric.frameGeometry = 0 → ∀ lam Xp H c₀ z₁,
    T.IsGluedSolution n lam Xp θ₀ Rc J θ' e (y i) (z i) H c₀ z₁ → S.metric.HasTrivialStabilizer z₁ ∧ S.metric.IsRegular firstRepCouplings (S.pinnedPerturbation n 1 lam + Xp) z₁
  isGaugeEquivalent_of_isGluedSolution : ∀ i, ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
    [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜)
    (S : ConformalStructureData B) (Ω : Set X) (L : DeckLattice) (ρ : ℝ) (T : TubeCoveringChart S.metric Ω L ρ),
    ConnectedSpace X → ∀ lam Xp H c₀ z₁, T.IsGluedSolution n lam Xp θ₀ Rc J θ' e (y i) (z i) H c₀ z₁ →
    ∀ c, S.metric.IsPerturbedSolution firstRepCouplings 0 (S.pinnedPerturbation n 1 lam + Xp) c → IsUnitaryGaugeOver c₀ c (T.farZone (Rc - 1)) δc →
    JetNormLeOn (box 4 J) 9 θ' (fieldGaugeTransform branchedCoverMetric.orthonormalFrame (fun x => star (H x)) (T.pullbackConfig c) - pullback (z i)) → S.metric.IsGaugeEquivalent z₁ c
  isBoundedTubeZero_of_isPerturbedSolution : ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
    [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜)
    (S : ConformalStructureData B) (Ω : Set X) (L : DeckLattice) (ρ : ℝ) (T : TubeCoveringChart S.metric Ω L ρ),
    ∀ lam δ θ₀' θ, δ ≤ δc → θ ≤ θ₁ → R₁ + 2 ≤ 1 / θ → T.HasAprioriEstimates n lam δ K 4 θ₀' θ →
    ∀ R₁' R₂' Nz Xp, T.IsPushforward R₁' R₂' Nz Xp → JetBoundedBy 12 (fun _ => 2) Nz → T.IsAdmissiblePerturbation 4 θ Xp →
    (∀ x ∈ tube ρ, T.pullbackPerturbation (S.pinnedPerturbation n 1 lam + Xp) x = rhsFromZetaFrame Nz x) ∧ ∀ c ∈ S.nearSeedDomain δ, S.metric.IsPerturbedSolution firstRepCouplings 0 (S.pinnedPerturbation n 1 lam + Xp) c →
      S.IsNearSeedOrbit c {p | R₁ - 1 ≤ T.radius p} δc ∧
      (T.HasClassOnCircle 1 (ρ - 1) δ₂ c → IsBoundedTubeZero K δc δ₂ R₁ 5 L ρ (T.pullbackPerturbation (S.pinnedPerturbation n 1 lam + Xp)) screwMotionLift (T.pullbackConfig c))
  exists_model_near_of_isBoundedTubeZero : ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
    [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜)
    (S : ConformalStructureData B) (Ω : Set X) (L : DeckLattice) (ρ : ℝ) (T : TubeCoveringChart S.metric Ω L ρ),
    T.IsAdapted → SimplyConnectedSpace X → L.mesh ≤ θ₁ → ρ₀ + 1 ≤ ρ → ∀ c N', S.metric.IsSmoothConfiguration c →
    (∀ x ∈ tube (ρ₀ + 1), N' x = rhsFromZetaFrame (fibreCutoffPolynomial e) x) → IsBoundedTubeZero K δc δ₂ R₁ 5 L ρ N' screwMotionLift (T.pullbackConfig c) →
    S.IsNearSeedOrbit c (T.farZone (Rc - 2)) δc →
    ∃ i, IsGaugeNearModel J θ' (T.pullbackConfig c) (z i) ∧ (∃ H c₀, T.IsRealization (y i) (Rc - 1) H c₀) ∧ ∀ H c₀, T.IsRealization (y i) (Rc - 1) H c₀ →
      ∃ g, B.IsGaugeTransformation g ∧ IsUnitaryGaugeOver c₀ (S.metric.applyGauge g c) (T.farZone (Rc - 1)) δc ∧
        JetNormLeOn (box 4 J) 9 θ' (fieldGaugeTransform branchedCoverMetric.orthonormalFrame (fun x => star (H x)) (T.pullbackConfig (S.metric.applyGauge g c)) - pullback (z i))
  isCompactModuliFamily_of_hasAprioriEstimates : ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
    [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜)
    (S : ConformalStructureData B) (Ω : Set X) (L : DeckLattice) (ρ : ℝ) (T : TubeCoveringChart S.metric Ω L ρ),
    ∀ lam δ K' RN θ₀' θ, δ ≤ δc → T.HasAprioriEstimates n lam δ K' RN θ₀' θ →
    (S.metric.IsAdmissibleDomain (S.nearSeedDomain δ) ∧ S.metric.IsAdmissibleDomain (T.positiveClassDomain δ δ₂)) ∧
    (∀ c ∈ S.nearSeedDomain δ, c.chargeConj 0 bifundamentalSumConj ∈ S.nearSeedDomain δ ∧ (c ∈ T.positiveClassDomain δ δ₂ ↔ c.chargeConj 0 bifundamentalSumConj ∉ T.positiveClassDomain δ δ₂)) ∧
    ∀ Xp : ℝ → 𝒜.LocalFamily (RepresentationSpace → EquationSpace), IsEquivariantPointwisePerturbation B Xp → (∀ s ∈ Icc (0 : ℝ) 1, T.IsAdmissiblePerturbation RN θ (Xp s)) →
      IsCompactModuliFamily (fun _ => S.metric) (fun _ => firstRepCouplings) (fun s => S.pinnedPerturbation n 1 lam + Xp s) (univ ×ˢ T.positiveClassDomain δ δ₂) (Icc 0 1)
  closeness_invariant_of_unitary_gauge : ∀ (R : ℝ) (Φ : ℂ → MatterSpace), 0 < R → ContinuousOn Φ {u | R ≤ ‖u‖ ∧ ‖u‖ ≤ R} →
    (∀ u : ℂ, ‖u‖ = R → framedDistSeedOrbit (complexEmbedding u) (Φ u) = 0) → ∀ (J' : ℝ) (g : RealFourSpace → GaugeAmbientAlgebra 2 2), R ^ (3 / 2 : ℝ) < J' →
    IsSmoothUnitaryOn g (tube J') → HasWindingClass 1 R δ₂ Φ → HasWindingClass 1 R δ₂ fun u => bifundamentalDoubletFirstRep.groupAction (g (complexEmbedding u)) (Φ u)

end LocalSolutionFamilies
end MonopoleEquations
