import MonopoleEquations.ThinTubeGluing.CutoffModelSolutions
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions

structure DeckPeriodicTubeSolutions.ModelSolutionEnumeration (R₁ R₂ : ℝ) (e : ℂ → BoundedPolynomialMap) (δN δ Rc : ℝ) (I : Type) (y : I → Fin 4 → ℝ) (z c' : I → ℂ → FieldSpace) : Prop where
  isNormalizedModelSolution : ∀ i, IsNormalizedModelSolution R₁ R₂ e (y i) δ Rc (z i) ∧ WeightedConfiguration 0 (y i) (c' i) ∧ IsBranchedExtension (y i) (c' i) (z i) ∧ DecaysToSeed (c' i)
  eq_of_gaugeEquivalent : ∀ i j, GaugeEquivalent (z i) (z j) → i = j
  exists_equiv_of_solution : ∀ h' z', IsEquivariantFiniteDefectSolution 1 3 (R₁ ^ (2 / 3 : ℝ)) (polynomialToBranchedFrame e) h' z' → HasWindingClass 1 (R₁ ^ (2 / 3 : ℝ)) δN (fun u => (z' u).snd) →
    ∃ i, GaugeEquivalent (z i) z'
  odd_card : ∀ Re : (Fin 4 → ℝ) → Prop, Re baseType → (∀ y' ∈ positiveClassTypes, Re y' → Re (negLastTwoCoords y')) → Odd (Nat.card {i // Re (y i)})

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}
  {S : ConformalStructureData B} {Ω : Set X} {L : DeckLattice} {ρ : ℝ}
structure TubeCoveringChart.SolutionCountHypotheses (T : TubeCoveringChart S.metric Ω L ρ) (N Xe : 𝒜.LocalFamily (RepresentationSpace → EquationSpace)) (δ δ₂ J r : ℝ) (I : Type) (z : I → ℂ → FieldSpace)
    (Xw : I → 𝒜.LocalFamily (RepresentationSpace → EquationSpace)) (Re : I → Prop) : Prop where
  isAdapted : T.IsAdapted
  nonempty : Nonempty X
  index_eq_zero : B.deformationPair.index S.metric.frameGeometry = 0
  conjPreservesOrientation : S.metric.ConjPreservesOrientation 0 bifundamentalSumConj
  radius_lt_and_pos : J < ρ ∧ 0 < r
  contDiff_model : ∀ i, ContDiff ℝ ∞ (z i)
  perturbation_isEquivariant : IsEquivariantPointwisePerturbation B fun t => N + t • Xe
  isEquivariantPointwisePerturbation_indexedPath : ∀ i, IsEquivariantPointwisePerturbation B fun t => N + Xe + t • Xw i
  perturbation_map_bifundamentalSumConj : ∀ a x v, N a x (bifundamentalSumConj v) = EquationFibre.chargeConj 0 bifundamentalSumConj (N a x v)
  isAdmissibleDomain_nearSeed_positiveClass : S.metric.IsAdmissibleDomain (S.nearSeedDomain δ) ∧ S.metric.IsAdmissibleDomain (T.positiveClassDomain δ δ₂)
  chargeConj_swaps_positiveClassDomain : ∀ c ∈ S.nearSeedDomain δ, c.chargeConj 0 bifundamentalSumConj ∈ S.nearSeedDomain δ ∧ (c ∈ T.positiveClassDomain δ δ₂ ↔ c.chargeConj 0 bifundamentalSumConj ∉ T.positiveClassDomain δ δ₂)
  isCompactModuliFamily_modelPath : IsCompactModuliFamily (fun _ => S.metric) (fun _ => firstRepCouplings) (fun t => N + t • Xe) (univ ×ˢ T.positiveClassDomain δ δ₂) (Icc 0 1)
  isCompactModuliFamily_indexedPath : ∀ i, IsCompactModuliFamily (fun _ => S.metric) (fun _ => firstRepCouplings) (fun t => N + Xe + t • Xw i) (univ ×ˢ T.positiveClassDomain δ δ₂) (Icc 0 1)
  index_eq_of_isGaugeNearModel : ∀ c i j, S.metric.IsSmoothConfiguration c → IsGaugeNearModel J r (T.pullbackConfig c) (z i) → IsGaugeNearModel J r (T.pullbackConfig c) (z j) → i = j
  isGaugeNearModel_of_isPerturbedSolution : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ c ∈ T.positiveClassDomain δ δ₂, S.metric.IsPerturbedSolution firstRepCouplings 0 (N + Xe + t • Xw i) c →
    ∃ i', Re i' ∧ IsGaugeNearModel J (r / 2) (T.pullbackConfig c) (z i')
  exists_irreducible_solution_near_model : ∀ i, Re i → ∃ z₁ ∈ T.positiveClassDomain δ δ₂, IsGaugeNearModel J r (T.pullbackConfig z₁) (z i) ∧ S.metric.IsPerturbedSolution firstRepCouplings 0 (N + Xe + Xw i) z₁ ∧ S.metric.HasTrivialStabilizer z₁ ∧
    S.metric.IsRegular firstRepCouplings (N + Xe + Xw i) z₁ ∧ ∀ c ∈ T.positiveClassDomain δ δ₂, IsGaugeNearModel J r (T.pullbackConfig c) (z i) →
      S.metric.IsPerturbedSolution firstRepCouplings 0 (N + Xe + Xw i) c → S.metric.IsGaugeEquivalent z₁ c
  odd_card_realizable : Odd (Nat.card {i // Re i})
end

def RotatingSeedClassPositive : Prop := ∀ y ∈ positiveClassTypes, ∀ R δ : ℝ, 0 < R → 0 < δ → HasWindingClass 1 R δ fun u => bifundamentalDoubletFirstRep.positiveAction (branchedFrameChange y u) basePointSpinor

def ExistsModelSolutionList : Prop := ∃ δN > 0, ∃ R₀ ≥ (2 : ℝ), ∀ R₁ ≥ R₀, ∃ R₂ ≥ R₁, ∃ (N : ℕ) (e : Fin N → ℂ → BoundedPolynomialMap),
  (∀ j, AdmissiblePerturbation R₁ R₂ (-Real.pi) (e j)) ∧ ∀ ε > 0, ∃ l : RealCoordinateSpace N, ‖l‖ < ε ∧ ∀ δ > 0, ∃ (Rc : ℝ) (I : Type) (_ : Fintype I)
    (y : I → Fin 4 → ℝ) (z c' : I → ℂ → FieldSpace), ModelSolutionEnumeration R₁ R₂ (linearCombination l e) δN δ Rc I y z c'

def SolutionsAreBoundedTubeZeros : Prop := ∀ δ₀ n, OrbitTubularNeighborhood δ₀ n → ∃ δ₃ > 0, ∃ Kc ≥ (1 : ℝ), ∀ K δ₂ δc : ℝ, δ₂ ≤ δ₃ → 0 < δc → δc ≤ δ₂ / Kc →
  ∃ R₀ ≥ (6 : ℝ), ∃ θ₁ > 0, ∀ R₁ ≥ R₀, ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜) (S : ConformalStructureData B) (Ω : Set X) (L : DeckLattice) (ρ : ℝ) (T : TubeCoveringChart S.metric Ω L ρ), ∀ lam δ θ₀ θ, δ ≤ δc → θ ≤ θ₁ → R₁ + 2 ≤ 1 / θ → T.HasAprioriEstimates n lam δ K 4 θ₀ θ →
  ∀ R₁' R₂ Nz Xp, T.IsPushforward R₁' R₂ Nz Xp → JetBoundedBy 12 (fun _ => 2) Nz → T.IsAdmissiblePerturbation 4 θ Xp →
  (∀ x ∈ tube ρ, T.pullbackPerturbation (S.pinnedPerturbation n 1 lam + Xp) x = rhsFromZetaFrame Nz x) ∧ ∀ c ∈ S.nearSeedDomain δ, S.metric.IsPerturbedSolution firstRepCouplings 0 (S.pinnedPerturbation n 1 lam + Xp) c →
    S.IsNearSeedOrbit c {p | R₁ - 1 ≤ T.radius p} δc ∧
    (T.HasClassOnCircle 1 (ρ - 1) δ₂ c → IsBoundedTubeZero K δc δ₂ R₁ 5 L ρ (T.pullbackPerturbation (S.pinnedPerturbation n 1 lam + Xp)) screwMotionLift (T.pullbackConfig c))

def ZerosNearRealizableModels : Prop := ∀ δ₀ n, OrbitTubularNeighborhood δ₀ n → ∃ δ₇ > 0, ∀ R₁ R₂ e δ₂ δ Rc (I : Type) y z c', 0 < δ₂ → δ ≤ δ₇ →
  ModelSolutionEnumeration R₁ R₂ e (2 * δ₂) δ Rc I y z c' → Finite I → ∀ K J θ' : ℝ, Rc + 2 ≤ J → 0 < θ' → ∃ θ₁ > 0, ∃ ρ₀ : ℝ,
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜) (S : ConformalStructureData B) (Ω : Set X) (L : DeckLattice) (ρ : ℝ) (T : TubeCoveringChart S.metric Ω L ρ), T.IsAdapted → SimplyConnectedSpace X → L.mesh ≤ θ₁ → ρ₀ + 1 ≤ ρ → ∀ c N' (δc : ℝ), δc ≤ δ₇ → S.metric.IsSmoothConfiguration c →
  (∀ x ∈ tube (ρ₀ + 1), N' x = rhsFromZetaFrame (fibreCutoffPolynomial e) x) → IsBoundedTubeZero K δc δ₂ R₁ 5 L ρ N' screwMotionLift (T.pullbackConfig c) → S.IsNearSeedOrbit c (T.farZone (Rc - 2)) δc →
  ∃ i, IsGaugeNearModel J θ' (T.pullbackConfig c) (z i) ∧ (∃ H c₀, T.IsRealization (y i) (Rc - 1) H c₀) ∧ ∀ H c₀, T.IsRealization (y i) (Rc - 1) H c₀ →
    ∃ g, B.IsGaugeTransformation g ∧ IsUnitaryGaugeOver c₀ (S.metric.applyGauge g c) (T.farZone (Rc - 1)) δc ∧
      JetNormLeOn (box 4 J) 9 θ' (fieldGaugeTransform branchedCoverMetric.orthonormalFrame (fun x => star (H x)) (T.pullbackConfig (S.metric.applyGauge g c)) - pullback (z i))

def PositiveClassCompactness : Prop := ∀ δ₀ n, OrbitTubularNeighborhood δ₀ n → ∃ δ₃ > 0, ∃ Kc ≥ (1 : ℝ), ∀ δ₂ > 0, δ₂ ≤ δ₃ → ∀ δ ≤ δ₂ / Kc, ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜) (S : ConformalStructureData B) (Ω : Set X) (L : DeckLattice) (ρ : ℝ) (T : TubeCoveringChart S.metric Ω L ρ),
  ∀ lam K RN θ₀ θ, T.HasAprioriEstimates n lam δ K RN θ₀ θ → (S.metric.IsAdmissibleDomain (S.nearSeedDomain δ) ∧ S.metric.IsAdmissibleDomain (T.positiveClassDomain δ δ₂)) ∧
  (∀ c ∈ S.nearSeedDomain δ, c.chargeConj 0 bifundamentalSumConj ∈ S.nearSeedDomain δ ∧ (c ∈ T.positiveClassDomain δ δ₂ ↔ c.chargeConj 0 bifundamentalSumConj ∉ T.positiveClassDomain δ δ₂)) ∧
  ∀ Xp : ℝ → 𝒜.LocalFamily (RepresentationSpace → EquationSpace), IsEquivariantPointwisePerturbation B Xp → (∀ s ∈ Icc (0 : ℝ) 1, T.IsAdmissiblePerturbation RN θ (Xp s)) →
    IsCompactModuliFamily (fun _ => S.metric) (fun _ => firstRepCouplings) (fun s => S.pinnedPerturbation n 1 lam + Xp s) (univ ×ˢ T.positiveClassDomain δ δ₂) (Icc 0 1)

def ExistsPushforwardPerturbation : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜) (S : ConformalStructureData B) (Ω : Set X) (L : DeckLattice) (ρ : ℝ) (T : TubeCoveringChart S.metric Ω L ρ), B.HasDiagonalTransitions → ∀ (R₁ R₂ ρ₁ θ θ₀ R : ℝ) (Ne w : ℂ → MatterSpace → EquationSpace), 1 ≤ R₁ → R₂ ≤ R - 1 → R ≤ ρ₁ → R₁ ≤ ρ₁ →
  ρ₁ + 1 ≤ 1 / θ → 1 / θ < ρ → 0 ≤ θ₀ → θ₀ ≤ 1 / 2 → AnnularEquivariantPerturbation R₁ R₂ Ne → AnnularEquivariantPerturbation ρ₁ (ρ₁ + 1) w →
  JetBoundedBy 12 (fun _ => θ₀) Ne → JetBoundedBy 12 (fun _ => θ₀) w →
  θ₀ ^ 2 * (∫ u in {u : ℂ | ‖threeHalvesPow u‖ ≤ R₂}, branchedCoverMetric.volumeDensity u) ≤ 1 / 4 →
  (∃ om : ℂ → ℝ, Continuous om ∧ JetBoundedBy 0 om w ∧
    ∫ u in {u : ℂ | ρ₁ ≤ ‖threeHalvesPow u‖ ∧ ‖threeHalvesPow u‖ ≤ ρ₁ + 1}, om (threeHalvesPow u) ^ 2 * branchedCoverMetric.volumeDensity u ≤ 1 / 4) →
  ∀ Xe, T.IsPushforward R₁ R₂ Ne Xe → ∃ Xw, T.IsPushforward ρ₁ (ρ₁ + 1) w Xw ∧
    (∀ N₀, IsEquivariantPointwisePerturbation B (fun _ => N₀) → IsEquivariantPointwisePerturbation B fun t => N₀ + t • Xw) ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      T.IsPushforward R₁ (ρ₁ + 1) (s • Ne + t • w) (s • Xe + t • Xw) ∧ JetBoundedBy 12 (fun _ => 2) (s • Ne + t • w) ∧
      T.IsAdmissiblePerturbation 4 θ (s • Xe + t • Xw) ∧
      ∀ a, ∀ x ∈ 𝒜.chartTargetOver (T.farZone (R - 1)) a, ∀ v, ‖fderiv ℝ ((s • Xe + t • Xw) a x) v‖ ≤ θ₀

def GaugeDegreeNeZero : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜) (S : ConformalStructureData B) (Ω : Set X) (L : DeckLattice) (ρ : ℝ) (T : TubeCoveringChart S.metric Ω L ρ), ∀ N Xe δ δ₂ J r (I : Type) [Fintype I] z Xw Re, T.SolutionCountHypotheses N Xe δ δ₂ J r I z Xw Re →
  ∀ k, HasEquationDegree S.metric firstRepCouplings N (S.nearSeedDomain δ) k → k ≠ 0

def ExistsCountingData : Prop := ∀ δ₀ n, OrbitTubularNeighborhood δ₀ n → ∃ θ₀ > 0, ∃ δ₈ > 0, ∀ K : ℝ, ∃ θ₁ > 0, ∀ δ > 0, δ ≤ δ₈ → ∀ θ ≤ θ₁, ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜) (S : ConformalStructureData B) (Ω : Set X) (L : DeckLattice) (ρ : ℝ) (T : TubeCoveringChart S.metric Ω L ρ), ∀ lam,
  T.HasAprioriEstimates n lam δ K 4 θ₀ θ → ∃ (Xe : 𝒜.LocalFamily (RepresentationSpace → EquationSpace)) (δ₂ J r : ℝ) (I : Type) (_ : Fintype I) (z : I → ℂ → FieldSpace)
    (Xw : I → 𝒜.LocalFamily (RepresentationSpace → EquationSpace)) (Re : I → Prop), T.SolutionCountHypotheses (S.pinnedPerturbation n 1 lam) Xe δ δ₂ J r I z Xw Re

end MonopoleEquations
