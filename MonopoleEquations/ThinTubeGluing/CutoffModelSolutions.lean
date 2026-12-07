import MonopoleEquations.ThinTubeGluing.NormalizedModelSolutions
import MonopoleEquations.ExoticFourSphere.ThinTubeGaugeDegree
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace DeckPeriodicTubeSolutions
def DecaysToSeed (c : ℂ → FieldSpace) : Prop := ∀ (j : ℕ) (θ : ℝ), 0 < θ → ∃ r₀ ≥ (2 : ℝ), (∀ z : ℂ, r₀ ≤ ‖z‖ → iteratedFDerivNorm j (c - hyperbolicProductSeed) z ≤ θ) ∧
  IntegrableOn (fun z => coshWeight z * iteratedFDerivNorm j (c - hyperbolicProductSeed) z ^ 2) {z | r₀ ≤ ‖z‖} ∧
  ∫ z in {z : ℂ | r₀ ≤ ‖z‖}, coshWeight z * iteratedFDerivNorm j (c - hyperbolicProductSeed) z ^ 2 ≤ θ
structure CutoffModelSolution (e : ℂ → BoundedPolynomialMap) (y : Fin 4 → ℝ) (δ R θ ρ₁ : ℝ) (zU Z : ℂ → FieldSpace) (w : ℂ → MatterSpace → EquationSpace) : Prop where
  radius_le : R ≤ ρ₁
  perturbation_admissible : AnnularEquivariantPerturbation ρ₁ (ρ₁ + 1) w
  perturbation_jetBounded : JetBoundedBy 12 (fun _ => θ) w
  exists_l2_bound : ∃ om : ℂ → ℝ, Continuous om ∧ JetBoundedBy 0 om w ∧
    ∫ u in {u : ℂ | ρ₁ ≤ ‖threeHalvesPow u‖ ∧ ‖threeHalvesPow u‖ ≤ ρ₁ + 1}, om (threeHalvesPow u) ^ 2 * branchedCoverMetric.volumeDensity u ≤ θ
  contDiff : ContDiff ℝ ∞ Z
  isThreefoldEquivariant : IsThreefoldEquivariant (typeIsotropy y) Z
  eq_model_of_le_radius : ∀ u, ‖threeHalvesPow u‖ ≤ ρ₁ → Z u = zU u
  eq_seed_of_far : ∀ u, ρ₁ + 1 ≤ ‖threeHalvesPow u‖ → Z u = toBranchedFrame y hyperbolicProductSeed u
  isUnitaryGauge_near_seed : ∀ x, R - 2 ≤ threeHalvesRadius x → IsUnitaryGaugeOfType y δ x (pullback Z x).snd ∧ ‖pullback Z x - toBranchedFrame y hyperbolicProductSeed (planeComplexCoord x)‖ < δ
  solves_perturbed : SolvesOn branchedCoverMetric.orthonormalFrame (rhsFromZetaFrame (fibreCutoffPolynomial e + w)) univ (pullback Z)
end DeckPeriodicTubeSolutions

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}
namespace TubeCoveringChart
variable {S : ConformalStructureData B} {Ω : Set X} {L : DeckLattice} {ρ : ℝ} (T : TubeCoveringChart S.metric Ω L ρ)
structure IsPushforward (R₁ R₂ : ℝ) (Nz : ℂ → MatterSpace → EquationSpace) (Xp : 𝒜.LocalFamily (RepresentationSpace → EquationSpace)) : Prop where
  radii_bounds : 1 ≤ R₁ ∧ R₂ < ρ
  perturbation_admissible : AnnularEquivariantPerturbation R₁ R₂ Nz
  isEquivariantPointwise : IsEquivariantPointwisePerturbation B fun _ => Xp
  pullback_eq : ∀ x ∈ tube ρ, T.pullbackPerturbation Xp x = rhsFromZetaFrame Nz x
  eq_zero_of_ten_le_norm_or_radius_not_mem_Ioo : ∀ a, ∀ y ∈ 𝒜.chartTarget a, ∀ v, (10 ≤ ‖v‖ ∨ T.radius ((𝒜.chart a).symm y) ≤ R₁ ∨ R₂ ≤ T.radius ((𝒜.chart a).symm y)) → Xp a y v = 0
def HasClassOnCircle (w r δ : ℝ) (c : Configuration 𝒜 2 2 RepresentationSpace) : Prop := HasWindingClass w (r ^ (2 / 3 : ℝ)) δ fun u => (T.pullbackConfig c (complexEmbedding u)).snd
def positiveClassDomain (δ δc : ℝ) : Set (Configuration 𝒜 2 2 RepresentationSpace) := {c | c ∈ S.nearSeedDomain δ ∧ T.HasClassOnCircle 1 (ρ - 1) δc c}
structure IsAdmissiblePerturbation [MeasurableSpace X] (RN θ : ℝ) (Xp : 𝒜.LocalFamily (RepresentationSpace → EquationSpace)) : Prop where
  eq_zero_of_ten_le_norm_or_inv_le_radius : ∀ a, ∀ y ∈ 𝒜.chartTarget a, ∀ v, (10 ≤ ‖v‖ ∨ 1 / θ ≤ T.radius ((𝒜.chart a).symm y)) → Xp a y v = 0
  norm_le_one : ∀ a, ∀ y ∈ 𝒜.chartTarget a, ∀ v, ‖Xp a y v‖ ≤ 1
  exists_continuous_bound_integral_sq_le_area : ∃ om : X → ℝ, Continuous om ∧ (∫ p, om p ^ 2 ∂S.metric.frameGeometry.frameVolumeMeasure) ≤ L.area ∧
    ∀ a, ∀ y ∈ 𝒜.chartTarget a, ∀ v, RN ≤ T.radius ((𝒜.chart a).symm y) → ‖Xp a y v‖ ≤ om ((𝒜.chart a).symm y)
structure HasAprioriEstimates [MeasurableSpace X] (n : RepresentationSpace → RankTwoGaugeAlgebra) (lam : X → ℝ) (δ K RN θ₀ θ : ℝ) : Prop where
  isAdapted : T.IsAdapted
  simplyConnected : SimplyConnectedSpace X
  deformationPair_index_eq_zero : B.deformationPair.index S.metric.frameGeometry = 0
  metric_conjPositive : S.metric.ConjPreservesOrientation 0 bifundamentalSumConj
  theta_pos_mesh_le_and_radius_bounds : 0 < θ ∧ L.mesh ≤ θ ∧ 1 / θ + 4 ≤ ρ ∧ RN + 2 ≤ 1 / θ
  four_le_radius : 4 ≤ RN
  depth_nonneg_of_near_end_and_radius_gt : ∀ p, (ρ - 2 ≤ T.radius p → 0 ≤ S.depth p) ∧ (0 ≤ S.depth p → 1 / θ < T.radius p)
  weight_comp_coveringMap_eq_one : ∀ x ∈ tube ρ, lam (T.coveringMap x) = 1
  contMDiff_weight_and_support_subset : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ lam ∧ ∀ p, lam p ≠ 1 → p ∈ Ω
  pairingHypotheses_of_norm_fderiv_le : ∀ R' ≥ (4 : ℝ), ∀ Xp, IsEquivariantPointwisePerturbation B (fun _ => Xp) →
    (∀ a, ∀ x ∈ 𝒜.chartTargetOver (T.farZone R') a, ∀ v, ‖fderiv ℝ (Xp a x) v‖ ≤ θ₀) → S.PairingHypotheses Ω (T.farZone R') lam Xp θ₀
  apriori_bounds_of_isPerturbedSolution : ∀ Xp, T.IsAdmissiblePerturbation RN θ Xp → ∀ c ∈ S.nearSeedDomain δ, S.metric.IsPerturbedSolution firstRepCouplings 0 (S.pinnedPerturbation n 1 lam + Xp) c →
    (∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖c.matterField a x‖ ≤ K) ∧ (∀ a, ∀ x ∈ 𝒜.chartTargetOver {p | 0 ≤ S.depth p} a, distSeedOrbit (c.matterField a x) ≤ δ / 2) ∧
    ∀ ρ' < ρ, L.normalizedIntegral 0 ρ' (fun x => ‖antiSelfDualFieldStrength branchedCoverMetric.orthonormalFrame (potentialPart (T.pullbackConfig c)) x‖ ^ 2) ≤ K ∧
      L.normalizedIntegral (RN + 1) ρ' (fun x => frameDefectDensity branchedCoverMetric.orthonormalFrame (T.pullbackConfig c) x + framedDistSeedOrbit x (T.pullbackConfig c x).snd ^ 2) ≤ K
  isCompactModuliFamily_of_admissible : ∀ Xp : ℝ → 𝒜.LocalFamily (RepresentationSpace → EquationSpace), IsEquivariantPointwisePerturbation B Xp → (∀ s ∈ Icc (0 : ℝ) 1, T.IsAdmissiblePerturbation RN θ (Xp s)) →
    IsCompactModuliFamily (fun _ => S.metric) (fun _ => firstRepCouplings) (fun s => S.pinnedPerturbation n 1 lam + Xp s) (univ ×ˢ S.nearSeedDomain δ) (Icc 0 1)
end TubeCoveringChart
end

def RotatingSeedProperties : Prop := ∀ y ∈ positiveClassTypes, ContDiffOn ℝ ∞ (toBranchedFrame y hyperbolicProductSeed) {u | u ≠ 0} ∧
  (∀ u, u ≠ 0 → toBranchedFrame y hyperbolicProductSeed u = fieldSymmetryAction (rotationLift thirdTurnAngle (typeIsotropy y)) (toBranchedFrame y hyperbolicProductSeed (cubeRootOfUnity * u))) ∧
  (∀ x, (pullback (toBranchedFrame y hyperbolicProductSeed) x).snd = rotatingSeedOfType y x) ∧ (∀ x, 1 < threeHalvesRadius x → periodicFieldEquations branchedCoverMetric.orthonormalFrame (pullback (toBranchedFrame y hyperbolicProductSeed)) x = 0) ∧
  ∀ x₀, planeComplexCoord x₀ ≠ 0 → ∃ (W : Set RealFourSpace) (θ : RealFourSpace → ℝ), IsOpen W ∧ x₀ ∈ W ∧ ContDiffOn ℝ ∞ θ W ∧
    (∀ x ∈ W, planeComplexCoord x ≠ 0 ∧ ∃ m : ℤ, θ x = Complex.arg (planeComplexCoord x) + 2 * Real.pi * m) ∧ ∀ y' ∈ positiveClassTypes, ∀ x ∈ W,
      pullback (toBranchedFrame y' hyperbolicProductSeed) x = fieldGaugeTransform branchedCoverMetric.orthonormalFrame (fun x => torusExp (-(3 / 2 : ℝ) • (y' - baseType)) (θ x)) (pullback (toBranchedFrame baseType hyperbolicProductSeed)) x
def ExistsEquivariantFrameFunction : Prop := ∀ δ₀ n, OrbitTubularNeighborhood δ₀ n → ∃ Fr : MatterSpace → EquationSpace →L[ℝ] EquationSpace, ContDiff ℝ ∞ Fr ∧ (∀ v, 10 ≤ ‖v‖ → Fr v = 0) ∧
  (∀ g ∈ unitary (GaugeAmbientAlgebra 2 2), ∀ v w, Fr (bifundamentalDoubletFirstRep.groupAction g v) w = equationSymmetryAction (1, 1, g) (Fr v w)) ∧
  (∀ φ ∈ normalSlice, ‖φ‖ < δ₀ / 2 → ∀ w, Fr (firstRepBasePointAtOne + φ) w = w) ∧
  ∀ v w, Fr (bifundamentalDoubletFirstRep.positiveAction negationLift v) (equationSymmetryAction negationLift w) = equationSymmetryAction negationLift (Fr v w)
def ModelSolutionsNormalizable : Prop := ∃ R₀ ≥ (2 : ℝ), ∀ R₁ ≥ R₀, ∀ R₂ ≥ R₁, ∀ (N : ℕ) (e : Fin N → ℂ → BoundedPolynomialMap),
  (∀ j, AdmissiblePerturbation R₁ R₂ (-Real.pi) (e j)) → ∃ ε > 0, ∀ l : RealCoordinateSpace N, ‖l‖ < ε → ∀ y ∈ positiveClassTypes, ∀ c,
  BoundedWeightedSolution 1 3 0 y R₁ (linearCombination l e) c → HasTrivialWeightedKernel 1 3 0 (linearCombination l e) c → ∀ δ > 0, ∃ R', ∀ R ≥ R', ∃ c' zU,
    WeightedGaugeEquivalent 0 y c c' ∧ WeightedConfiguration 0 y c' ∧ IsBranchedExtension y c' zU ∧ IsNormalizedModelSolution R₁ R₂ (linearCombination l e) y δ R zU ∧ DecaysToSeed c'
def ModelSolutionCutoffExists : Prop := ∃ δ₆ > 0, ∀ R₁ R₂ e y δ R zU c', δ ≤ δ₆ → IsNormalizedModelSolution R₁ R₂ e y δ R zU → WeightedConfiguration 0 y c' → IsBranchedExtension y c' zU →
  DecaysToSeed c' → ∀ θ > 0, ∃ r₀, ∀ ρ₁ ≥ r₀, ∃ Z w, CutoffModelSolution e y δ R θ ρ₁ zU Z w
def PushforwardIntegralSqBound : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜),
  ∀ (S : ConformalStructureData B) (Ω : Set X) (L : DeckLattice) (ρ : ℝ) (T : TubeCoveringChart S.metric Ω L ρ),
  B.HasDiagonalTransitions → ∀ R₁ R₂ Nz Xp, T.IsPushforward R₁ R₂ Nz Xp → ∀ om : ℂ → ℝ, Continuous om → JetBoundedBy 0 om Nz →
  ∃ omX : X → ℝ, Continuous omX ∧ (∀ a, ∀ y ∈ 𝒜.chartTarget a, ∀ v, ‖Xp a y v‖ ≤ omX ((𝒜.chart a).symm y)) ∧
    (∫ p, omX p ^ 2 ∂S.metric.frameGeometry.frameVolumeMeasure) ≤
      L.area * ∫ u in {u : ℂ | R₁ ≤ ‖threeHalvesPow u‖ ∧ ‖threeHalvesPow u‖ ≤ R₂}, om (threeHalvesPow u) ^ 2 * branchedCoverMetric.volumeDensity u
def GluedSolutionExists : Prop := ∀ δ₀ n, OrbitTubularNeighborhood δ₀ n → ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜),
  ∀ (S : ConformalStructureData B) (Ω : Set X) (L : DeckLattice) (ρ : ℝ) (T : TubeCoveringChart S.metric Ω L ρ),
  ∀ lam Xp θ₀ R₁ e y δ R θ ρ₁ zU Z w H c₀ (J θ' : ℝ), y ∈ positiveClassTypes → T.IsAdapted →
  δ ≤ θ₀ → 0 ≤ θ' → L.mesh ≤ θ' → 3 ≤ R → J + 1 ≤ ρ₁ → ρ₁ + 2 < ρ → (∀ x ∈ tube ρ, lam (T.coveringMap x) = 1) →
  S.PairingHypotheses Ω (T.farZone (R - 1)) lam Xp θ₀ → AnnularEquivariantPerturbation R₁ (ρ₁ + 1) (fibreCutoffPolynomial e) → CutoffModelSolution e y δ R θ ρ₁ zU Z w →
  T.IsPushforward R₁ (ρ₁ + 1) (fibreCutoffPolynomial e + w) Xp → T.IsRealization y (R - 1) H c₀ →
  ∃ z, T.IsGluedSolution n lam Xp θ₀ R J θ' e y zU H c₀ z ∧ EqOn (T.pullbackConfig z) (fieldGaugeTransform branchedCoverMetric.orthonormalFrame H (pullback Z)) (tube ρ) ∧
    ∀ a, ∀ x ∈ 𝒜.chartTargetOver (T.farZone (ρ₁ + 1)) a, distSeedOrbit (z.matterField a x) = 0
def AdmissibleDomainProperties : Prop := ∀ δ₀ n, OrbitTubularNeighborhood δ₀ n → ∃ δ₃ > 0, ∃ Kc ≥ (1 : ℝ),
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜),
  ∀ (S : ConformalStructureData B) (Ω : Set X) (L : DeckLattice) (ρ : ℝ) (T : TubeCoveringChart S.metric Ω L ρ), T.IsAdapted →
  (∀ O O', S.metric.IsAdmissibleDomain O → S.metric.IsAdmissibleDomain O' → S.metric.IsAdmissibleDomain (O ∩ O')) ∧
  (∀ (G : Set X) (δ : ℝ), IsClosed G → G ⊆ Ω → S.metric.IsAdmissibleDomain {c | S.metric.IsSmoothConfiguration c ∧ S.IsNearSeedOrbit c G δ}) ∧
  (∀ J r z, J < ρ → ContDiff ℝ ∞ z → S.metric.IsAdmissibleDomain {c | S.metric.IsSmoothConfiguration c ∧ IsGaugeNearModel J r (T.pullbackConfig c) z}) ∧
  (∀ δc > 0, δc ≤ δ₃ → ∀ δ ≤ δc / Kc, 2 < ρ → (∀ p, ρ - 2 ≤ T.radius p → 0 ≤ S.depth p) → {p | 0 ≤ S.depth p} ⊆ Ω →
    S.metric.IsAdmissibleDomain (T.positiveClassDomain δ δc) ∧ S.metric.IsAdmissibleDomain {c | c ∈ S.nearSeedDomain δ ∧ T.HasClassOnCircle (-1) (ρ - 1) δc c} ∧ ∀ c ∈ S.nearSeedDomain δ,
      c.chargeConj 0 bifundamentalSumConj ∈ S.nearSeedDomain δ ∧ (T.HasClassOnCircle 1 (ρ - 1) δc c ↔ ¬ T.HasClassOnCircle (-1) (ρ - 1) δc c) ∧
      (T.HasClassOnCircle 1 (ρ - 1) δc (c.chargeConj 0 bifundamentalSumConj) ↔ T.HasClassOnCircle (-1) (ρ - 1) δc c)) ∧
  ∀ (c : ℕ → Configuration 𝒜 2 2 RepresentationSpace) (g : ℕ → 𝒜.LocalFamily (GaugeAmbientAlgebra 2 2)) c₀, (∀ k, S.metric.IsSmoothConfiguration (c k) ∧ B.IsGaugeTransformation (g k)) → S.metric.IsSmoothConfiguration c₀ →
    (∀ a, TendstoSmoothLocally atTop (𝒜.chartTarget a) (fun k => (S.metric.applyGauge (g k) (c k)).potential a) (c₀.potential a) ∧
      TendstoSmoothLocally atTop (𝒜.chartTarget a) (fun k => (S.metric.applyGauge (g k) (c k)).matterField a) (c₀.matterField a)) →
    (∀ O, S.metric.IsAdmissibleDomain O → c₀ ∈ O → ∀ᶠ k in atTop, c k ∈ O) ∧
    (∀ (G : Set X) (δ δ' : ℝ), δ' < δ → (∀ k, S.IsNearSeedOrbit (c k) G δ') → S.IsNearSeedOrbit c₀ G δ) ∧
    ∀ J r r' z, J < ρ → r' < r → ContDiff ℝ ∞ z → (∀ k, IsGaugeNearModel J r' (T.pullbackConfig (c k)) z) → IsGaugeNearModel J r (T.pullbackConfig c₀) z
def EndGivesAprioriEstimates : Prop := ∀ δ₀ n, OrbitTubularNeighborhood δ₀ n → ∀ C θ₀ : ℝ, 0 < C → 0 < θ₀ → ∃ δ₁ > 0, ∃ R₀ : ℝ, ∀ δ > 0, δ ≤ δ₁ → δ ≤ δ₀ →
  ∀ R ≥ R₀, ∀ RN ≥ (4 : ℝ), ∃ K, ∃ θ₁ > 0, ∀ θ > 0, θ ≤ θ₁ →
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜),
  ∀ (S : ConformalStructureData B) (Ω : Set X) (L : DeckLattice) (ρ : ℝ) (T : TubeCoveringChart S.metric Ω L ρ), Nonempty (X ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ UnitFourSphere) →
  B.HasCocycleDefectIn {1, diagonalGaugeElement (-1) (-1)} → ∀ ζ W ε v, IsThinTubeEnd S Ω C R θ L ρ T ζ W ε v → ∃ l₀ : ℝ, ∀ l ≥ l₀,
  T.HasAprioriEstimates n (fun p => 1 + (l - 1) * smoothStepUp (R - 4) (S.depth p)) δ K RN θ₀ θ
def DegreeParityByLocalCount : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜),
  Nonempty X → ∀ (M : CompatibleMetric B) (N₁ : 𝒜.LocalFamily (RepresentationSpace → EquationSpace)) (O : Set (Configuration 𝒜 2 2 RepresentationSpace)) (I : Type) [Fintype I]
  (U : I → Set (Configuration 𝒜 2 2 RepresentationSpace)) (P : Finset I), B.deformationPair.index M.frameGeometry = 0 → IsEquivariantPointwisePerturbation B (fun _ => N₁) → M.IsAdmissibleDomain O →
  (∀ i, M.IsAdmissibleDomain (U i) ∧ U i ⊆ O) → (∀ i j c, M.IsSmoothConfiguration c → c ∈ U i → c ∈ U j → i = j) →
  (∀ c ∈ O, M.IsPerturbedSolution firstRepCouplings 0 N₁ c → ∃ i ∈ P, c ∈ U i) →
  (∀ i ∈ P, ∃ N : ℝ → 𝒜.LocalFamily (RepresentationSpace → EquationSpace), IsEquivariantPointwisePerturbation B N ∧ N 0 = N₁ ∧
    IsCompactModuliFamily (fun _ => M) (fun _ => firstRepCouplings) N (univ ×ˢ U i) (Icc 0 1) ∧ ∃ z ∈ U i, M.IsPerturbedSolution firstRepCouplings 0 (N 1) z ∧ M.HasTrivialStabilizer z ∧
      M.IsRegular firstRepCouplings (N 1) z ∧ ∀ c ∈ U i, M.IsPerturbedSolution firstRepCouplings 0 (N 1) c → M.IsGaugeEquivalent z c) →
  ∀ m, HasEquationDegree M firstRepCouplings N₁ O m → m % 2 = (P.card : ℤ) % 2
def SumOddOfInvolutionParity : Prop := ∀ (m : (Fin 4 → ℝ) → ℕ) (F P : Finset (Fin 4 → ℝ)) (Re : (Fin 4 → ℝ) → Prop),
  (∀ y, y ∈ F ↔ y ∈ positiveClassTypes ∧ m y ≠ 0) → (∀ y, y ∈ P ↔ y ∈ F ∧ Re y) → Odd (m baseType) →
  (∀ y ∈ positiveClassTypes, negLastTwoCoords y = y → y ≠ baseType → Even (m y)) → (∀ y ∈ positiveClassTypes, m (negLastTwoCoords y) % 2 = m y % 2) → Re baseType →
  (∀ y ∈ positiveClassTypes, Re y → Re (negLastTwoCoords y)) → Odd (∑ y ∈ P, m y)

end MonopoleEquations
