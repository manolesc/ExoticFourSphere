import MonopoleEquations.ThinTubeGluing.ModelSolutionData
import MonopoleEquations.ThinTubeGluing.TubeCoveringCharts
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions

def DeckPeriodicTubeSolutions.screwMotionLift : GaugeAmbientAlgebra 2 2 := typeIsotropy baseType
section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}
def Configuration.toFields (c : Configuration 𝒜 2 2 RepresentationSpace) : 𝒜.LocalFamily FieldSpace := fun a x => WithLp.toLp 2 (c.potential a x, c.matterField a x)
namespace TubeCoveringChart
variable {M : CompatibleMetric B} {Ω : Set X} {L : DeckLattice} {ρ : ℝ} (T : TubeCoveringChart M Ω L ρ)
structure DiagonalLift (b : Fin 𝒜.numCharts) (W : Set RealFourSpace) (k : RealFourSpace → SpinGaugeMonoid 2 2) : Prop where
  subset : W ⊆ tube ρ ∩ T.coveringMap ⁻¹' (𝒜.chart b).source
  transition : IsTransition branchedCoverMetric.orthonormalFrame W (M.frame b) (𝒜.chartTarget b) (𝒜.chart b ∘ T.coveringMap) k
  diagonal : ∀ y ∈ W, k y = diagonalGaugeElement (k y).1 (k y).2.1
def chartIndex (x : RealFourSpace) : Fin 𝒜.numCharts := 𝒜.chartIndex (T.coveringMap x)
def chartCoord (x : RealFourSpace) : RealFourSpace := 𝒜.chart (T.chartIndex x) (T.coveringMap x)
open Classical in
def chosenLift (x : RealFourSpace) : RealFourSpace → SpinGaugeMonoid 2 2 := if h : ∃ k W, T.DiagonalLift (T.chartIndex x) W k ∧ x ∈ W then h.choose else 1
def pullbackConfig (c : Configuration 𝒜 2 2 RepresentationSpace) (x : RealFourSpace) : FieldSpace := WithLp.toLp 2
  (transitionPotential branchedCoverMetric.orthonormalFrame (𝒜.chart (T.chartIndex x) ∘ T.coveringMap) (T.chosenLift x) (c.potential (T.chartIndex x)) x, bifundamentalDoubletFirstRep.positiveAction (T.chosenLift x x) (c.matterField (T.chartIndex x) (T.chartCoord x)))
def pullbackField (v : 𝒜.LocalFamily FieldSpace) (x : RealFourSpace) : FieldSpace := fieldSymmetryAction (T.chosenLift x x) (v (T.chartIndex x) (T.chartCoord x))
def pullbackEquation (w : 𝒜.LocalFamily EquationSpace) (x : RealFourSpace) : EquationSpace := equationSymmetryAction (T.chosenLift x x) (w (T.chartIndex x) (T.chartCoord x))
def pullbackGaugeAlgebra (ξ : 𝒜.LocalFamily GaugeAlgebra) (x : RealFourSpace) : GaugeAlgebra := InfinitesimalGaugeAlgebra.adjointAction (T.chosenLift x x).2.2 (ξ (T.chartIndex x) (T.chartCoord x))
def pullbackGauge (g : 𝒜.LocalFamily (GaugeAmbientAlgebra 2 2)) (x : RealFourSpace) : GaugeAmbientAlgebra 2 2 := (T.chosenLift x x).2.2 * g (T.chartIndex x) (T.chartCoord x) * star (T.chosenLift x x).2.2
def pullbackPerturbation (N : 𝒜.LocalFamily (RepresentationSpace → EquationSpace)) (x : RealFourSpace) (v : MatterSpace) : EquationSpace :=
  equationSymmetryAction (T.chosenLift x x) (N (T.chartIndex x) (T.chartCoord x) (bifundamentalDoubletFirstRep.positiveAction (star (T.chosenLift x x)) v))
open Classical in
def radius (p : X) : ℝ := if h : ∃ x ∈ tube ρ, T.coveringMap x = p then threeHalvesRadius h.choose else ρ
end TubeCoveringChart
def TransitionCocycle.IsSmoothSectionOn {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (κ : TransitionCocycle 𝒜 W) (Y : Set X) (u : 𝒜.LocalFamily W) : Prop :=
  (∀ a, ContDiffOn ℝ ∞ (u a) (𝒜.chartTargetOver Y a)) ∧ ∀ a b, ∀ x ∈ 𝒜.overlap a b ∩ 𝒜.chartTargetOver Y a, u a x = κ a b x (u b (𝒜.transition a b x))
end

def TubeChartPullbackViaAnyLift : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜) (M : CompatibleMetric B) (Ω : Set X) (L : DeckLattice) (ρ : ℝ) (T : TubeCoveringChart M Ω L ρ), LiftedPrincipalBundle.HasDiagonalTransitions B →
  ((∀ b, ∀ x ∈ tube ρ ∩ T.coveringMap ⁻¹' (𝒜.chart b).source, ∃ k W, T.DiagonalLift b W k ∧ x ∈ W) ∧
  ∀ b W k, T.DiagonalLift b W k → IsOpen W ∧ ∀ x ∈ W, ∀ Y : Set X, IsOpen Y → T.coveringMap x ∈ Y →
    let y := 𝒜.chart b (T.coveringMap x)
    (∀ c, M.IsSmoothConfigurationOn Y c → T.pullbackConfig c x = WithLp.toLp 2
      (transitionPotential branchedCoverMetric.orthonormalFrame (𝒜.chart b ∘ T.coveringMap) k (c.potential b) x, bifundamentalDoubletFirstRep.positiveAction (k x) (c.matterField b y))) ∧
    (∀ v, B.configCocycle.IsSmoothSectionOn Y v → T.pullbackField v x = fieldSymmetryAction (k x) (v b y)) ∧ (∀ w, B.equationCocycle.IsSmoothSectionOn Y w → T.pullbackEquation w x = equationSymmetryAction (k x) (w b y)) ∧
    (∀ ξ, B.adjointCocycle.IsSmoothSectionOn Y ξ → T.pullbackGaugeAlgebra ξ x = InfinitesimalGaugeAlgebra.adjointAction (k x).2.2 (ξ b y)) ∧
    (∀ g, B.IsGaugeTransformation g → T.pullbackGauge g x = (k x).2.2 * g b y * star (k x).2.2) ∧
    (∀ N, IsEquivariantPointwisePerturbation B (fun _ => N) → ∀ v, T.pullbackPerturbation N x (bifundamentalDoubletFirstRep.positiveAction (k x) v) = equationSymmetryAction (k x) (N b y v)) ∧
    (1 < threeHalvesRadius x → B.NormalizesImagIOn Ω → NormalizesImagI (star (spinFrameChange (planeComplexCoord x)).1 * (k x).1) ∧
      ∀ v, framedDistSeedOrbit x (bifundamentalDoubletFirstRep.positiveAction (k x) v) = distSeedOrbit v))

def TubeChartRadiusProperties : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜) (M : CompatibleMetric B) (Ω : Set X) (L : DeckLattice) (ρ : ℝ) (T : TubeCoveringChart M Ω L ρ), LiftedPrincipalBundle.HasDiagonalTransitions B →
  ((∀ x ∈ tube ρ, T.radius (T.coveringMap x) = threeHalvesRadius x) ∧ (∀ p, T.radius p ≤ ρ ∧ (0 ≤ ρ → 0 ≤ T.radius p)) ∧ Continuous T.radius ∧
  (∀ r ≤ ρ, {p | T.radius p < r} = T.coveringMap '' tube r) ∧ (∀ W ⊆ tube ρ, IsOpen W → IsOpen (T.coveringMap '' W)) ∧
  (∀ x ∈ tube ρ, ∃ (W : Set RealFourSpace) (σ : X → RealFourSpace), IsOpen W ∧ x ∈ W ∧ W ⊆ tube ρ ∧ InjOn T.coveringMap W ∧ (∀ y ∈ W, σ (T.coveringMap y) = y) ∧
    ∀ a, ContDiffOn ℝ ∞ (σ ∘ (𝒜.chart a).symm) (𝒜.chartTargetOver (T.coveringMap '' W) a)) ∧
  ∀ (F : ℝ → ℝ) (ρ' c : ℝ), ContDiff ℝ ∞ F → ρ' < ρ → (∀ t ≤ 2, F t = F 0) → (∀ t ≥ ρ', F t = F ρ') →
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (F ∘ T.radius) ∧ ∀ a, ∀ x ∈ 𝒜.chartTarget a,
      ‖covariantDeriv (M.frame a) (0 : Connection ℝ) (𝒜.localize (F ∘ T.radius) a) x‖ ≤ |deriv F (T.radius ((𝒜.chart a).symm x))|)

def TubeChartIntegralFormula : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜) (M : CompatibleMetric B) (Ω : Set X) (L : DeckLattice) (ρ : ℝ) (T : TubeCoveringChart M Ω L ρ), LiftedPrincipalBundle.HasDiagonalTransitions B →
  (∀ (u : X → ℝ) (ρ₁ ρ₂ : ℝ), ρ₂ < ρ → ContinuousOn u (T.coveringMap '' tube ρ) →
  IntegrableOn u {p | ρ₁ ≤ T.radius p ∧ T.radius p < ρ₂} M.frameGeometry.frameVolumeMeasure ∧
  (∫ p in {p | ρ₁ ≤ T.radius p ∧ T.radius p < ρ₂}, u p ∂M.frameGeometry.frameVolumeMeasure) = L.area * L.normalizedIntegral ρ₁ ρ₂ (u ∘ T.coveringMap))

def TubeChartPullbackOperatorProperties : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜) (M : CompatibleMetric B) (Ω : Set X) (L : DeckLattice) (ρ : ℝ) (T : TubeCoveringChart M Ω L ρ), LiftedPrincipalBundle.HasDiagonalTransitions B →
  (screwMotionLift ∈ unitary (GaugeAmbientAlgebra 2 2) ∧
  (∀ N, IsEquivariantPointwisePerturbation B (fun _ => N) → IsTubeBackground L ρ branchedCoverMetric.orthonormalFrame (T.pullbackPerturbation N)) ∧
  (∀ N N' (t : ℝ), T.pullbackPerturbation (t • N + N') = t • T.pullbackPerturbation N + T.pullbackPerturbation N') ∧
  (∀ g, B.IsGaugeTransformation g → IsSmoothUnitaryOn (T.pullbackGauge g) (tube ρ) ∧ ∀ x ∈ tube ρ,
    T.pullbackGauge g x * screwMotionLift = screwMotionLift * T.pullbackGauge g (L.screwMotion x) ∧ T.pullbackGauge g x = T.pullbackGauge g (L.translation x)) ∧
  (∀ Y : Set X, IsOpen Y → let U := tube ρ ∩ T.coveringMap ⁻¹' Y
    IsOpen U ∧ (∀ v, B.configCocycle.IsSmoothSectionOn Y v → ContDiffOn ℝ ∞ (T.pullbackField v) U ∧ ∀ x ∈ U,
      T.pullbackField v x = fieldSymmetryAction (rotationLift thirdTurnAngle screwMotionLift) (T.pullbackField v (L.screwMotion x)) ∧ T.pullbackField v x = T.pullbackField v (L.translation x) ∧ ‖T.pullbackField v x‖ = ‖𝒜.globalize (fun a y => ‖v a y‖) (T.coveringMap x)‖ ∧
      ‖(T.pullbackField v x).snd‖ = 𝒜.globalize (fun a y => ‖(v a y).snd‖) (T.coveringMap x)) ∧
    (∀ ξ, B.adjointCocycle.IsSmoothSectionOn Y ξ → ContDiffOn ℝ ∞ (T.pullbackGaugeAlgebra ξ) U ∧ ∀ x ∈ U,
      T.pullbackGaugeAlgebra ξ x = InfinitesimalGaugeAlgebra.adjointAction screwMotionLift (T.pullbackGaugeAlgebra ξ (L.screwMotion x)) ∧ T.pullbackGaugeAlgebra ξ x = T.pullbackGaugeAlgebra ξ (L.translation x)) ∧
    ∀ c, M.IsSmoothConfigurationOn Y c → ContDiffOn ℝ ∞ (T.pullbackConfig c) U ∧ (∀ x ∈ U,
      T.pullbackConfig c x = fieldSymmetryAction (rotationLift thirdTurnAngle screwMotionLift) (T.pullbackConfig c (L.screwMotion x)) ∧ T.pullbackConfig c x = T.pullbackConfig c (L.translation x) ∧
      ‖(T.pullbackConfig c x).snd‖ = 𝒜.globalize (fun a y => ‖c.matterField a y‖) (T.coveringMap x) ∧
      ‖antiSelfDualFieldStrength branchedCoverMetric.orthonormalFrame (potentialPart (T.pullbackConfig c)) x‖ = 𝒜.globalize (fun a y => ‖antiSelfDualFieldStrength (M.frame a) (c.potential a) y‖) (T.coveringMap x) ∧
      frameDefectDensity branchedCoverMetric.orthonormalFrame (T.pullbackConfig c) x = 𝒜.globalize (fun a => frameDefectDensity (M.frame a) (c.toFields a)) (T.coveringMap x) ∧
      periodicFieldEquations branchedCoverMetric.orthonormalFrame (T.pullbackConfig c) x = T.pullbackEquation (fun a => periodicFieldEquations (M.frame a) (c.toFields a)) x) ∧
      (∀ g, B.IsGaugeTransformation g → EqOn (T.pullbackConfig (M.applyGauge g c)) (fieldGaugeTransform branchedCoverMetric.orthonormalFrame (T.pullbackGauge g) (T.pullbackConfig c)) U) ∧
      (∀ c', M.IsSmoothConfigurationOn Y c' → B.configCocycle.IsSmoothSectionOn Y (c'.toFields - c.toFields) ∧ EqOn (T.pullbackField (c'.toFields - c.toFields)) (T.pullbackConfig c' - T.pullbackConfig c) U ∧
        (EqOn (T.pullbackConfig c') (T.pullbackConfig c) U → ∀ a, ∀ y ∈ 𝒜.chartTargetOver (Y ∩ T.coveringMap '' tube ρ) a, c'.potential a y = c.potential a y ∧ c'.matterField a y = c.matterField a y)) ∧
      (∀ ξ, B.adjointCocycle.IsSmoothSectionOn Y ξ → B.configCocycle.IsSmoothSectionOn Y (fun a => infinitesimalGaugeAction (M.frame a) (c.toFields a) (ξ a)) ∧
        EqOn (T.pullbackField fun a => infinitesimalGaugeAction (M.frame a) (c.toFields a) (ξ a)) (infinitesimalGaugeAction branchedCoverMetric.orthonormalFrame (T.pullbackConfig c) (T.pullbackGaugeAlgebra ξ)) U) ∧
      ∀ v N, B.configCocycle.IsSmoothSectionOn Y v → IsEquivariantPointwisePerturbation B (fun _ => N) → ∀ x ∈ U,
        balancedGaugeCondition branchedCoverMetric.orthonormalFrame (T.pullbackConfig c) (T.pullbackField v) x = T.pullbackGaugeAlgebra (fun a => balancedGaugeCondition (M.frame a) (c.toFields a) (v a)) x ∧
        periodicLinearizedEquations branchedCoverMetric.orthonormalFrame (T.pullbackPerturbation N) (T.pullbackConfig c) (T.pullbackField v) x = T.pullbackEquation (fun a => periodicLinearizedEquations (M.frame a) (N a) (c.toFields a) (v a)) x) ∧
  ∀ c N, IsEquivariantPointwisePerturbation B (fun _ => N) → M.IsSmoothConfiguration c →
    (M.IsPerturbedSolution firstRepCouplings 0 N c ↔ ∀ a, ∀ y ∈ 𝒜.chartTarget a, periodicFieldEquations (M.frame a) (c.toFields a) y = N a y (c.matterField a y)) ∧
    (M.IsPerturbedSolution firstRepCouplings 0 N c → SolvesOn branchedCoverMetric.orthonormalFrame (T.pullbackPerturbation N) (tube ρ) (T.pullbackConfig c)) ∧
    ∀ x ∈ tube ρ, periodicFieldEquations branchedCoverMetric.orthonormalFrame (T.pullbackConfig c) x = T.pullbackPerturbation N x (T.pullbackConfig c x).snd → ∀ a, T.coveringMap x ∈ (𝒜.chart a).source →
      periodicFieldEquations (M.frame a) (c.toFields a) (𝒜.chart a (T.coveringMap x)) = N a (𝒜.chart a (T.coveringMap x)) (c.matterField a (𝒜.chart a (T.coveringMap x))))

def TubeChartPushforwardExists : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜) (M : CompatibleMetric B) (Ω : Set X) (L : DeckLattice) (ρ : ℝ) (T : TubeCoveringChart M Ω L ρ), LiftedPrincipalBundle.HasDiagonalTransitions B →
  ((∀ c' : RealFourSpace → FieldSpace, ContDiffOn ℝ ∞ c' (tube ρ) → IsDeckEquivariantField L ρ screwMotionLift c' →
    ∃ c, M.IsSmoothConfigurationOn (T.coveringMap '' tube ρ) c ∧ EqOn (T.pullbackConfig c) c' (tube ρ)) ∧
  (∀ (Y Y' : Set X) c c', IsOpen Y → IsOpen Y' → Y ∪ Y' = univ → M.IsSmoothConfigurationOn Y c → M.IsSmoothConfigurationOn Y' c' →
    (∀ a, ∀ y ∈ 𝒜.chartTargetOver (Y ∩ Y') a, c.potential a y = c'.potential a y ∧ c.matterField a y = c'.matterField a y) → ∃ c₁, M.IsSmoothConfiguration c₁ ∧
      (∀ a, ∀ y ∈ 𝒜.chartTargetOver Y a, c₁.potential a y = c.potential a y ∧ c₁.matterField a y = c.matterField a y) ∧
      ∀ a, ∀ y ∈ 𝒜.chartTargetOver Y' a, c₁.potential a y = c'.potential a y ∧ c₁.matterField a y = c'.matterField a y) ∧
  (∀ (g' : RealFourSpace → GaugeAmbientAlgebra 2 2) (ρ' : ℝ), ρ' < ρ → IsEquivariantGaugeTrivialFar L ρ screwMotionLift ρ' g' → ∃ g, B.IsGaugeTransformation g ∧ EqOn (T.pullbackGauge g) g' (tube ρ) ∧
    ∀ a, ∀ y ∈ 𝒜.chartTarget a, ρ' ≤ T.radius ((𝒜.chart a).symm y) → g a y = 1) ∧
  ∀ (R₁ R₂ : ℝ) (Nz : ℂ → MatterSpace → EquationSpace), 1 ≤ R₁ → R₂ < ρ → AnnularEquivariantPerturbation R₁ R₂ Nz → ∃ Xp : 𝒜.LocalFamily (RepresentationSpace → EquationSpace),
    (∀ N₀, IsEquivariantPointwisePerturbation B (fun _ => N₀) → IsEquivariantPointwisePerturbation B fun t => N₀ + t • Xp) ∧ IsEquivariantPointwisePerturbation B (fun _ => Xp) ∧
    (∀ x ∈ tube ρ, T.pullbackPerturbation Xp x = rhsFromZetaFrame Nz x) ∧ ∀ a, ∀ y ∈ 𝒜.chartTarget a, ∀ v,
      ((10 ≤ ‖v‖ ∨ T.radius ((𝒜.chart a).symm y) ≤ R₁ ∨ R₂ ≤ T.radius ((𝒜.chart a).symm y)) → Xp a y v = 0) ∧
      ∀ om : ℝ → ℝ, (∀ t, 0 ≤ om t) → JetBoundedBy 1 (fun z => om ‖z‖) Nz →
        ‖Xp a y v‖ ≤ om (T.radius ((𝒜.chart a).symm y)) ∧ ‖fderiv ℝ (Xp a y) v‖ ≤ om (T.radius ((𝒜.chart a).symm y)))

def ExactTubeSeedProperties : Prop := ∀ x : RealFourSpace, 1 < ‖planeComplexCoord x‖ → (warpedMetric 0).orthonormalFrame.connectionFormJKPart x = 0 ∧ (∀ f₀ : ℝ, quarterTwistSelfDualCurvature (warpedMetric 0).orthonormalFrame (fun _ => f₀) x = unitSelfDualI ∧
  quarterComplexGradient (warpedMetric 0).orthonormalFrame (fun _ => f₀) x = 0 ∧ seedPotential (warpedMetric 0).orthonormalFrame (fun _ => f₀) x = (hyperbolicProductSeed (planeComplexCoord x)).fst) ∧
  fieldEquations firstRepCouplings (warpedMetric 0) hyperbolicProductSeed (planeComplexCoord x) = 0
def SeedCompatibleOnTube : Prop := ∀ δ₀ n, OrbitTubularNeighborhood δ₀ n → ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜)
  (S : ConformalStructureData B) (Ω : Set X) (L : DeckLattice) (ρ : ℝ) (T : TubeCoveringChart S.metric Ω L ρ), S.Admissible Ω →
  (∀ x ∈ tube ρ, (S.conformalFactor =ᶠ[𝓝 (T.coveringMap x)] fun _ => S.conformalFactor (T.coveringMap x)) ∧ (threeHalvesRadius x ≤ 1 → S.cutoff (T.coveringMap x) = 0)) →
  S.metric.IsSmoothConfigurationOn Ω ⟨fun a => seedPotential (S.metric.frame a) (𝒜.localize S.conformalFactor a), fun _ _ => firstRepBasePointAtOne⟩ ∧
  (∀ x ∈ tube ρ, 1 < threeHalvesRadius x →
    T.pullbackConfig ⟨fun a => seedPotential (S.metric.frame a) (𝒜.localize S.conformalFactor a), fun _ _ => firstRepBasePointAtOne⟩ x = toBranchedFrame baseType hyperbolicProductSeed (planeComplexCoord x)) ∧
  (∀ lam : X → ℝ, ∀ x ∈ tube ρ, lam (T.coveringMap x) = 1 → T.pullbackPerturbation (S.pinnedPerturbation n 1 lam) x = 0) ∧
  ∀ x ∈ tube ρ, 1 < threeHalvesRadius x → ∀ a, T.coveringMap x ∈ (𝒜.chart a).source → (S.metric.frame a).connectionFormJKPart (𝒜.chart a (T.coveringMap x)) = 0 ∧
    quarterComplexGradient (S.metric.frame a) (𝒜.localize S.conformalFactor a) (𝒜.chart a (T.coveringMap x)) = 0 ∧ ∀ c, S.metric.IsSmoothConfiguration c →
      frameDefectDensity branchedCoverMetric.orthonormalFrame (T.pullbackConfig c) x ≤ S.localDefectDensity c a (𝒜.chart a (T.coveringMap x)) ∧ framedDistSeedOrbit x (T.pullbackConfig c x).snd = distSeedOrbit (c.matterField a (𝒜.chart a (T.coveringMap x)))

end MonopoleEquations
