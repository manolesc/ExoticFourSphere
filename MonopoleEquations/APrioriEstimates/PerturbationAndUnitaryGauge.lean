import MonopoleEquations.APrioriEstimates.UnitaryGaugeSolution
import MonopoleEquations.SectionSpacesAndFibreAlgebras.ModuliDegreeProperties
import MonopoleEquations.PhaseTransitionEnergy.ReferencePotential
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Metric Set Filter
noncomputable section
namespace MonopoleEquations

def stepCutoff (a t : ℝ) : ℝ := Real.smoothTransition (a + 1 - t)

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}
namespace ConformalStructureData
variable (S : ConformalStructureData B)

def pinnedPerturbation (n : RepresentationSpace → RankTwoGaugeAlgebra) (σ : ℝ) (lam : X → ℝ) : 𝒜.LocalFamily (RepresentationSpace → EquationFibre 2 2 RepresentationSpace) := fun a =>
  equationRhs n (S.metric.frame a) (𝒜.localize S.conformalFactor a) (fun y => σ * 𝒜.localize S.cutoff a y) (𝒜.localize lam a)

def IsNearSeedOrbit (_S : ConformalStructureData B) (c : Configuration 𝒜 2 2 RepresentationSpace) (O : Set X) (δ : ℝ) : Prop := ∀ a, ∀ x ∈ 𝒜.chartTargetOver O a, distSeedOrbit (c.matterField a x) < δ

def nearSeedDomain (δ : ℝ) : Set (Configuration 𝒜 2 2 RepresentationSpace) := {c | S.metric.IsSmoothConfiguration c ∧ S.IsNearSeedOrbit c {p | 0 ≤ S.depth p} δ}

def IsPinnedSolutionOn (n : RepresentationSpace → RankTwoGaugeAlgebra) (σ : ℝ) (lam : X → ℝ) (O : Set X) (c : Configuration 𝒜 2 2 RepresentationSpace) : Prop := ∀ a,
  ((S.metric.localConfiguration c a).restrict (𝒜.chartTargetOver O a)).IsPinnedSolution n (𝒜.localize S.conformalFactor a) (fun y => σ * 𝒜.localize S.cutoff a y) (𝒜.localize lam a)

structure IsCouplingBoost (lam : X → ℝ) (j R K₁ : ℝ) : Prop where
  contMDiff : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ lam
  one_le : ∀ p, 1 ≤ lam p
  eq_one_of_depth_le : ∀ p, S.depth p ≤ j + 4 → lam p = 1
  bound_le_sq : ∀ a, ∀ x ∈ 𝒜.chartTargetOver {p | R - 3 ≤ S.depth p} a, K₁ * (1 + ‖quarterComplexGradient (S.metric.frame a) (𝒜.localize S.conformalFactor a) x‖ ^ 2 +
    ‖(S.metric.frame a).connectionFormJKPart x‖ ^ 2 + ‖quarterTwistSelfDualCurvature (S.metric.frame a) (𝒜.localize S.conformalFactor a) x‖) ≤ 𝒜.localize lam a x ^ 2

structure IsInteriorPerturbation [MeasurableSpace X] (ζ : X → ℝ) (Xp : 𝒜.LocalFamily (RepresentationSpace → EquationFibre 2 2 RepresentationSpace)) (C ε : ℝ) : Prop where
  eq_zero_of_far : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ v, (10 ≤ ‖v‖ ∨ -3 ≤ 𝒜.localize S.depth a x) → Xp a x v = 0
  norm_le : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ v, ‖Xp a x v‖ ≤ C
  exists_small_bound : ∃ om : X → ℝ, Continuous om ∧ (∫ p, om p ^ 2 ∂S.metric.frameGeometry.frameVolumeMeasure) ≤ ε ∧
    ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ v, 𝒜.localize ζ a x ≠ 0 → ‖Xp a x v‖ ≤ 𝒜.localize om a x

def localDefectDensity (c : Configuration 𝒜 2 2 RepresentationSpace) : 𝒜.LocalFamily ℝ := fun a => defectDensity (S.metric.frame a) (𝒜.localize S.conformalFactor a) (c.potential a) (c.matterField a)
def antiSelfDualFieldStrengthSq (c : Configuration 𝒜 2 2 RepresentationSpace) : 𝒜.LocalFamily ℝ := fun a x => ‖antiSelfDualFieldStrength (S.metric.frame a) (c.potential a) x‖ ^ 2

def sqResidual (c : Configuration 𝒜 2 2 RepresentationSpace) : 𝒜.LocalFamily ℝ := fun a x =>
  ‖principalSymbol bifundamentalDoubletFirstRep.symbol (twistedCovariantDeriv (S.metric.frame a) (𝒜.localize S.conformalFactor a) (c.potential a) (c.matterField a) x)‖ ^ 2 +
    ‖bifundamentalDoubletFirstRep.curvatureResidual firstRepCouplings (S.metric.frame a) (c.potential a) (c.matterField a) x‖ ^ 2

structure IsUnitaryGaugeOver (c : Configuration 𝒜 2 2 RepresentationSpace) (O : Set X) (δ₀ : ℝ) (α : Fin 𝒜.numCharts → GaugePotential 2 2) (φ : 𝒜.LocalFamily RepresentationSpace) : Prop where
  isUnitaryGauge : ∀ a, IsUnitaryGauge (S.metric.frame a) (𝒜.chartTargetOver O a) (𝒜.localize S.conformalFactor a) (α a) (φ a)
  norm_lt_and_norm_eq_distSeedOrbit : ∀ a, ∀ x ∈ 𝒜.chartTargetOver O a, ‖φ a x‖ < δ₀ ∧ ‖φ a x‖ = distSeedOrbit (c.matterField a x)
  isLocallyGaugeEquivalent : ∀ a, ((S.metric.localConfiguration c a).restrict (𝒜.chartTargetOver O a)).IsLocallyGaugeEquivalent
    (fun y => seedPotential (S.metric.frame a) (𝒜.localize S.conformalFactor a) y + α a y) fun y => firstRepBasePointAtOne + φ a y
  apply_eq_cocycle_apply_transition : ∀ a b, ∀ x ∈ 𝒜.overlap a b ∩ 𝒜.chartTargetOver O a, φ a x = B.positiveActionCocycle a b x (φ b (𝒜.transition a b x)) ∧
    α a x = pullbackTensorMap (SpinGaugeMonoid.frameChange (B.liftedTransition a b) x) (B.adjointCocycle a b x) (α b (𝒜.transition a b x))
end ConformalStructureData
end

def PinnedPerturbationAdmissible : Prop := ∀ δ₀ n, OrbitTubularNeighborhood δ₀ n → ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X)
  (B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜), ∀ (S : ℝ → ConformalStructureData B) (Ω : Set X) (σ : ℝ → ℝ) (lam : ℝ → X → ℝ),
  IsSmoothStructureFamily S → (∀ s, (S s).Admissible Ω) → ContDiff ℝ ∞ σ →
  ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ (fun z : ℝ × X => lam z.1 z.2) →
  (∀ s p, lam s p ≠ 1 → p ∈ Ω) →
  IsEquivariantPointwisePerturbation B (fun s => (S s).pinnedPerturbation n (σ s) (lam s)) ∧
  (∀ s a x v, (S s).pinnedPerturbation n (σ s) (lam s) a x (bifundamentalSumConj v) = EquationFibre.chargeConj 0 bifundamentalSumConj ((S s).pinnedPerturbation n (σ s) (lam s) a x v)) ∧
  (∀ δ, IsGaugeInvariantC1Open (fun s => (S s).metric) {z | z.2 ∈ (S z.1).nearSeedDomain δ}) ∧
  IsGaugeInvariantC1Open (fun s => (S s).metric) {z | (S z.1).metric.IsSmoothConfiguration z.2} ∧
  ∀ s (Xp : 𝒜.LocalFamily (RepresentationSpace → EquationFibre 2 2 RepresentationSpace)) c (O : Set X), IsOpen O → (∀ a, ∀ x ∈ 𝒜.chartTargetOver O a, ∀ᶠ y in 𝓝 x, Xp a y (c.matterField a y) = 0) →
    (S s).metric.IsPerturbedSolution firstRepCouplings 0 ((S s).pinnedPerturbation n (σ s) (lam s) + Xp) c → (S s).IsPinnedSolutionOn n (σ s) (lam s) O c

def QuasiChartPullbackExists : Prop := ∀ δ₀ n, OrbitTubularNeighborhood δ₀ n → ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X)
  (B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜), ∀ (S : ConformalStructureData B) (Ω : Set X), ConformalStructureData.Admissible S Ω →
  ∀ (p : X) (Q : IsometricBallChart S.metric.frameGeometry Ω p) (c : Configuration 𝒜 2 2 RepresentationSpace),
  S.metric.IsSmoothConfiguration c → ∃ D : LocalConfiguration 2 2 RepresentationSpace, D.domain = ball 0 1 ∧ D.frame = Q.frame ∧ D.IsSmooth ∧
  (∀ u : X → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ u → ContDiffOn ℝ ∞ (u ∘ Q.map) (ball 0 1)) ∧
  (∀ σ lam (O : Set X) (U' : Set RealFourSpace), IsOpen U' → U' ⊆ ball 0 1 ∩ Q.map ⁻¹' O → ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ lam →
    (∀ q, lam q ≠ 1 → q ∈ Ω) → S.IsPinnedSolutionOn n σ lam O c →
    (D.restrict U').IsPinnedSolution n (S.conformalFactor ∘ Q.map) (fun y => σ * S.cutoff (Q.map y)) (lam ∘ Q.map)) ∧
  ∀ x ∈ ball (0 : RealFourSpace) 1, ∀ b, Q.map x ∈ (𝒜.chart b).source →
    let y := 𝒜.chart b (Q.map x)
    ‖D.spinor x‖ = ‖c.matterField b y‖ ∧ ‖antiSelfDualFieldStrength D.frame D.potential x‖ = ‖antiSelfDualFieldStrength (S.metric.frame b) (c.potential b) y‖ ∧ doubletFirstDefect 1 3 (D.spinor x) = doubletFirstDefect 1 3 (c.matterField b y) ∧
    (Q.map x ∈ Ω → distSeedOrbit (D.spinor x) = distSeedOrbit (c.matterField b y) ∧ seedOrbitPolynomial (D.spinor x) = seedOrbitPolynomial (c.matterField b y) ∧
      ‖twistedCovariantDeriv D.frame (S.conformalFactor ∘ Q.map) D.potential D.spinor x‖ = ‖twistedCovariantDeriv (S.metric.frame b) (𝒜.localize S.conformalFactor b) (c.potential b) (c.matterField b) y‖ ∧
      ‖D.frame.connectionFormJKPart x‖ = ‖(S.metric.frame b).connectionFormJKPart y‖ ∧ ‖quarterComplexGradient D.frame (S.conformalFactor ∘ Q.map) x‖ = ‖quarterComplexGradient (S.metric.frame b) (𝒜.localize S.conformalFactor b) y‖ ∧
      ∀ ε, (S.metric.frame b).IsApproxParallelComplexStructureAt (𝒜.localize S.conformalFactor b) ε y → D.frame.IsApproxParallelComplexStructureAt (S.conformalFactor ∘ Q.map) ε x)

def GlobalUnitaryGaugePatching : Prop := ∀ δ₀ n, OrbitTubularNeighborhood δ₀ n → ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X)
  (B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜), ∀ (S : ConformalStructureData B) (Ω : Set X), ConformalStructureData.Admissible S Ω →
  ∀ (c : Configuration 𝒜 2 2 RepresentationSpace) (O : Set X), S.metric.IsSmoothConfiguration c → IsOpen O → O ⊆ Ω →
  S.IsNearSeedOrbit c O δ₀ → ∃ α φ, S.IsUnitaryGaugeOver c O δ₀ α φ ∧
  (∀ lam, (∀ p ∈ O, S.cutoff p = 1 ∧ 1 ≤ lam p) → S.IsPinnedSolutionOn n 1 lam O c →
    ∀ a, IsUnitaryGaugeSolution (S.metric.frame a) (𝒜.chartTargetOver O a) (𝒜.localize S.conformalFactor a) (𝒜.localize lam a) (α a) (φ a)) ∧
  ∀ χ : X → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ → tsupport (fun p => 1 - χ p) ⊆ O →
    ∃ c' : Configuration 𝒜 2 2 RepresentationSpace, S.metric.IsSmoothConfiguration c' ∧
      (∀ a, ∀ x ∈ 𝒜.chartTarget a, 𝒜.localize χ a x = 1 → c'.potential a x = c.potential a x ∧ c'.matterField a x = c.matterField a x) ∧
      ∀ a, ((S.metric.localConfiguration c' a).restrict (𝒜.chartTargetOver O a)).IsLocallyGaugeEquivalent
        (fun y => seedPotential (S.metric.frame a) (𝒜.localize S.conformalFactor a) y + 𝒜.localize χ a y • α a y) fun y => firstRepBasePointAtOne + 𝒜.localize χ a y • φ a y

def ScalarsCurrentsChartIndependent : Prop := ∀ δ₀ n, OrbitTubularNeighborhood δ₀ n → ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X)
  (B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜), ∀ (S : ConformalStructureData B) (Ω : Set X), ConformalStructureData.Admissible S Ω →
  (∀ c, S.metric.IsSmoothConfiguration c → 𝒜.IsContinuous (S.antiSelfDualFieldStrengthSq c) ∧ 𝒜.IsContinuous (fun a x => ‖c.matterField a x‖) ∧ ∀ u : X → ℝ, Continuous u →
    tsupport u ⊆ Ω → 𝒜.IsContinuous (fun a x => 𝒜.localize u a x * S.localDefectDensity c a x) ∧
      𝒜.IsContinuous (fun a x => 𝒜.localize u a x * S.sqResidual c a x) ∧ 𝒜.IsContinuous (fun a x => 𝒜.localize u a x * distSeedOrbit (c.matterField a x) ^ 2) ∧
      𝒜.IsContinuous fun a x => 𝒜.localize u a x * ‖twistedCovariantDeriv (S.metric.frame a) (𝒜.localize S.conformalFactor a) (c.potential a) (c.matterField a) x‖ ^ 2) ∧
  ∀ c O α φ, S.metric.IsSmoothConfiguration c → IsOpen O → O ⊆ Ω → S.IsUnitaryGaugeOver c O δ₀ α φ →
    let B0 := fun a => seedCovariantDeriv (S.metric.frame a) (𝒜.localize S.conformalFactor a) (φ a)
    let B' := fun a => twistedCovariantDeriv (S.metric.frame a) (𝒜.localize S.conformalFactor a) (fun z => seedPotential (S.metric.frame a) (𝒜.localize S.conformalFactor a) z + α a z)
      fun z => firstRepBasePointAtOne + φ a z
    (∀ u : X → ℝ, Continuous u → tsupport u ⊆ O → 𝒜.IsContinuous (fun a x => 𝒜.localize u a x * ‖α a x‖ ^ 2) ∧
      𝒜.IsContinuous (fun a x => 𝒜.localize u a x * ‖φ a x‖ ^ 2) ∧ 𝒜.IsContinuous (fun a x => 𝒜.localize u a x * ‖B0 a x‖ ^ 2) ∧
      𝒜.IsContinuous fun a x => 𝒜.localize u a x * polarizedMomentMapJKNorm (φ a x) ^ 2) ∧
    ∀ a b, ∀ x ∈ 𝒜.overlap a b ∩ 𝒜.chartTargetOver O a,
      symbolPairingCurrent (α a x) (φ a x) = pullbackTensorMap (S.metric.frameGeometry.transitionRotation a b x) 1 (symbolPairingCurrent (α b (𝒜.transition a b x)) (φ b (𝒜.transition a b x))) ∧
      ∀ w, selfDualCurrentNonlinearPart w (B' a x) (B0 a x) (φ a x) =
        pullbackTensorMap (S.metric.frameGeometry.transitionRotation a b x) 1 (selfDualCurrentNonlinearPart w (B' b (𝒜.transition a b x)) (B0 b (𝒜.transition a b x)) (φ b (𝒜.transition a b x)))

def CutoffInterpolationResidualBound : Prop := ∃ δ₁ > 0, ∃ K > 0, ∀ (e : Frame) U f a φ (χ : RealFourSpace → ℝ), IsUnitaryGaugeSolution e U f (fun _ => 1) a φ →
  ContDiffOn ℝ ∞ χ U → ∀ x ∈ U, ‖φ x‖ ≤ δ₁ → 0 ≤ χ x → χ x ≤ 1 →
  let A' : GaugePotential 2 2 := fun y => seedPotential e f y + χ y • a y
  let Ψ' : RealFourSpace → RepresentationSpace := fun y => firstRepBasePointAtOne + χ y • φ y
  ‖principalSymbol bifundamentalDoubletFirstRep.symbol (twistedCovariantDeriv e f A' Ψ' x)‖ ≤ K * (‖covariantDeriv e (0 : Connection ℝ) χ x‖ + ‖a x‖) * ‖φ x‖ ∧
  ‖bifundamentalDoubletFirstRep.curvatureResidual firstRepCouplings e A' Ψ' x‖ ≤ K * (‖quarterTwistSelfDualCurvature e f x - unitSelfDualI‖ + ‖covariantDeriv e (0 : Connection ℝ) χ x‖ * ‖a x‖ + ‖a x‖ ^ 2 + ‖φ x‖ ^ 2)

def IrreducibleNearSeed : Prop := ∀ δ₀ n, OrbitTubularNeighborhood δ₀ n → ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X)
  (B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜), ∀ (S : ConformalStructureData B) (Ω : Set X), ConformalStructureData.Admissible S Ω →
  ConnectedSpace X → ∀ c, S.metric.IsSmoothConfiguration c →
  (∃ a, ∃ x ∈ 𝒜.chartTargetOver Ω a, distSeedOrbit (c.matterField a x) < δ₀) → S.metric.HasTrivialStabilizer c

def CompactnessOfSmallAntiSelfDualEnergy : Prop := ∀ (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (P : QuaternionicRepresentation r s V) (τ : GaugeFactor r s → ℝ), P.IsQuaternionicUnitary → ∃ ε₀ > 0, ∀ (X : Type) [TopologicalSpace X] [T2Space X]
  [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X)
  (B : LiftedPrincipalBundle P 𝒜) (M : ℝ → CompatibleMetric B) (N : ℝ → 𝒜.LocalFamily (V → EquationFibre r s V)) (z : ℕ → ℝ × Configuration 𝒜 r s V) (t₀ K : ℝ),
  CompatibleMetric.IsSmoothFamily M → IsEquivariantPointwisePerturbation B N → Tendsto (fun k => (z k).1) atTop (𝓝 t₀) →
  (∀ k, (M (z k).1).IsPerturbedSolution τ 0 (N (z k).1) (z k).2 ∧ ∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖(z k).2.matterField a x‖ ≤ K) →
  (∀ a, ∀ x ∈ 𝒜.chartTarget a, ∃ ρ > 0, closedBall x ρ ⊆ 𝒜.chartTarget a ∧ ∀ᶠ k in atTop,
    (∫ y in ball x ρ, ‖antiSelfDualFieldStrength ((M (z k).1).frame a) ((z k).2.potential a) y‖ ^ 2 * ((M (z k).1).frame a).volumeDensity y) ≤ ε₀) →
  ∃ (φ : ℕ → ℕ) (g : ℕ → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)) (c₀ : Configuration 𝒜 r s V), StrictMono φ ∧ (∀ k, B.IsGaugeTransformation (g k)) ∧
    (M t₀).IsPerturbedSolution τ 0 (N t₀) c₀ ∧ ∀ a,
      TendstoSmoothLocally atTop (𝒜.chartTarget a) (fun k => ((M (z (φ k)).1).applyGauge (g k) (z (φ k)).2).potential a) (c₀.potential a) ∧
      TendstoSmoothLocally atTop (𝒜.chartTarget a) (fun k => ((M (z (φ k)).1).applyGauge (g k) (z (φ k)).2).matterField a) (c₀.matterField a)

end MonopoleEquations
