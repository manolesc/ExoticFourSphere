import MonopoleEquations.APrioriEstimates.PerturbationAndUnitaryGauge
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Metric Set Filter
noncomputable section
namespace MonopoleEquations

def smoothStepUp (a t : ℝ) : ℝ := Real.smoothTransition (4 * (t - a) + 1)
def smoothWindow (a b t : ℝ) : ℝ := smoothStepUp a t * smoothStepUp (-b) (-t)

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}
namespace ConformalStructureData
variable (S : ConformalStructureData B)
def weightedIntegral (u : X → ℝ) (w : 𝒜.LocalFamily ℝ) : ℝ := S.metric.frameGeometry.integral fun a x => 𝒜.localize u a x * w a x
def unitaryGaugeNormSqDensity (α : Fin 𝒜.numCharts → GaugePotential 2 2) (φ : 𝒜.LocalFamily RepresentationSpace) : 𝒜.LocalFamily ℝ := fun a x =>
  ‖α a x‖ ^ 2 + ‖seedCovariantDeriv (S.metric.frame a) (𝒜.localize S.conformalFactor a) (φ a) x‖ ^ 2 + ‖φ a x‖ ^ 2
def windowedMatterNormSq (φ : 𝒜.LocalFamily RepresentationSpace) : ℝ := S.weightedIntegral (fun p => smoothWindow (1 / 2) 1 (S.depth p) ^ 2) fun a x => ‖φ a x‖ ^ 2
def cutoffDefectEnergy (ζ χ : X → ℝ) (c : Configuration 𝒜 2 2 RepresentationSpace) : ℝ := S.weightedIntegral (fun p => χ p * ζ p ^ 2) (S.localDefectDensity c) + S.weightedIntegral χ (S.antiSelfDualFieldStrengthSq c)
omit [MeasurableSpace X] in
structure IsUnitaryGaugeSolutionOnPositive (c : Configuration 𝒜 2 2 RepresentationSpace) (lam : X → ℝ) (δ₀ δ : ℝ) (α : Fin 𝒜.numCharts → GaugePotential 2 2) (φ : 𝒜.LocalFamily RepresentationSpace) : Prop where
  isSmoothConfiguration : S.metric.IsSmoothConfiguration c
  isUnitaryGauge : S.IsUnitaryGaugeOver c {p | 0 < S.depth p} δ₀ α φ
  norm_le : ∀ a, ∀ x ∈ 𝒜.chartTargetOver {p | 0 < S.depth p} a, ‖φ a x‖ ≤ δ
  isUnitaryGaugeSolution : ∀ a, IsUnitaryGaugeSolution (S.metric.frame a) (𝒜.chartTargetOver {p | 0 < S.depth p} a) (𝒜.localize S.conformalFactor a) (𝒜.localize lam a) (α a) (φ a)
structure APrioriHypotheses (Ω Y : Set X) (ζ lam : X → ℝ) (Xp : 𝒜.LocalFamily (RepresentationSpace → EquationFibre 2 2 RepresentationSpace)) (C j R K₁ W ε v η : ℝ) : Prop where
  quantitativeControl : S.QuantitativeControl Ω Y ζ C R W ε v
  add_ten_le : j + 10 ≤ R
  pos_and_le_one : 0 < W ∧ W ≤ 1
  nonneg_and_add_le_mul : 0 ≤ ε ∧ ε + v ≤ η * W
  isCouplingBoost : S.IsCouplingBoost lam j R K₁
  isInteriorPerturbation : S.IsInteriorPerturbation ζ Xp C ε
end ConformalStructureData
end

def ExponentialDecayInPinnedSet : Prop := ∀ δ₀ n, OrbitTubularNeighborhood δ₀ n → ∀ C : ℝ, ∃ δ₁ > 0, ∃ m > 0, ∃ K₁ K : ℝ, 0 < K ∧
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜),
  ∀ (S : ConformalStructureData B) (Ω Y : Set X) (ζ : X → ℝ) (R W ε v : ℝ), ConformalStructureData.QuantitativeControl S Ω Y ζ C R W ε v → 0 ≤ ε →
  ∀ (j : ℝ) lam c α φ, 2 ≤ j → j + 10 ≤ R → ε ≤ δ₁ → S.IsCouplingBoost lam j R K₁ → S.IsUnitaryGaugeSolutionOnPositive c lam δ₀ δ₁ α φ →
  ∀ i, 3 / 4 ≤ i → i ≤ j + 4 → S.weightedIntegral (fun p => smoothStepUp (i + 1 / 4) (S.depth p)) (S.unitaryGaugeNormSqDensity α φ) ≤
    K * Real.exp (-m * i) * S.windowedMatterNormSq φ + K * Real.exp (m * j) * ε ^ 2

def PinnedEnergyLeDensityIntegral : Prop := ∀ δ₀ n, OrbitTubularNeighborhood δ₀ n → ∀ C : ℝ, ∃ δ₁ > 0, ∃ K > 0,
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜),
  ∀ (S : ConformalStructureData B) (Ω Y : Set X) (ζ : X → ℝ) (R W ε v : ℝ), ConformalStructureData.QuantitativeControl S Ω Y ζ C R W ε v → 0 ≤ ε →
  ∀ lam c α φ, 4 ≤ R → ε ≤ 1 →
  S.IsUnitaryGaugeSolutionOnPositive c lam δ₀ δ₁ α φ → S.windowedMatterNormSq φ ≤ K * S.weightedIntegral (fun p => stepCutoff 2 (S.depth p) * ζ p ^ 2) (S.localDefectDensity c)

def DefectBoundOfSeedOutsideCutoff : Prop := ∀ δ₀ n, OrbitTubularNeighborhood δ₀ n → ∀ C K₀ : ℝ, ∃ K > 0,
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜),
  ∀ (S : ConformalStructureData B) (Ω Y : Set X) (ζ : X → ℝ) (R W ε v : ℝ), ConformalStructureData.QuantitativeControl S Ω Y ζ C R W ε v → 0 ≤ ε →
  ∀ (c : Configuration 𝒜 2 2 RepresentationSpace) (χ : X → ℝ) (O : Set X),
  ε ≤ 1 → S.metric.IsSmoothConfiguration c → ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ → (∀ p, 0 ≤ χ p ∧ χ p ≤ 1) → tsupport χ ⊆ Y →
  IsOpen O → tsupport (fun p => 1 - χ p) ⊆ O → (∀ p ∈ O, S.cutoff p = 1) →
  (∀ a, ((S.metric.localConfiguration c a).restrict (𝒜.chartTargetOver O a)).IsLocallyGaugeEquivalent (seedPotential (S.metric.frame a) (𝒜.localize S.conformalFactor a)) fun _ => firstRepBasePointAtOne) →
  (∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖c.matterField a x‖ ≤ K₀ ∧ (𝒜.localize ζ a x ≠ 1 → ‖selfDualFieldStrength (S.metric.frame a) (c.potential a) x‖ ≤ K₀)) →
  S.cutoffDefectEnergy ζ χ c ≤ K * (v + ε + S.weightedIntegral (fun p => χ p * ζ p ^ 2) (S.sqResidual c))

def UniformBoundOfPerturbedSolution : Prop := ∀ δ₀ n, OrbitTubularNeighborhood δ₀ n → ∀ C : ℝ, ∃ K > 0,
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜),
  ∀ (S : ConformalStructureData B) (Ω Y : Set X) (ζ : X → ℝ) (R W ε v : ℝ), ConformalStructureData.QuantitativeControl S Ω Y ζ C R W ε v → 0 ≤ ε →
  ∀ (σ : ℝ) lam Xp c (G : Set X), 0 ≤ σ → σ ≤ 1 →
  ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ lam → (∀ p, lam p ≠ 1 → p ∈ Ω) → S.IsInteriorPerturbation ζ Xp C ε →
  S.metric.IsPerturbedSolution firstRepCouplings 0 (S.pinnedPerturbation n σ lam + Xp) c → S.IsNearSeedOrbit c G 1 → (∀ p ∉ G, p ∈ Y ∧ lam =ᶠ[𝓝 p] fun _ => 1) →
  ∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖c.matterField a x‖ ≤ K ∧
    ((𝒜.chart a).symm x ∈ Y → 𝒜.localize lam a x = 1 → ‖selfDualFieldStrength (S.metric.frame a) (c.potential a) x‖ ≤ K)

def PotentialBoundOnTransitionZone : Prop := ∃ δ₁ > 0, ∀ δ₀ n, OrbitTubularNeighborhood δ₀ n → ∀ C : ℝ, ∃ K > 0,
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜),
  ∀ (S : ConformalStructureData B) (Ω Y : Set X) (ζ : X → ℝ) (R W ε v : ℝ), ConformalStructureData.QuantitativeControl S Ω Y ζ C R W ε v → 0 ≤ ε →
  ∀ (j : ℝ) lam c α φ, j + 10 ≤ R →
  ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ lam → (∀ p, S.depth p ≤ j + 4 → lam p = 1) → S.IsUnitaryGaugeSolutionOnPositive c lam δ₀ δ₁ α φ →
  S.IsPinnedSolutionOn n 1 lam {p | 0 < S.depth p} c → ∀ a, ∀ x ∈ 𝒜.chartTargetOver {p | 1 ≤ S.depth p ∧ S.depth p ≤ j + 3} a, ‖α a x‖ ≤ K

def APrioriIntegralEstimates : Prop := ∀ δ₀ n, OrbitTubularNeighborhood δ₀ n → ∀ C : ℝ, ∃ δ₁ > 0, ∃ j K₁ K : ℝ, 2 ≤ j ∧ 0 < K ∧
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜),
  ∀ (S : ConformalStructureData B) Ω Y ζ lam Xp R W ε v c δ, S.APrioriHypotheses Ω Y ζ lam Xp C j R K₁ W ε v δ₁ → δ ≤ δ₁ → δ ≤ δ₀ →
  c ∈ S.nearSeedDomain δ → S.metric.IsPerturbedSolution firstRepCouplings 0 (S.pinnedPerturbation n 1 lam + Xp) c →
  (∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖c.matterField a x‖ ≤ K) ∧ S.cutoffDefectEnergy ζ (fun p => stepCutoff j (S.depth p)) c ≤ K * (v + ε) ∧
  S.weightedIntegral (fun p => smoothStepUp 1 (S.depth p)) (fun a x => distSeedOrbit (c.matterField a x) ^ 2) ≤ K * (v + ε)

def APrioriEstimates : Prop := ∀ δ₀ n, OrbitTubularNeighborhood δ₀ n → ∀ C : ℝ, ∃ δ₁ > 0, ∃ j K₁ K : ℝ, 2 ≤ j ∧ 0 < K ∧ ∀ δ > 0, δ ≤ δ₁ → δ ≤ δ₀ →
  ∃ η > 0,
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜),
  ∀ (S : ConformalStructureData B) Ω Y ζ lam Xp R W ε v c, S.APrioriHypotheses Ω Y ζ lam Xp C j R K₁ W ε v η →
  c ∈ S.nearSeedDomain δ → S.metric.IsPerturbedSolution firstRepCouplings 0 (S.pinnedPerturbation n 1 lam + Xp) c →
  (∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖c.matterField a x‖ ≤ K) ∧ S.cutoffDefectEnergy ζ (fun p => stepCutoff j (S.depth p)) c ≤ K * (v + ε) ∧
  S.weightedIntegral (fun p => smoothStepUp 1 (S.depth p)) (fun a x => distSeedOrbit (c.matterField a x) ^ 2) ≤ K * (v + ε) ∧
  ∀ a, ∀ x ∈ 𝒜.chartTargetOver {p | -1 ≤ S.depth p} a, distSeedOrbit (c.matterField a x) ≤ δ / 2

def UnboostedSolutionEstimates : Prop := ∀ δ₀ n, OrbitTubularNeighborhood δ₀ n → ∀ C : ℝ, ∃ K > 0, ∀ δ > 0, ∃ η > 0,
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜),
  ∀ (S : ConformalStructureData B) Ω ζ R W ε v (σ : ℝ) c, S.QuantitativeControl Ω univ ζ C R W ε v → 10 ≤ R → 0 < W → W ≤ 1 → 0 ≤ ε →
  ε + v ≤ η * W → 0 ≤ σ → σ ≤ 1 → S.metric.IsPerturbedSolution firstRepCouplings 0 (S.pinnedPerturbation n σ fun _ => 1) c →
  (∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖c.matterField a x‖ ≤ K) ∧ S.cutoffDefectEnergy ζ (fun _ => 1) c ≤ K * (v + ε) ∧
  ∀ a, ∀ x ∈ 𝒜.chartTargetOver {p | -1 ≤ S.depth p} a, distSeedOrbit (c.matterField a x) < δ

def CompactModuliAlongPinnedPath : Prop := ∀ δ₀ n, OrbitTubularNeighborhood δ₀ n → ∀ C : ℝ, ∃ δ₁ > 0, ∃ j K₁ : ℝ, 2 ≤ j ∧ ∀ δ > 0, δ ≤ δ₁ → δ ≤ δ₀ →
  ∃ η > 0,
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜),
  ConnectedSpace X → ∀ (S : ℝ → ConformalStructureData B) Ω (lam : ℝ → X → ℝ) (Xp : ℝ → 𝒜.LocalFamily (RepresentationSpace → EquationFibre 2 2 RepresentationSpace)),
  IsSmoothStructureFamily S → (∀ s, (S s).Admissible Ω) → ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ (fun z : ℝ × X => lam z.1 z.2) →
  (∀ s p, lam s p ≠ 1 → p ∈ Ω) → IsEquivariantPointwisePerturbation B Xp →
  (∀ s ∈ Icc (0 : ℝ) 1, (∃ p, 0 ≤ (S s).depth p) ∧
    ∃ Y ζ R W ε v, (S s).APrioriHypotheses Ω Y ζ (lam s) (Xp s) C j R K₁ W ε v η) →
  IsCompactModuliFamily (fun s => (S s).metric) (fun _ => firstRepCouplings) (fun s => (S s).pinnedPerturbation n 1 (lam s) + Xp s)
    {z | z.2 ∈ (S z.1).nearSeedDomain δ} (Icc 0 1)

def CompactModuliUnboosted : Prop := ∀ δ₀ n, OrbitTubularNeighborhood δ₀ n → ∀ C : ℝ, ∃ η > 0,
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜),
  ConnectedSpace X →
  ∀ (S : ConformalStructureData B) Ω ζ R W ε v, S.QuantitativeControl Ω univ ζ C R W ε v → 10 ≤ R → 0 < W → W ≤ 1 → 0 ≤ ε →
  ε + v ≤ η * W → (∃ p, 0 ≤ S.depth p) →
  IsCompactModuliFamily (fun _ => S.metric) (fun _ => firstRepCouplings) (fun s => S.pinnedPerturbation n s fun _ => 1) {z | S.metric.IsSmoothConfiguration z.2} (Icc 0 1)

def DegreeInvariantUnderConformalChange : Prop := ∀ δ₀ n, OrbitTubularNeighborhood δ₀ n →
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜),
  ∀ (S : ConformalStructureData B) Ω (M' : CompatibleMetric B), S.Admissible Ω → S.metric.IsConformalRescaling M' S.conformalFactor →
  S.metric.IsCompactModuli firstRepCouplings (S.pinnedPerturbation n 0 fun _ => 1) {c | S.metric.IsSmoothConfiguration c} → ∀ k, HasEquationDegree S.metric firstRepCouplings (S.pinnedPerturbation n 0 fun _ => 1) {c | S.metric.IsSmoothConfiguration c} k →
  ∃ m, (m = k ∨ m = -k) ∧ HasEquationDegree M' firstRepCouplings 0 univ m

def DegreeEqBoostedPinnedDegree : Prop := ∀ δ₀ n, OrbitTubularNeighborhood δ₀ n → ∀ C : ℝ, ∃ δ₁ > 0, ∃ j : ℝ, 2 ≤ j ∧ ∀ δ > 0, δ ≤ δ₁ → δ ≤ δ₀ → ∃ η > 0,
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜),
  ConnectedSpace X → ∀ (S : ℝ → ConformalStructureData B) Ω R (M' : CompatibleMetric B), j + 10 ≤ R → ControlledStructureFamily S Ω C R η →
  (S 0).metric.IsConformalRescaling M' (S 0).conformalFactor → ∃ l₀ : ℝ, ∀ l, l₀ ≤ l → ∃ k m : ℤ, (m = k ∨ m = -k) ∧ HasEquationDegree M' firstRepCouplings 0 univ m ∧
    HasEquationDegree (S 1).metric firstRepCouplings ((S 1).pinnedPerturbation n 1 fun p => 1 + (l - 1) * smoothStepUp (R - 4) ((S 1).depth p)) ((S 1).nearSeedDomain δ) k

end MonopoleEquations
