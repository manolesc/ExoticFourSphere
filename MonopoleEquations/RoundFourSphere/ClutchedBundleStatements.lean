import MonopoleEquations.RoundFourSphere.WeightedSectionStatements
import MonopoleEquations.SectionSpacesAndFibreAlgebras.GaugeGroupAndDeformationHypotheses
open scoped ContDiff Topology RealInnerProductSpace Quaternion Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def BoundedDilationParametrizationOfLevelSet : Prop := ∀ d : ℕ,
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
  ∀ (E' : Type) [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'],
  ∀ (F : E → E') (L : E →L[ℝ] E') (x₀ : E),
  HasStrictFDerivAt F L x₀ → IsClosed (L.range : Set E') → FiniteDimensional ℝ L.ker →
  Module.finrank ℝ L.ker ≤ d → ∀ N₀ ∈ 𝓝 x₀, ∃ U ∈ 𝓝 x₀, ∃ (A : Set (StandardInnerSpace d)) (c : StandardInnerSpace d → E) (K : NNReal),
    U ⊆ N₀ ∧ Bornology.IsBounded A ∧ LipschitzOnWith K c A ∧ c '' A = {x ∈ U | F x = F x₀}

def BasedGaugeSliceBoundedDilationChart : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
  ∀ (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y],
  ∀ (L : Type) [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L],
  ∀ (L' : Type) [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'],
  ∀ (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z],
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
  ∀ (G : Type) [Group G] [FiniteDimensional ℝ Z]
  [FiniteDimensional ℝ E] (𝒢 : ParametrizedGaugeSystem X Y L L' G) (t : ℝ) (x₀ : X) (ev : L →L[ℝ] E) (S : Submodule ℝ L')
  (n : X → Z) (n' : X →L[ℝ] Z), 𝒢.SatisfiesGlobalAxioms → 𝒢.fieldEquation t x₀ = 0 → IsFiniteIndex (𝒢.deformationOperator t x₀) → IsFiniteIndex (𝒢.gaugeFixing t x₀ ∘L 𝒢.infinitesimalAction t x₀) →
  (∀ ξ, ev ξ = 0 → 𝒢.gaugeFixing t x₀ (𝒢.infinitesimalAction t x₀ ξ) = 0 → ξ = 0) → Dense (S : Set L') → HasStrictFDerivAt n n' x₀ →
  (∀ ξ, ev ξ = 0 → n' (𝒢.infinitesimalAction t x₀ ξ) = 0) → (∀ z, ∃ a, 𝒢.linearizedEquation t x₀ a = 0 ∧ n' a = z) →
  ∃ (W : Submodule ℝ L') (H : Submodule ℝ X) (d : ℕ), W ≤ S ∧ FiniteDimensional ℝ H ∧
    (∀ a ∈ H, 𝒢.linearizedEquation t x₀ a = 0 ∧ 𝒢.gaugeFixing t x₀ a ∈ W) ∧ (∀ ξ, ev ξ = 0 → 𝒢.infinitesimalAction t x₀ ξ ∈ H → ξ = 0) ∧
    d + Module.finrank ℝ Z = Module.finrank ℝ H ∧ ∀ N₀ ∈ 𝓝 x₀, ∃ (D : Set (StandardInnerSpace d)) (c : StandardInnerSpace d → X) (K : NNReal),
      Bornology.IsBounded D ∧ LipschitzOnWith K c D ∧
      (∀ ζ ∈ D, c ζ ∈ N₀ ∧ 𝒢.fieldEquation t (c ζ) = 0 ∧ 𝒢.gaugeFixing t x₀ (c ζ - x₀) ∈ W) ∧
      ∀ᶠ x in 𝓝 x₀, ∃ ξ, ev ξ = 0 ∧ 𝒢.gaugeFixing t x₀ (𝒢.action t (𝒢.expMap ξ) x - x₀) ∈ W ∧
        (𝒢.fieldEquation t (𝒢.action t (𝒢.expMap ξ) x) = 0 → n (𝒢.action t (𝒢.expMap ξ) x) = n x₀ → 𝒢.action t (𝒢.expMap ξ) x ∈ c '' D)

def ExistsBoundedDilationOrthonormalKernelFrame : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
  ∀ (E' : Type) [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'],
  ∀ (T₀ : E →L[ℝ] E') (B : X →L[ℝ] E →L[ℝ] E')
  (b : E →L[ℝ] E →L[ℝ] ℝ), Function.Surjective T₀ → FiniteDimensional ℝ T₀.ker → (∀ u w, b u w = b w u) →
  (∀ u, u ≠ 0 → 0 < b u u) → ∃ (m : ℕ) (U : Set X) (e : X → Fin m → E) (K : NNReal), U ∈ 𝓝 (0 : X) ∧
    LipschitzOnWith K e U ∧ ∀ x ∈ U, (∀ i, (T₀ + B x) (e x i) = 0) ∧
      (∀ i j, b (e x i) (e x j) = if i = j then 1 else 0) ∧
      ∀ u, (T₀ + B x) u = 0 → u ∈ Submodule.span ℝ (range (e x))

def ExistsCompactInversionChartManifold : Prop := ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace RealFourSpace X) (_ : MeasurableSpace X),
  T2Space X ∧ CompactSpace X ∧ IsManifold (𝓡 4) ∞ X ∧ BorelSpace X ∧ Nonempty (InversionChartPair X)

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]

def TwoChartConnection.roundPotentials (v : TwoChartConnection r s) : Fin 2 → GaugePotential r s := ![fun y => roundConformalFactor y • v.potential y, fun y => roundConformalFactor y • v.potentialAtInfinity y]

def TwoChartConnection.addRoundOneForm (v : TwoChartConnection r s) (u : Fin 2 → GaugePotential r s) : TwoChartConnection r s :=
  ⟨v.clutchingMap, fun y => v.potential y + (roundConformalFactor y)⁻¹ • u 0 y, fun y => v.potentialAtInfinity y + (roundConformalFactor y)⁻¹ • u 1 y⟩

structure RoundClutchedBundle (v : TwoChartConnection r s) (P : QuaternionicRepresentation r s V) (T : InversionChartPair X) where
  bundle : LiftedPrincipalBundle P T.toFiniteAtlas
  metric : CompatibleMetric bundle
  transition_eq_clutching : bundle.liftedTransition = clutchingCocycle v.clutchingMap
  frame_eq_stereographicSphere : ∀ a, metric.frame a = Frame.stereographicSphere

abbrev InversionChartPair.originChartIndex (T : InversionChartPair X) : Fin T.toFiniteAtlas.numCharts := (0 : Fin 2)
abbrev InversionChartPair.infinityChartIndex (T : InversionChartPair X) : Fin T.toFiniteAtlas.numCharts := (1 : Fin 2)

def ClutchedBundleFlatCorrespondence : Prop := ForallRepresentation fun r s _ _ _ P _ => ∀ (X : Type) [TopologicalSpace X] [T2Space X]
  [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X]
  (T : InversionChartPair X), ∀ v : TwoChartConnection r s, v.IsSmoothAntiSelfDual → Nonempty (RoundClutchedBundle v P T) ∧
  ConnectedSpace X ∧ (∀ a, T.toFiniteAtlas.chartTarget a = univ) ∧ ∀ S : RoundClutchedBundle v P T,
  (∀ v' : TwoChartConnection r s, v'.IsSmoothAntiSelfDual → v'.clutchingMap = v.clutchingMap → S.metric.IsConnection v'.roundPotentials) ∧
  (∀ u, u ∈ S.bundle.negativeActionCocycle.smoothSections ↔ IsWeightedSection 0 (fun y => P.negativeAction (clutchingTransition v.clutchingMap y)) (u T.originChartIndex) (u T.infinityChartIndex)) ∧
  (∀ u, u ∈ S.bundle.positiveActionCocycle.smoothSections ↔ IsWeightedSection 0 (fun y => P.positiveAction (clutchingTransition v.clutchingMap y)) (u T.originChartIndex) (u T.infinityChartIndex)) ∧
  (∀ u, u ∈ S.bundle.adjointCocycle.smoothSections ↔ v.IsAdjointSection 0 (u T.originChartIndex) (u T.infinityChartIndex)) ∧
  (∀ u, u ∈ (S.bundle.cotangentTensorCocycle S.bundle.adjointCocycle).smoothSections ↔
    v.IsAdjointOneForm (fun y => (roundConformalFactor y)⁻¹ • u T.originChartIndex y) fun y => (roundConformalFactor y)⁻¹ • u T.infinityChartIndex y) ∧
  (∀ f : T.toFiniteAtlas.LocalFamily ℝ, T.toFiniteAtlas.IsContinuous f → Integrable (fun y => f T.originChartIndex y * (roundConformalFactor y ^ 4)⁻¹) ∧
    S.metric.frameGeometry.integral f = ∫ y, f T.originChartIndex y * (roundConformalFactor y ^ 4)⁻¹) ∧
  (∀ u ∈ (S.bundle.cotangentTensorCocycle S.bundle.adjointCocycle).smoothSections, (∀ a : Fin 2, (v.addRoundOneForm u).roundPotentials a = v.roundPotentials a + u a) ∧
    ((v.addRoundOneForm u).IsSmoothAntiSelfDual ↔ ∀ y, selfDualFieldStrength Frame.stereographicSphere (v.roundPotentials 0 + u T.originChartIndex) y = 0)) ∧
  (∀ v' : TwoChartConnection r s, v'.IsSmoothAntiSelfDual → v'.clutchingMap = v.clutchingMap → ∃ u ∈ (S.bundle.cotangentTensorCocycle S.bundle.adjointCocycle).smoothSections, v.addRoundOneForm u = v') ∧
  ∀ (g : T.toFiniteAtlas.LocalFamily (GaugeAmbientAlgebra r s)) (v' v'' : TwoChartConnection r s), S.bundle.IsGaugeTransformation g → g T.infinityChartIndex 0 = 1 → v'.clutchingMap = v.clutchingMap → v''.clutchingMap = v.clutchingMap →
    (∀ a, v''.roundPotentials a = gaugeTransform Frame.stereographicSphere (g a) (v'.roundPotentials a)) → v'.BasedIsomorphism v'' (g T.originChartIndex) (g T.infinityChartIndex)

def WeightedIntegralExtendsContinuously : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (T : InversionChartPair X),
  ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  (κ : TransitionCocycle T.toFiniteAtlas W) (σ : InnerProductScale κ.smoothSections) (m : ℕ) (wt : RealFourSpace → ℝ), κ.IsOrthogonalCocycle → IsEquivalentToCoordinateNorm σ → 4 ≤ m → Continuous wt →
  Integrable wt → ∃ b : σ.CompletedLevel m →L[ℝ] σ.CompletedLevel m →L[ℝ] ℝ, (∀ x y, b x y = b y x) ∧
    (∀ u w, b (σ.toCompletedLevel m u) (σ.toCompletedLevel m w) = ∫ y, wt y * ⟪u.1 T.originChartIndex y, w.1 T.originChartIndex y⟫) ∧
    ((∀ y, 0 < wt y) → ∀ x, x ≠ 0 → 0 < b x x)

def HigherNormJetBoundAndConvergence : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (T : InversionChartPair X),
  ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  (κ : TransitionCocycle T.toFiniteAtlas W) (σ : InnerProductScale κ.smoothSections), κ.IsOrthogonalCocycle → IsEquivalentToCoordinateNorm σ →
  (∀ (W' : Type) [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']
    (f : RealFourSpace → W →L[ℝ] W') a L, ContDiff ℝ ∞ f → IsCompact L → ∃ C, ∀ u : κ.smoothSections, ∀ y ∈ L, ∀ j ≤ 2,
      ‖iteratedFDeriv ℝ j (fun y => f y (u.1 a y)) y‖ ≤ C * ‖σ.toCompletedLevel 8 u‖) ∧
  ∀ (ι : Type) (l : Filter ι) (u : ι → κ.smoothSections), (∀ a, TendstoSmoothLocally l univ (fun n => (u n).1 a) 0) →
    ∀ m, Tendsto (fun n => σ.toCompletedLevel m (u n)) l (𝓝 0)

abbrev ZeroDimensionalInnerProductSpace : Type := EuclideanSpace ℝ (Fin 0)

def zeroRepresentation (r s : ℕ) : QuaternionicRepresentation r s ZeroDimensionalInnerProductSpace := ⟨0, fun _ => 0⟩

structure ScaledGaugeSystem.LevelSevenCompletion {SX SY SL SA ST : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
    [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST]
    (𝒮 : ScaledGaugeSystem SX SY SL SA ST) where
  gaugeGroup : Type
  [instGroupGaugeGroup : Group gaugeGroup]
  gaugeSystem : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (7 + 1)) (𝒮.equationScale.CompletedLevel 7) (𝒮.infinitesimalScale.CompletedLevel (7 + 2)) (𝒮.infinitesimalScale.CompletedLevel 7) gaugeGroup
  groupEmbedding : gaugeGroup → 𝒮.algebraScale.CompletedLevel (7 + 2)
  isLevelCompletion : 𝒮.IsLevelCompletion 7 univ gaugeSystem groupEmbedding

attribute [instance] ScaledGaugeSystem.LevelSevenCompletion.instGroupGaugeGroup

set_option maxHeartbeats 0 in
structure AntiSelfDualGaugeSystem (v : TwoChartConnection r s) (T : InversionChartPair X) where
  bundleData : RoundClutchedBundle v (zeroRepresentation r s) T
  deformationPath : DeformationPath bundleData.bundle
  metric_eq : ∀ t, deformationPath.metric t = bundleData.metric
  coupling_eq_zero : ∀ t, deformationPath.coupling t = 0
  perturbation_eq_zero : ∀ t, deformationPath.perturbation t = 0
  referencePotential_eq : ∀ t, deformationPath.referencePotential t = v.roundPotentials
  scaledSystem : bundleData.bundle.ScaledSystem
  isGeodesic : deformationPath.IsGeometric scaledSystem
  completedRealization : ScaledGaugeSystem.LevelSevenCompletion scaledSystem

namespace AntiSelfDualGaugeSystem
variable {v : TwoChartConnection r s} {T : InversionChartPair X} (Γ : AntiSelfDualGaugeSystem v T)
abbrev smoothConfigSections := Γ.bundleData.bundle.configCocycle.smoothSections
abbrev ConfigCompletion := Γ.scaledSystem.configScale.CompletedLevel (7 + 1)
abbrev gaugeSystem := Γ.completedRealization.gaugeSystem
def toConfigCompletion : Γ.smoothConfigSections →ₗ[ℝ] Γ.ConfigCompletion := Γ.scaledSystem.configScale.toCompletedLevel (7 + 1)
def connectionOfSection (u : Γ.smoothConfigSections) : TwoChartConnection r s := v.addRoundOneForm fun a y => (u.1 a y).fst
def evalAtInfinity : Γ.scaledSystem.infinitesimalScale.CompletedLevel (7 + 2) →L[ℝ] InfinitesimalGaugeAlgebra r s := pointEvaluation Γ.scaledSystem.infinitesimalScale (7 + 2) T.infinityChartIndex 0
def smoothAdjointSections : Submodule ℝ (Γ.scaledSystem.infinitesimalScale.CompletedLevel 7) := LinearMap.range (Γ.scaledSystem.infinitesimalScale.toCompletedLevel 7)
end AntiSelfDualGaugeSystem

end MonopoleEquations
