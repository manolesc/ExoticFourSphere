import MonopoleEquations.RoundFourSphere.ClutchedBundleStatements
open scoped ContDiff Topology RealInnerProductSpace Quaternion Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations

def AntiSelfDualGaugeSystemExists : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (T : InversionChartPair X) (r s : ℕ) (v : TwoChartConnection r s),
  TwoChartConnection.IsSmoothAntiSelfDual v → Nonempty (AntiSelfDualGaugeSystem v T)

def FiniteIndexLinearConditions : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (T : InversionChartPair X) (r s : ℕ) (v : TwoChartConnection r s),
  TwoChartConnection.IsSmoothAntiSelfDual v → ∀ Γ : AntiSelfDualGaugeSystem v T,
  Γ.gaugeSystem.SatisfiesGlobalAxioms ∧ Γ.gaugeSystem.fieldEquation 0 0 = 0 ∧ IsFiniteIndex (Γ.gaugeSystem.deformationOperator 0 0) ∧ IsFiniteIndex (Γ.gaugeSystem.gaugeFixing 0 0 ∘L Γ.gaugeSystem.infinitesimalAction 0 0) ∧
  (∀ ξ, Γ.evalAtInfinity ξ = 0 → Γ.gaugeSystem.gaugeFixing 0 0 (Γ.gaugeSystem.infinitesimalAction 0 0 ξ) = 0 → ξ = 0) ∧ Dense (Γ.smoothAdjointSections : Set (Γ.scaledSystem.infinitesimalScale.CompletedLevel 7)) ∧
  (∀ ζ, Γ.evalAtInfinity (Γ.scaledSystem.infinitesimalScale.toCompletedLevel (7 + 2) ζ) = ζ.1 T.infinityChartIndex 0) ∧
  ∀ ξ, Γ.evalAtInfinity ξ = 0 → ξ ∈ closure {η | ∃ ζ, Γ.scaledSystem.infinitesimalScale.toCompletedLevel (7 + 2) ζ = η ∧ ζ.1 T.infinityChartIndex 0 = 0}

def ZeroSetCorrespondence : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (T : InversionChartPair X) (r s : ℕ) (v : TwoChartConnection r s),
  TwoChartConnection.IsSmoothAntiSelfDual v → ∀ Γ : AntiSelfDualGaugeSystem v T,
  Γ.connectionOfSection 0 = v ∧ (∀ u, Γ.gaugeSystem.fieldEquation 0 (Γ.toConfigCompletion u) = 0 ↔ (Γ.connectionOfSection u).IsSmoothAntiSelfDual) ∧
  (∀ x, Γ.gaugeSystem.fieldEquation 0 x = 0 → Γ.gaugeSystem.gaugeFixing 0 0 x ∈ Γ.smoothAdjointSections → ∃ u, Γ.toConfigCompletion u = x) ∧
  (∀ v' : TwoChartConnection r s, v'.IsSmoothAntiSelfDual → v'.clutchingMap = v.clutchingMap → ∃ u, Γ.connectionOfSection u = v') ∧
  (∀ u u', Γ.connectionOfSection u = Γ.connectionOfSection u' → u = u') ∧ Function.Injective Γ.toConfigCompletion

def BasedGaugeActionCompatible : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (T : InversionChartPair X) (r s : ℕ) (v : TwoChartConnection r s),
  TwoChartConnection.IsSmoothAntiSelfDual v → ∀ Γ : AntiSelfDualGaugeSystem v T,
  (∀ ξ u u', Γ.evalAtInfinity ξ = 0 → Γ.gaugeSystem.action 0 (Γ.gaugeSystem.expMap ξ) (Γ.toConfigCompletion u) = Γ.toConfigCompletion u' → ∃ h0 h1, (Γ.connectionOfSection u).BasedIsomorphism (Γ.connectionOfSection u') h0 h1) ∧
  (∀ ζ u, ∃ u', Γ.gaugeSystem.action 0 (Γ.gaugeSystem.expMap (Γ.scaledSystem.infinitesimalScale.toCompletedLevel (7 + 2) ζ)) (Γ.toConfigCompletion u) = Γ.toConfigCompletion u') ∧
  ∀ γ x, Γ.gaugeSystem.fieldEquation 0 x = 0 → Γ.gaugeSystem.fieldEquation 0 (Γ.gaugeSystem.action 0 γ x) = 0

def LinearizationOnSmoothSections : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (T : InversionChartPair X) (r s : ℕ) (v : TwoChartConnection r s),
  TwoChartConnection.IsSmoothAntiSelfDual v → ∀ Γ : AntiSelfDualGaugeSystem v T,
  (∀ a, Γ.gaugeSystem.linearizedEquation 0 0 a = 0 → Γ.gaugeSystem.gaugeFixing 0 0 a ∈ Γ.smoothAdjointSections → ∃ u, Γ.toConfigCompletion u = a ∧
    ∀ y, (codiffSelfDualOperator Frame.flat (adjointConnection v.potential) (fun y => (roundConformalFactor y)⁻¹ • (u.1 T.originChartIndex y).fst) y).snd = 0) ∧
  (∀ u : Γ.smoothConfigSections, v.IsAdjointOneForm (fun y => (roundConformalFactor y)⁻¹ • (u.1 T.originChartIndex y).fst) fun y => (roundConformalFactor y)⁻¹ • (u.1 T.infinityChartIndex y).fst) ∧
  (∀ u : Γ.smoothConfigSections, (∀ y, (u.1 T.originChartIndex y).fst = 0) → u = 0) ∧
  ∀ ξ ξ1, v.IsAdjointSection 0 ξ ξ1 → ∃ ζ u, ζ.1 T.infinityChartIndex = ξ1 ∧ Γ.gaugeSystem.infinitesimalAction 0 0 (Γ.scaledSystem.infinitesimalScale.toCompletedLevel (7 + 2) ζ) = Γ.toConfigCompletion u ∧
    ∀ y, (roundConformalFactor y)⁻¹ • (u.1 T.originChartIndex y).fst = -covariantDeriv Frame.flat (adjointConnection v.potential) ξ y

def HarmonicKernelFinrankLe : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (T : InversionChartPair X) (r s : ℕ) (v : TwoChartConnection r s),
  TwoChartConnection.IsSmoothAntiSelfDual v → ∀ Γ : AntiSelfDualGaugeSystem v T, ∀ H : Submodule ℝ Γ.ConfigCompletion, FiniteDimensional ℝ H →
  (∀ a ∈ H, Γ.gaugeSystem.linearizedEquation 0 0 a = 0 ∧ Γ.gaugeSystem.gaugeFixing 0 0 a ∈ Γ.smoothAdjointSections) → (∀ ξ, Γ.evalAtInfinity ξ = 0 → Γ.gaugeSystem.infinitesimalAction 0 0 ξ ∈ H → ξ = 0) →
  Module.finrank ℝ H ≤ v.codiffSelfDualKernelDim

def CompletionTopologyCompatible : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (T : InversionChartPair X) (r s : ℕ) (v : TwoChartConnection r s),
  TwoChartConnection.IsSmoothAntiSelfDual v → ∀ Γ : AntiSelfDualGaugeSystem v T,
  (∀ L, IsCompact L → ∃ C, ∀ u u', ∀ y ∈ L, ∀ j ≤ 2,
    ‖iteratedFDeriv ℝ j (Γ.connectionOfSection u).potential y - iteratedFDeriv ℝ j (Γ.connectionOfSection u').potential y‖ ≤ C * ‖Γ.toConfigCompletion u - Γ.toConfigCompletion u'‖ ∧
    ‖iteratedFDeriv ℝ j (Γ.connectionOfSection u).potentialAtInfinity y - iteratedFDeriv ℝ j (Γ.connectionOfSection u').potentialAtInfinity y‖ ≤ C * ‖Γ.toConfigCompletion u - Γ.toConfigCompletion u'‖) ∧
  (∀ (ι : Type) (l : Filter ι) (u : ι → Γ.smoothConfigSections), TendstoSmoothLocally l univ (fun n => (Γ.connectionOfSection (u n)).potential) v.potential →
    TendstoSmoothLocally l univ (fun n => (Γ.connectionOfSection (u n)).potentialAtInfinity) v.potentialAtInfinity → Tendsto (fun n => Γ.toConfigCompletion (u n)) l (𝓝 0)) ∧
  ∀ w, v.IsSmoothCurve w → ∃ u : ℝ → Γ.smoothConfigSections, (∀ t, Γ.connectionOfSection (u t) = w t) ∧ u 0 = 0 ∧ ContDiff ℝ ∞ fun t => Γ.toConfigCompletion (u t)

def AntiSelfDualCurvatureMapSmooth : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (T : InversionChartPair X) (r s : ℕ) (v : TwoChartConnection r s),
  TwoChartConnection.IsSmoothAntiSelfDual v → ∀ Γ : AntiSelfDualGaugeSystem v T, (Γ.bundleData.bundle.antiSelfDualCocycle Γ.bundleData.bundle.adjointCocycle).IsOrthogonalCocycle ∧
  ∃ (σ : InnerProductScale (Γ.bundleData.bundle.antiSelfDualCocycle Γ.bundleData.bundle.adjointCocycle).smoothSections) (Fm : Γ.ConfigCompletion → σ.CompletedLevel 7), IsEquivalentToCoordinateNorm σ ∧ ContDiff ℝ ∞ Fm ∧
    ∀ u, ∃ f, Fm (Γ.toConfigCompletion u) = σ.toCompletedLevel 7 f ∧ ∀ y, f.1 T.originChartIndex y = roundConformalFactor y ^ 2 • antiSelfDualFieldStrength Frame.flat (Γ.connectionOfSection u).potential y

def CenterAndScaleSmooth : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (T : InversionChartPair X) (r s : ℕ) (v : TwoChartConnection r s),
  TwoChartConnection.IsSmoothAntiSelfDual v → ∀ Γ : AntiSelfDualGaugeSystem v T, ∃ n : Γ.ConfigCompletion → (RealFourSpace × ℝ) × ℝ, ContDiff ℝ 1 n ∧
  ∀ u, (Γ.connectionOfSection u).IsSmoothAntiSelfDual → n (Γ.toConfigCompletion u) = ((Γ.connectionOfSection u).centreAndScale, (Γ.connectionOfSection u).energy)

def FramedCurvatureSmooth : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (T : InversionChartPair X) (r s : ℕ) (v : TwoChartConnection r s),
  TwoChartConnection.IsSmoothAntiSelfDual v → ∀ Γ : AntiSelfDualGaugeSystem v T, ∀ p : RealFourSpace, p ≠ 0 → ∃ n : Γ.ConfigCompletion → SelfDualTensor (InfinitesimalGaugeAlgebra r s), ContDiff ℝ 1 n ∧
  ∀ u, (Γ.connectionOfSection u).IsSmoothAntiSelfDual → n (Γ.toConfigCompletion u) = (Γ.connectionOfSection u).framedAntiSelfDualFieldStrength p

def CoupledOperatorFamilySurjectiveFiniteKernel : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (T : InversionChartPair X) (r s : ℕ) (v : TwoChartConnection r s),
  TwoChartConnection.IsSmoothAntiSelfDual v → ∀ Γ : AntiSelfDualGaugeSystem v T, ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]
  (P : QuaternionicRepresentation r s V) (S : RoundClutchedBundle v P T), P.IsQuaternionicUnitary →
  ∃ (σ : InnerProductScale S.bundle.negativeActionCocycle.smoothSections) (σ' : InnerProductScale S.bundle.positiveActionCocycle.smoothSections) (T₀ : σ.CompletedLevel 8 →L[ℝ] σ'.CompletedLevel 7)
    (B : Γ.ConfigCompletion →L[ℝ] σ.CompletedLevel 8 →L[ℝ] σ'.CompletedLevel 7), IsEquivalentToCoordinateNorm σ ∧ Function.Surjective T₀ ∧ FiniteDimensional ℝ T₀.ker ∧
    ∀ u, (Γ.connectionOfSection u).IsSmoothAntiSelfDual → ∀ x, (T₀ + B (Γ.toConfigCompletion u)) x = 0 ↔ ∃ ψ, σ.toCompletedLevel 8 ψ = x ∧
      ∀ y, P.chiralOperatorAdjoint Frame.stereographicSphere ((Γ.connectionOfSection u).roundPotentials 0) (ψ.1 T.originChartIndex) y = 0

def KernelFrameDerivDiffBoundedByNorm : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (T : InversionChartPair X) (r s : ℕ) (v : TwoChartConnection r s),
  TwoChartConnection.IsSmoothAntiSelfDual v → ∀ Γ : AntiSelfDualGaugeSystem v T, ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]
  (P : QuaternionicRepresentation r s V), P.IsQuaternionicUnitary → ∃ (m : ℕ) (U : Set Γ.ConfigCompletion) (o : Γ.smoothConfigSections → Fin m → RealFourSpace → V), U ∈ 𝓝 (0 : Γ.ConfigCompletion) ∧
    (∀ u, Γ.toConfigCompletion u ∈ U → (Γ.connectionOfSection u).IsSmoothAntiSelfDual → (Γ.connectionOfSection u).IsOrthonormalKernelBasis P (o u)) ∧
    ∀ L, IsCompact L → ∃ C, ∀ u u', Γ.toConfigCompletion u ∈ U → Γ.toConfigCompletion u' ∈ U → (Γ.connectionOfSection u).IsSmoothAntiSelfDual → (Γ.connectionOfSection u').IsSmoothAntiSelfDual →
      ∀ i, ∀ y ∈ L, ∀ j ≤ 2,
        ‖iteratedFDeriv ℝ j (o u i) y - iteratedFDeriv ℝ j (o u' i) y‖ ≤ C * ‖Γ.toConfigCompletion u - Γ.toConfigCompletion u'‖

def InvariantFunctionalDerivCondition : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (T : InversionChartPair X) (r s : ℕ) (v : TwoChartConnection r s),
  TwoChartConnection.IsSmoothAntiSelfDual v → ∀ Γ : AntiSelfDualGaugeSystem v T, ∀ (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  (N : TwoChartConnection r s → Z) (n : Γ.ConfigCompletion → Z) (n' : Γ.ConfigCompletion →L[ℝ] Z), HasFDerivAt n n' 0 →
  (∀ u, (Γ.connectionOfSection u).IsSmoothAntiSelfDual → n (Γ.toConfigCompletion u) = N (Γ.connectionOfSection u)) →
  (∀ v' v'' h0 h1, v'.IsSmoothAntiSelfDual → v''.IsSmoothAntiSelfDual → v'.BasedIsomorphism v'' h0 h1 → N v'' = N v') → v.CurveDerivativesSpan N →
  (∀ ξ, Γ.evalAtInfinity ξ = 0 → n' (Γ.gaugeSystem.infinitesimalAction 0 0 ξ) = 0) ∧ ∀ z, ∃ a, Γ.gaugeSystem.linearizedEquation 0 0 a = 0 ∧ n' a = z

def InvariantLevelSetHasLocalChart : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (T : InversionChartPair X) (r s : ℕ) (v : TwoChartConnection r s),
  TwoChartConnection.IsSmoothAntiSelfDual v → ∀ Γ : AntiSelfDualGaugeSystem v T, ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]
  (P : QuaternionicRepresentation r s V) (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  (N : TwoChartConnection r s → Z) (n : Γ.ConfigCompletion → Z), P.IsQuaternionicUnitary → ContDiff ℝ 1 n →
  (∀ u, (Γ.connectionOfSection u).IsSmoothAntiSelfDual → n (Γ.toConfigCompletion u) = N (Γ.connectionOfSection u)) →
  (∀ v' v'' h0 h1, v'.IsSmoothAntiSelfDual → v''.IsSmoothAntiSelfDual → v'.BasedIsomorphism v'' h0 h1 → N v'' = N v') → v.CurveDerivativesSpan N →
  ∃ d, d + Module.finrank ℝ Z ≤ v.codiffSelfDualKernelDim ∧ v.HasBoundedDistortionLocalChart P (fun v' => N v' = N v) d

end MonopoleEquations
