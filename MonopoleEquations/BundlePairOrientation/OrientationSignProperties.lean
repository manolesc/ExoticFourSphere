import MonopoleEquations.BundlePairOrientation.SpinorDeformationPairs
import MonopoleEquations.ConnectionsAndCurvature.InversionChartsAndClutching
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations

def BundlePairAxioms : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X), ∀ (r s : ℕ),
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V],
  ∀ (P : QuaternionicRepresentation r s V) (B : LiftedPrincipalBundle P 𝒜) (M : CompatibleMetric B), QuaternionicRepresentation.IsQuaternionicUnitary P →
  B.spinorPair.IsAnticommutingSymbol M.frameGeometry ∧ B.deformationPair.IsAnticommutingSymbol M.frameGeometry ∧
  (∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
    ∀ κ : TransitionCocycle 𝒜 W, κ.IsOrthogonalCocycle → (B.codiffSelfDualPair κ).IsAnticommutingSymbol M.frameGeometry ∧ (B.codiffSelfDualPair κ).adjoint.IsAnticommutingSymbol M.frameGeometry) ∧
  (∀ i, (B.quaternionConjugationCocycle i).IsUnitConjugation ∧ (B.selfDualAdjointCocycle i).IsOrthogonalCocycle) ∧
  (∀ L : 𝒜.LocalFamily (V →L[ℝ] V), B.positiveActionCocycle.IsBundleIsomorphism B.positiveActionCocycle L → B.negativeActionCocycle.IsBundleMorphism B.negativeActionCocycle L →
    (∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ p, L a x * P.quaternionMul p = P.quaternionMul p * L a x) → B.spinorPair.IsIso B.spinorPair L L) ∧
  (∀ g, B.IsGaugeTransformation g → B.positiveActionCocycle.IsBundleIsomorphism B.positiveActionCocycle (fun a x => P.groupAction (g a x)) ∧ B.negativeActionCocycle.IsBundleIsomorphism B.negativeActionCocycle (fun a x => P.groupAction (g a x)) ∧
    B.adjointCocycle.IsBundleIsomorphism B.adjointCocycle (fun a x => InfinitesimalGaugeAlgebra.adjointAction (g a x)) ∧ (∀ i, (B.quaternionConjugationCocycle i).IsUnitSection fun a x => (g a x).1 i)) ∧
  (∀ i p, (B.quaternionConjugationCocycle i).IsUnitSection p → B.IsGaugeTransformation fun a x => GaugeAmbientAlgebra.mulSingle i (p a x))

def ExistsOperatorsWithSymbols : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X), ∀ (r s : ℕ),
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V],
  ∀ (P : QuaternionicRepresentation r s V) (B : LiftedPrincipalBundle P 𝒜) (M : CompatibleMetric B), QuaternionicRepresentation.IsQuaternionicUnitary P →
  (∀ (t : GaugeFactor r s → ℝ) (c : Configuration 𝒜 r s V), M.IsSmoothConfiguration c →
    (∃ T : B.deformationPair.sourceCocycle.smoothSections →ₗ[ℝ] B.deformationPair.targetCocycle.smoothSections,
      ∀ u a, ∀ x ∈ 𝒜.chartTarget a, (T u).1 a x = P.deformationOperator t (M.frame a) (c.potential a) (c.matterField a) (u.1 a) x) ∧
    ∀ T : B.deformationPair.sourceCocycle.smoothSections →ₗ[ℝ] B.deformationPair.targetCocycle.smoothSections,
      (∀ u a, ∀ x ∈ 𝒜.chartTarget a, (T u).1 a x = P.deformationOperator t (M.frame a) (c.potential a) (c.matterField a) (u.1 a) x) →
      IsFirstOrderWithSymbol M.frameGeometry B.deformationPair.symbol T) ∧
  (∀ A, M.IsConnection A → ∃ T : B.spinorPair.sourceCocycle.smoothSections →ₗ[ℝ] B.spinorPair.targetCocycle.smoothSections, IsFirstOrderWithSymbol M.frameGeometry B.spinorPair.symbol T ∧
    ∀ u a, ∀ x ∈ 𝒜.chartTarget a, (T u).1 a x = P.chiralOperator (M.frame a) (A a) (u.1 a) x) ∧
  ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
    ∀ (κ : TransitionCocycle 𝒜 W) Γ, κ.IsOrthogonalCocycle → κ.IsMetricConnection M.frameGeometry Γ →
    ∃ (T : (B.codiffSelfDualPair κ).sourceCocycle.smoothSections →ₗ[ℝ] (B.codiffSelfDualPair κ).targetCocycle.smoothSections) (Ts : (B.codiffSelfDualPair κ).targetCocycle.smoothSections →ₗ[ℝ] (B.codiffSelfDualPair κ).sourceCocycle.smoothSections),
      IsFirstOrderWithSymbol M.frameGeometry (B.codiffSelfDualPair κ).symbol T ∧ (∀ u a, ∀ x ∈ 𝒜.chartTarget a, (T u).1 a x = codiffSelfDualOperator (M.frame a) (Γ a) (u.1 a) x) ∧
      (∀ v a, ∀ x ∈ 𝒜.chartTarget a, (Ts v).1 a x =
        -covariantFirstOrderOperator (M.frame a) ((Γ a).orthogonalSum ((Γ a).selfDualTensor (M.frame a))) (codiffSelfDualSymbolAdjoint W) (v.1 a) x) ∧
      ∀ u v, M.frameGeometry.integral (fun a x => ⟪(T u).1 a x, v.1 a x⟫) = M.frameGeometry.integral fun a x => ⟪u.1 a x, (Ts v).1 a x⟫

def CodiffSelfDualFunctorial : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X), ∀ (r s : ℕ),
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V],
  ∀ (P : QuaternionicRepresentation r s V) (B : LiftedPrincipalBundle P 𝒜) (M : CompatibleMetric B), QuaternionicRepresentation.IsQuaternionicUnitary P →
  ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ (W₁ : Type) [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁] [FiniteDimensional ℝ W₁],
  ∀ (κ : TransitionCocycle 𝒜 W) (κ₁ : TransitionCocycle 𝒜 W₁), κ.IsOrthogonalCocycle → κ₁.IsOrthogonalCocycle →
  (∀ L, κ.IsBundleIsomorphism κ₁ L → (B.codiffSelfDualPair κ).IsIso (B.codiffSelfDualPair κ₁) (fun a x => oneFormMap (L a x)) (fun a x => scalarSelfDualMap (L a x)) ∧
    (B.codiffSelfDualPair κ).adjoint.IsIso (B.codiffSelfDualPair κ₁).adjoint (fun a x => scalarSelfDualMap (L a x)) fun a x => oneFormMap (L a x)) ∧
  (∀ (W₂ : Type) [NormedAddCommGroup W₂] [InnerProductSpace ℝ W₂] [FiniteDimensional ℝ W₂],
    ∀ (L : W₁ →L[ℝ] W₂) (L' : W →L[ℝ] W₁), oneFormMap (L ∘L L') = oneFormMap L ∘L oneFormMap L' ∧ scalarSelfDualMap (L ∘L L') = scalarSelfDualMap L ∘L scalarSelfDualMap L') ∧
  (oneFormMap (1 : W →L[ℝ] W) = 1 ∧ scalarSelfDualMap (1 : W →L[ℝ] W) = 1 ∧ ∀ (c : ℝ) (L L' : W →L[ℝ] W₁),
    oneFormMap (L + c • L') = oneFormMap L + c • oneFormMap L' ∧ scalarSelfDualMap (L + c • L') = scalarSelfDualMap L + c • scalarSelfDualMap L') ∧
  ∃ (s : OrthogonalSum (CotangentTensor W) (CotangentTensor W₁) →L[ℝ] CotangentTensor (OrthogonalSum W W₁))
    (t : OrthogonalSum (OrthogonalSum W (SelfDualTensor W)) (OrthogonalSum W₁ (SelfDualTensor W₁)) →L[ℝ] OrthogonalSum (OrthogonalSum W W₁) (SelfDualTensor (OrthogonalSum W W₁))),
    ((B.codiffSelfDualPair κ).orthogonalSum (B.codiffSelfDualPair κ₁)).IsIso (B.codiffSelfDualPair (κ.orthogonalSum κ₁)) (fun _ _ => s) (fun _ _ => t) ∧
    ((B.codiffSelfDualPair κ).adjoint.orthogonalSum (B.codiffSelfDualPair κ₁).adjoint).IsIso (B.codiffSelfDualPair (κ.orthogonalSum κ₁)).adjoint (fun _ _ => t) (fun _ _ => s) ∧
    ∀ (L : W →L[ℝ] W) (L₁ : W₁ →L[ℝ] W₁), oneFormMap (orthogonalSumMap L L₁) ∘L s = s ∘L orthogonalSumMap (oneFormMap L) (oneFormMap L₁) ∧
      scalarSelfDualMap (orthogonalSumMap L L₁) ∘L t = t ∘L orthogonalSumMap (scalarSelfDualMap L) (scalarSelfDualMap L₁)

def CodiffSelfDualSignProperties : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X), ∀ (r s : ℕ),
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V],
  ∀ (P : QuaternionicRepresentation r s V) (B : LiftedPrincipalBundle P 𝒜) (M : CompatibleMetric B), QuaternionicRepresentation.IsQuaternionicUnitary P →
  ∀ k : ℕ, ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ κ : TransitionCocycle 𝒜 W, κ.IsOrthogonalCocycle →
  (B.codiffSelfDualPair κ).adjoint.index M.frameGeometry = -M.codiffSelfDualIndex κ ∧
  (∀ f, (f = M.codiffSelfDualSign κ k ∨ f = M.codiffSelfDualAdjointSign κ k) → f (fun _ _ => 1) = 1 ∧
    f (fun _ _ => -1) = (if Even (M.codiffSelfDualIndex κ) then 1 else -1) ∧ ∀ L, κ.IsBundleIsomorphism κ L → (f L = 1 ∨ f L = -1) ∧
      (∀ L₁, 𝒜.EqOnTargets L₁ L → f L₁ = f L) ∧
      ∀ L₁, κ.IsBundleIsomorphism κ L₁ → κ.IsBundleIsomorphism κ (fun a x => L a x * L₁ a x) ∧ f (fun a x => L a x * L₁ a x) = f L * f L₁) ∧
  ∀ (W₁ : Type) [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁] [FiniteDimensional ℝ W₁],
    ∀ κ₁ : TransitionCocycle 𝒜 W₁, κ₁.IsOrthogonalCocycle → M.codiffSelfDualIndex (κ.orthogonalSum κ₁) = M.codiffSelfDualIndex κ + M.codiffSelfDualIndex κ₁ ∧
    (∀ L L₁, κ.IsBundleIsomorphism κ L → κ₁.IsBundleIsomorphism κ₁ L₁ → (κ.orthogonalSum κ₁).IsBundleIsomorphism (κ.orthogonalSum κ₁) (fun a x => orthogonalSumMap (L a x) (L₁ a x)) ∧
      M.codiffSelfDualSign (κ.orthogonalSum κ₁) k (fun a x => orthogonalSumMap (L a x) (L₁ a x)) = M.codiffSelfDualSign κ k L * M.codiffSelfDualSign κ₁ k L₁ ∧
      M.codiffSelfDualAdjointSign (κ.orthogonalSum κ₁) k (fun a x => orthogonalSumMap (L a x) (L₁ a x)) = M.codiffSelfDualAdjointSign κ k L * M.codiffSelfDualAdjointSign κ₁ k L₁) ∧
    ∀ s, κ.IsBundleIsomorphism κ₁ s → M.codiffSelfDualIndex κ₁ = M.codiffSelfDualIndex κ ∧ ∀ L L₁, κ.IsBundleIsomorphism κ L →
      (∀ a, ∀ x ∈ 𝒜.chartTarget a, L₁ a x ∘L s a x = s a x ∘L L a x) → κ₁.IsBundleIsomorphism κ₁ L₁ ∧
      M.codiffSelfDualSign κ₁ k L₁ = M.codiffSelfDualSign κ k L ∧ M.codiffSelfDualAdjointSign κ₁ k L₁ = M.codiffSelfDualAdjointSign κ k L

def AdjointGaugeSignEqOne : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X), ∀ (r s : ℕ),
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V],
  ∀ (P : QuaternionicRepresentation r s V) (B : LiftedPrincipalBundle P 𝒜) (M : CompatibleMetric B), QuaternionicRepresentation.IsQuaternionicUnitary P →
  ∀ (k : ℕ) g, B.IsGaugeTransformation g → M.codiffSelfDualSign B.adjointCocycle k (fun a x => InfinitesimalGaugeAlgebra.adjointAction (g a x)) = 1

def ImaginaryPerturbationAvoidsNonpos : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X),
  ∀ (κ κ' : TransitionCocycle 𝒜 ℍ) (g : 𝒜.LocalFamily ℍ), κ.IsUnitConjugation → κ'.IsUnitConjugation → κ.IsUnitSection g →
  ∃ w η, κ'.IsImaginarySection w ∧ κ.IsImaginarySection η ∧
    ∀ a, ∀ x ∈ 𝒜.chartTarget a, w a x = 0 → ∀ c : ℝ, c ≤ 0 → g a x * (1 + η a x) ≠ c

def UnitSectionSquaresTrivialOffZeros : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X),
  ∀ (κ κ' : TransitionCocycle 𝒜 ℍ) (g : 𝒜.LocalFamily ℍ), κ.IsUnitConjugation → κ'.IsUnitConjugation → κ.IsUnitSection g →
  ∃ (w h m : 𝒜.LocalFamily ℍ) (K : Set X), κ'.IsImaginarySection w ∧ κ.IsUnitSection h ∧ κ.IsUnitSection m ∧ IsClosed K ∧
    κ.IsUnitSection (fun a x => g a x * (h a x * h a x) * (m a x * m a x)) ∧
    IsOpen {p | w (𝒜.chartIndex p) (𝒜.chart (𝒜.chartIndex p) p) ≠ 0} ∧ K ⊆ {p | w (𝒜.chartIndex p) (𝒜.chart (𝒜.chartIndex p) p) ≠ 0} ∧
    (∀ a, 𝒜.chartTargetOver {p | w (𝒜.chartIndex p) (𝒜.chart (𝒜.chartIndex p) p) ≠ 0} a = {x ∈ 𝒜.chartTarget a | w a x ≠ 0}) ∧
    ∀ a, ∀ x ∈ 𝒜.chartTarget a, (𝒜.chart a).symm x ∉ K → g a x * (h a x * h a x) * (m a x * m a x) = 1

def QuaternionLeftMulSignEqOne : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X), ∀ (r s : ℕ),
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V],
  ∀ (P : QuaternionicRepresentation r s V) (B : LiftedPrincipalBundle P 𝒜) (M : CompatibleMetric B), QuaternionicRepresentation.IsQuaternionicUnitary P →
  ∀ (k : ℕ) (κ : TransitionCocycle 𝒜 ℍ), κ.IsUnitConjugation → Even (M.codiffSelfDualIndex κ) ∧ ∀ g, κ.IsUnitSection g →
  κ.IsBundleIsomorphism κ (fun a x => ContinuousLinearMap.mul ℝ ℍ (g a x)) ∧
  M.codiffSelfDualSign κ k (fun a x => ContinuousLinearMap.mul ℝ ℍ (g a x)) = 1

def ComplexBlockSignEqOne : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X), ∀ (r s : ℕ),
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V],
  ∀ (P : QuaternionicRepresentation r s V) (B : LiftedPrincipalBundle P 𝒜) (M : CompatibleMetric B), QuaternionicRepresentation.IsQuaternionicUnitary P →
  ∀ (k : ℕ) b π g, P.IsUnitChargeBlock b π → B.IsGaugeTransformation g →
  B.spinorPair.IsIso B.spinorPair (fun a x => P.groupAction (g a x) * π + (1 - π)) (fun a x => P.groupAction (g a x) * π + (1 - π)) ∧
  M.spinorSign k (fun a x => P.groupAction (g a x) * π + (1 - π)) = 1

def DoubletBlockSignEqOne : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X), ∀ (r s : ℕ),
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V],
  ∀ (P : QuaternionicRepresentation r s V) (B : LiftedPrincipalBundle P 𝒜) (M : CompatibleMetric B), QuaternionicRepresentation.IsQuaternionicUnitary P →
  ∀ (k : ℕ) i j π p, i ≠ j → P.IsDoubletProjection j π → (B.quaternionConjugationCocycle i).IsUnitSection p →
  B.spinorPair.IsIso B.spinorPair (fun a x => P.groupAction (GaugeAmbientAlgebra.mulSingle i (p a x)) * π + (1 - π))
    (fun a x => P.groupAction (GaugeAmbientAlgebra.mulSingle i (p a x)) * π + (1 - π)) ∧
  M.spinorSign k (fun a x => P.groupAction (GaugeAmbientAlgebra.mulSingle i (p a x)) * π + (1 - π)) = 1

def QuaternionicRepresentation.PreservesSpinorOrientation {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (P : QuaternionicRepresentation r s V) : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X),
  ∀ (B : LiftedPrincipalBundle P 𝒜) (M : CompatibleMetric B) (k : ℕ) g, B.IsGaugeTransformation g →
  M.spinorSign k (fun a x => P.groupAction (g a x)) = 1

def BifundamentalRepsPreserveOrientation : Prop := bifundamentalRep.PreservesSpinorOrientation ∧ bifundamentalDoubletFirstRep.PreservesSpinorOrientation ∧ bifundamentalDoubletSecondRep.PreservesSpinorOrientation ∧ bifundamentalTrifundamentalRep.PreservesSpinorOrientation ∧ trifundamentalRep.PreservesSpinorOrientation ∧ circleQuaternionRep.PreservesSpinorOrientation

def GaugeGroupPreservesOrientation : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X), ∀ (r s : ℕ),
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V],
  ∀ (P : QuaternionicRepresentation r s V) (B : LiftedPrincipalBundle P 𝒜) (M : CompatibleMetric B), QuaternionicRepresentation.IsQuaternionicUnitary P →
  P.PreservesSpinorOrientation → ∀ (k : ℕ) g, B.IsGaugeTransformation g →
  B.deformationPair.IsIso B.deformationPair (fun a x => orthogonalSumMap (oneFormMap (InfinitesimalGaugeAlgebra.adjointAction (g a x))) (P.groupAction (g a x)))
    (fun a x => orthogonalSumMap (scalarSelfDualMap (InfinitesimalGaugeAlgebra.adjointAction (g a x))) (P.groupAction (g a x))) ∧
  M.deformationSign k (fun a x => InfinitesimalGaugeAlgebra.adjointAction (g a x)) (fun a x => P.groupAction (g a x)) = 1

def SpinorOperatorEqCodiffSelfDualAdjoint : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X),
  ∀ (r s : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (P : QuaternionicRepresentation r s (QuaternionInnerProductSpace ι)) (B : LiftedPrincipalBundle P 𝒜)
  (M : CompatibleMetric B) (N : TransitionCocycle 𝒜 (EuclideanSpace ℝ ι)), P.IsQuaternionicUnitary → P.quaternionMul = QuaternionInnerProductSpace.leftMul → N.IsOrthogonalCocycle →
  (∀ a b, ∀ x ∈ 𝒜.overlap a b, ∀ v i,
    P.groupAction (B.liftedTransition a b x).2.2 v i = QuaternionInnerProductSpace.realMatrixAction (N a b x) v i * star (B.liftedTransition a b x).1) →
  B.spinorPair.index M.frameGeometry = -M.codiffSelfDualIndex N ∧ ∀ (k : ℕ) L, N.IsBundleIsomorphism N L →
    B.spinorPair.IsIso B.spinorPair (fun a x => QuaternionInnerProductSpace.realMatrixAction (L a x)) (fun a x => QuaternionInnerProductSpace.realMatrixAction (L a x)) ∧
    M.spinorSign k (fun a x => QuaternionInnerProductSpace.realMatrixAction (L a x)) = M.codiffSelfDualAdjointSign N k L

def LiftedPrincipalBundle.IsRealMatrixTwist {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {r s : ℕ} {ι : Type}
    [Fintype ι] [DecidableEq ι] {P : QuaternionicRepresentation r s (QuaternionInnerProductSpace ι)} (B : LiftedPrincipalBundle P 𝒜) {W : Type} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] (κ : TransitionCocycle 𝒜 W) (l : W →L[ℝ] W) (c : QuaternionInnerProductSpace ι →L[ℝ] QuaternionInnerProductSpace ι) : Prop :=
  ∃ (N : TransitionCocycle 𝒜 (EuclideanSpace ℝ ι)) (u : W →L[ℝ] EuclideanSpace ℝ ι)
    (L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι), N.IsOrthogonalCocycle ∧ κ.IsOrthogonalCocycle ∧ κ.IsBundleIsomorphism N (fun _ _ => u) ∧
    L ∘L u = u ∘L l ∧ c = QuaternionInnerProductSpace.realMatrixAction L ∧ ∀ a b, ∀ x ∈ 𝒜.overlap a b, ∀ v i,
      P.groupAction (B.liftedTransition a b x).2.2 v i = QuaternionInnerProductSpace.realMatrixAction (N a b x) v i * star (B.liftedTransition a b x).1

def PositiveSpinBundlesRealMatrixTwist : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X),
  (∀ B : LiftedPrincipalBundle bifundamentalRep 𝒜, CompatibleMetric B → B.IsPositiveSpinFactor 0 → B.CircleFactorsTrivial → B.IsRealMatrixTwist ((B.selfDualAdjointCocycle 1).orthogonalSum (B.selfDualAdjointCocycle 1)) (orthogonalSumMap 1 (-1)) bifundamentalConj) ∧
  (∀ B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜, CompatibleMetric B → B.IsPositiveSpinFactor 0 → B.CircleFactorsTrivial → B.IsRealMatrixTwist (((B.selfDualAdjointCocycle 1).orthogonalSum (B.selfDualAdjointCocycle 1)).orthogonalSum
    ((TransitionCocycle.trivial 𝒜 ℝ).orthogonalSum (TransitionCocycle.trivial 𝒜 ℝ))) (orthogonalSumMap (orthogonalSumMap 1 (-1)) 1) bifundamentalSumConj) ∧
  (∀ B : LiftedPrincipalBundle bifundamentalDoubletSecondRep 𝒜, CompatibleMetric B → B.IsPositiveSpinFactor 0 → B.IsPositiveSpinFactor 1 → B.CircleFactorsTrivial → B.IsRealMatrixTwist (((B.selfDualAdjointCocycle 1).orthogonalSum (B.selfDualAdjointCocycle 1)).orthogonalSum
    ((TransitionCocycle.trivial 𝒜 ℝ).orthogonalSum (TransitionCocycle.trivial 𝒜 ℝ))) (orthogonalSumMap (orthogonalSumMap 1 (-1)) 1) bifundamentalSumConj) ∧
  (∀ B : LiftedPrincipalBundle bifundamentalTrifundamentalRep 𝒜, CompatibleMetric B → B.IsPositiveSpinFactor 0 → B.IsPositiveSpinFactor 1 → B.IsPositiveSpinFactor 2 → B.CircleFactorsTrivial →
    B.IsRealMatrixTwist (((B.selfDualAdjointCocycle 1).orthogonalSum (B.selfDualAdjointCocycle 1)).orthogonalSum (B.quaternionConjugationCocycle 1)) (orthogonalSumMap (orthogonalSumMap 1 (-1)) 1) bifundamentalSumConj) ∧
  (∀ B : LiftedPrincipalBundle trifundamentalRep 𝒜, CompatibleMetric B → B.IsPositiveSpinFactor 0 → B.IsPositiveSpinFactor 1 → B.IsPositiveSpinFactor 2 → B.IsRealMatrixTwist (B.quaternionConjugationCocycle 1) 1 1)

def AdjointIndexFormula : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X), ∀ (r s : ℕ),
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V],
  ∀ (P : QuaternionicRepresentation r s V) (B : LiftedPrincipalBundle P 𝒜) (M : CompatibleMetric B), QuaternionicRepresentation.IsQuaternionicUnitary P →
  M.codiffSelfDualIndex B.adjointCocycle = ∑ i, M.codiffSelfDualIndex (B.selfDualAdjointCocycle i) + s * M.trivialCodiffSelfDualIndex ∧
  (∀ i, M.codiffSelfDualIndex (B.quaternionConjugationCocycle i) = M.trivialCodiffSelfDualIndex + M.codiffSelfDualIndex (B.selfDualAdjointCocycle i)) ∧
  ∀ (k : ℕ) b, B.adjointCocycle.IsBundleIsomorphism B.adjointCocycle (fun _ _ => InfinitesimalGaugeAlgebra.conjFactorDifferential b) ∧
    M.codiffSelfDualSign B.adjointCocycle k (fun _ _ => InfinitesimalGaugeAlgebra.conjFactorDifferential b) = if Even M.trivialCodiffSelfDualIndex then 1 else -1

def TrivialIndexOfInversionCharts : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X), ∀ (r s : ℕ),
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V],
  ∀ (P : QuaternionicRepresentation r s V) (B : LiftedPrincipalBundle P 𝒜) (M : CompatibleMetric B), QuaternionicRepresentation.IsQuaternionicUnitary P →
  Nonempty (InversionChartPair X) → M.trivialCodiffSelfDualIndex = -1

def SpinorIndexFormulas : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X),
  (∀ (B : LiftedPrincipalBundle bifundamentalRep 𝒜) (M : CompatibleMetric B), B.IsPositiveSpinFactor 0 → B.CircleFactorsTrivial → B.spinorPair.index M.frameGeometry = -2 * M.codiffSelfDualIndex (B.selfDualAdjointCocycle 1)) ∧
  (∀ (B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜) (M : CompatibleMetric B), B.IsPositiveSpinFactor 0 → B.CircleFactorsTrivial →
    B.spinorPair.index M.frameGeometry = -2 * M.codiffSelfDualIndex (B.selfDualAdjointCocycle 1) - 2 * M.trivialCodiffSelfDualIndex) ∧
  (∀ (B : LiftedPrincipalBundle bifundamentalDoubletSecondRep 𝒜) (M : CompatibleMetric B), B.IsPositiveSpinFactor 0 → B.IsPositiveSpinFactor 1 → B.CircleFactorsTrivial →
    B.spinorPair.index M.frameGeometry = -2 * M.codiffSelfDualIndex (B.selfDualAdjointCocycle 1) - 2 * M.trivialCodiffSelfDualIndex) ∧
  (∀ (B : LiftedPrincipalBundle bifundamentalTrifundamentalRep 𝒜) (M : CompatibleMetric B), B.IsPositiveSpinFactor 0 → B.IsPositiveSpinFactor 1 → B.IsPositiveSpinFactor 2 → B.CircleFactorsTrivial →
    B.spinorPair.index M.frameGeometry = -3 * M.codiffSelfDualIndex (B.selfDualAdjointCocycle 1) - M.trivialCodiffSelfDualIndex) ∧
  (∀ (B : LiftedPrincipalBundle trifundamentalRep 𝒜) (M : CompatibleMetric B), B.IsPositiveSpinFactor 0 → B.IsPositiveSpinFactor 1 → B.IsPositiveSpinFactor 2 →
    B.spinorPair.index M.frameGeometry = -M.codiffSelfDualIndex (B.selfDualAdjointCocycle 1) - M.trivialCodiffSelfDualIndex)

def VirtualDimensionFormulas : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X),
  (∀ (B : LiftedPrincipalBundle bifundamentalRep 𝒜) (M : CompatibleMetric B), B.IsPositiveSpinFactor 0 → B.IsPositiveSpinFactor 1 → B.CircleFactorsTrivial → B.deformationPair.index M.frameGeometry = M.trivialCodiffSelfDualIndex) ∧
  (∀ (B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜) (M : CompatibleMetric B), B.IsPositiveSpinFactor 0 → B.IsPositiveSpinFactor 1 → B.CircleFactorsTrivial → B.deformationPair.index M.frameGeometry = 0) ∧
  (∀ (B : LiftedPrincipalBundle bifundamentalDoubletSecondRep 𝒜) (M : CompatibleMetric B), B.IsPositiveSpinFactor 0 → B.IsPositiveSpinFactor 1 → B.CircleFactorsTrivial → B.deformationPair.index M.frameGeometry = 0) ∧
  (∀ (B : LiftedPrincipalBundle bifundamentalTrifundamentalRep 𝒜) (M : CompatibleMetric B), B.IsPositiveSpinFactor 0 → B.IsPositiveSpinFactor 1 → B.IsPositiveSpinFactor 2 → B.CircleFactorsTrivial → B.deformationPair.index M.frameGeometry = 0) ∧
  (∀ (B : LiftedPrincipalBundle trifundamentalRep 𝒜) (M : CompatibleMetric B), B.IsPositiveSpinFactor 0 → B.IsPositiveSpinFactor 1 → B.IsPositiveSpinFactor 2 →
    B.deformationPair.index M.frameGeometry = 2 * M.codiffSelfDualIndex (B.selfDualAdjointCocycle 1) - M.trivialCodiffSelfDualIndex)

def CompatibleMetric.ConjPreservesOrientation {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {r s : ℕ} {V : Type}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) (b : Fin s)
    (c : V →L[ℝ] V) : Prop :=
  B.deformationPair.IsIso B.deformationPair (fun _ _ => orthogonalSumMap (oneFormMap (InfinitesimalGaugeAlgebra.conjFactorDifferential b)) c) (fun _ _ => orthogonalSumMap (scalarSelfDualMap (InfinitesimalGaugeAlgebra.conjFactorDifferential b)) c) ∧
    ∀ k, M.deformationSign k (fun _ _ => InfinitesimalGaugeAlgebra.conjFactorDifferential b) (fun _ _ => c) = 1

def ConjSignEqOne : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X),
  (∀ (B : LiftedPrincipalBundle bifundamentalRep 𝒜) (M : CompatibleMetric B), B.IsPositiveSpinFactor 0 → B.CircleFactorsTrivial → M.ConjPreservesOrientation 0 bifundamentalConj) ∧
  (∀ (B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜) (M : CompatibleMetric B), B.IsPositiveSpinFactor 0 → B.CircleFactorsTrivial → M.ConjPreservesOrientation 0 bifundamentalSumConj) ∧
  (∀ (B : LiftedPrincipalBundle bifundamentalDoubletSecondRep 𝒜) (M : CompatibleMetric B), B.IsPositiveSpinFactor 0 → B.IsPositiveSpinFactor 1 → B.CircleFactorsTrivial → M.ConjPreservesOrientation 0 bifundamentalSumConj) ∧
  (∀ (B : LiftedPrincipalBundle bifundamentalTrifundamentalRep 𝒜) (M : CompatibleMetric B), B.IsPositiveSpinFactor 0 → B.IsPositiveSpinFactor 1 → B.IsPositiveSpinFactor 2 → B.CircleFactorsTrivial → M.ConjPreservesOrientation 0 bifundamentalSumConj)

end MonopoleEquations
