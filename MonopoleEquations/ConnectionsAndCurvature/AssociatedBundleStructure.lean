import MonopoleEquations.ConnectionsAndCurvature.AdmissibleAtlas
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory
noncomputable section
namespace MonopoleEquations

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def factorInner (f : GaugeFactor r s) (ξ η : InfinitesimalGaugeAlgebra r s) : ℝ := ∑ α : GaugeAlgebraBasisIndex r s, if α.factor = f then ξ α * η α else 0

def factorNormSq (f : GaugeFactor r s) (w : SelfDualTensor (InfinitesimalGaugeAlgebra r s)) : ℝ := ∑ a, factorInner f (w a) (w a)

def alternatingSymbolFour (i j k l : Fin 4) : ℝ :=
  (((j : ℕ) - (i : ℕ) : ℝ) * ((k : ℕ) - (i : ℕ) : ℝ) * ((l : ℕ) - (i : ℕ) : ℝ) *
    ((k : ℕ) - (j : ℕ) : ℝ) * ((l : ℕ) - (j : ℕ) : ℝ) * ((l : ℕ) - (k : ℕ) : ℝ)) / 12

def transgressionVectorField (f : GaugeFactor r s) (e : Frame) (A a : GaugePotential r s) (x : RealFourSpace) : RealFourSpace :=
  WithLp.toLp 2 fun i => ∑ j, ∑ k, ∑ l, alternatingSymbolFour i j k l *
    (2 * factorInner f (a x j) (fieldStrength e A x k l) +
      factorInner f (a x j) (antisymmetrize _ (covariantDeriv e ((adjointConnection A).cotangentTensor e) a x) k l) +
      2 / 3 * factorInner f (a x j) (InfinitesimalGaugeAlgebra.bracket (a x k) (a x l)))

def changeFrame {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (e e' : Frame)
    (A : RealFourSpace → CotangentTensor W) (x : RealFourSpace) : CotangentTensor W := pullbackTensorMap (e.coframe x ∘L e' x) (ContinuousLinearMap.id ℝ W) (A x)

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

structure LiftedPrincipalBundle.HasOrthogonalAssociatedCocycles (B : LiftedPrincipalBundle P 𝒜) (κ : TransitionCocycle 𝒜 W) : Prop where
  exists_isIneffectiveCentral_liftedTransition_self : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∃ z, P.IsIneffectiveCentral z ∧ ∀ᶠ y in 𝓝 x, B.liftedTransition a a y = z
  positiveActionCocycle_isOrthogonalCocycle : B.positiveActionCocycle.IsOrthogonalCocycle
  negativeActionCocycle_isOrthogonalCocycle : B.negativeActionCocycle.IsOrthogonalCocycle
  adjointCocycle_isOrthogonalCocycle : B.adjointCocycle.IsOrthogonalCocycle
  selfDualCocycle_isOrthogonalCocycle : κ.IsOrthogonalCocycle → (B.selfDualCocycle κ).IsOrthogonalCocycle
  antiSelfDualCocycle_isOrthogonalCocycle : κ.IsOrthogonalCocycle → (B.antiSelfDualCocycle κ).IsOrthogonalCocycle

structure CompatibleMetric.HasConstantBundleMaps (M : CompatibleMetric B) (κ : TransitionCocycle 𝒜 W) : Prop where
  symbol_isConstantBundleMap : (B.positiveActionCocycle.cotangentTensor M.frameGeometry).IsConstantBundleMap B.negativeActionCocycle (principalSymbol P.symbol)
  adjointSymbol_isConstantBundleMap : (B.negativeActionCocycle.cotangentTensor M.frameGeometry).IsConstantBundleMap B.positiveActionCocycle (principalSymbol P.adjointSymbol)
  selfDualPart_isConstantBundleMap : ((κ.cotangentTensor M.frameGeometry).cotangentTensor M.frameGeometry).IsConstantBundleMap (B.selfDualCocycle κ) (selfDualComponents W ∘L antisymmetrize W)
  antiSelfDualPart_isConstantBundleMap : ((κ.cotangentTensor M.frameGeometry).cotangentTensor M.frameGeometry).IsConstantBundleMap (B.antiSelfDualCocycle κ) (antiSelfDualComponents W ∘L antisymmetrize W)
  selfDualInclusion_isConstantBundleMap : (B.selfDualCocycle κ).IsConstantBundleMap ((κ.cotangentTensor M.frameGeometry).cotangentTensor M.frameGeometry) (selfDualToTwoTensor W)
  antiSelfDualInclusion_isConstantBundleMap : (B.antiSelfDualCocycle κ).IsConstantBundleMap ((κ.cotangentTensor M.frameGeometry).cotangentTensor M.frameGeometry) (antiSelfDualInclusion W)
  codiffSelfDualSymbol_isConstantBundleMap : ((κ.cotangentTensor M.frameGeometry).cotangentTensor M.frameGeometry).IsConstantBundleMap (κ.orthogonalSum (B.selfDualCocycle κ)) (principalSymbol (codiffSelfDualSymbol W))
  hom_codiffAntiSelfDualSymbol : ((κ.cotangentTensor M.frameGeometry).cotangentTensor M.frameGeometry).IsConstantBundleMap (κ.orthogonalSum (B.antiSelfDualCocycle κ)) (principalSymbol (codiffAntiSelfDualSymbol W))
  selfDualTensor_isMetricConnection : ∀ {Γ}, κ.IsMetricConnection M.frameGeometry Γ → (B.selfDualCocycle κ).IsMetricConnection M.frameGeometry fun a => (Γ a).selfDualTensor (M.frame a)
  isConnection_antiSelfDualTensor : ∀ {Γ}, κ.IsMetricConnection M.frameGeometry Γ → (B.antiSelfDualCocycle κ).IsMetricConnection M.frameGeometry fun a => (Γ a).antiSelfDualTensor (M.frame a)

structure CompatibleMetric.HasSmoothGaugeOperations (M : CompatibleMetric B) (t : GaugeFactor r s → ℝ) : Prop where
  positiveSpinorConnection_isMetricConnection : ∀ {A}, M.IsConnection A → B.positiveActionCocycle.IsMetricConnection M.frameGeometry fun a => P.positiveSpinorConnection (M.frame a) (A a)
  negativeSpinorConnection_isMetricConnection : ∀ {A}, M.IsConnection A → B.negativeActionCocycle.IsMetricConnection M.frameGeometry fun a => P.negativeSpinorConnection (M.frame a) (A a)
  adjointConnection_isMetricConnection : ∀ {A}, M.IsConnection A → B.adjointCocycle.IsMetricConnection M.frameGeometry fun a => adjointConnection (A a)
  isSmoothSection_sub_of_isConnection : ∀ {A A'}, M.IsConnection A → M.IsConnection A' →
    (B.adjointCocycle.cotangentTensor M.frameGeometry).IsSmoothSection fun a x => A' a x - A a x
  isConnection_add_of_isSmoothSection : ∀ {A u}, M.IsConnection A → (B.adjointCocycle.cotangentTensor M.frameGeometry).IsSmoothSection u → M.IsConnection fun a x => A a x + u a x
  isConnection_congr : ∀ {A A'}, M.IsConnection A → 𝒜.EqOnTargets A' A → M.IsConnection A'
  isSmoothSection_fieldStrength : ∀ {A}, M.IsConnection A → ((B.adjointCocycle.cotangentTensor M.frameGeometry).cotangentTensor M.frameGeometry).IsSmoothSection fun a => fieldStrength (M.frame a) (A a)
  isSmoothSection_selfDualFieldStrength : ∀ {A}, M.IsConnection A → (B.selfDualCocycle B.adjointCocycle).IsSmoothSection fun a => selfDualFieldStrength (M.frame a) (A a)
  isSmoothSection_antiSelfDualFieldStrength : ∀ {A}, M.IsConnection A → (B.antiSelfDualCocycle B.adjointCocycle).IsSmoothSection fun a => antiSelfDualFieldStrength (M.frame a) (A a)
  isContinuous_topologicalChargeDensity : ∀ {A}, M.IsConnection A → ∀ f, 𝒜.IsContinuous fun a x => topologicalChargeDensity f (MonopoleEquations.fieldStrength (M.frame a) (A a) x)
  isContinuous_factorNormSq_of_selfDual : ∀ {w}, (B.selfDualCocycle B.adjointCocycle).IsSmoothSection w → ∀ f, 𝒜.IsContinuous fun a x => factorNormSq f (w a x)
  isContinuous_factorNormSq_of_antiSelfDual : ∀ {w}, (B.antiSelfDualCocycle B.adjointCocycle).IsSmoothSection w → ∀ f, 𝒜.IsContinuous fun a x => factorNormSq f (w a x)
  isSmoothSection_chiralOperator : ∀ {A u}, M.IsConnection A → B.positiveActionCocycle.IsSmoothSection u → B.negativeActionCocycle.IsSmoothSection fun a => P.chiralOperator (M.frame a) (A a) (u a)
  isSmoothSection_chiralSpinorDeriv : ∀ {A u}, M.IsConnection A → B.negativeActionCocycle.IsSmoothSection u → B.positiveActionCocycle.IsSmoothSection fun a => P.chiralOperatorAdjoint (M.frame a) (A a) (u a)
  isSmoothSection_scaledMomentMap : ∀ {u v}, B.positiveActionCocycle.IsSmoothSection u → B.positiveActionCocycle.IsSmoothSection v →
    (B.selfDualCocycle B.adjointCocycle).IsSmoothSection fun a x => P.scaledMomentMap t (u a x) (v a x)
  isSmoothSection_infinitesimalActionDual : ∀ {u v}, B.positiveActionCocycle.IsSmoothSection u → B.positiveActionCocycle.IsSmoothSection v → B.adjointCocycle.IsSmoothSection fun a x => P.infinitesimalActionDual (u a x) (v a x)
  smooth_weightedMomentMapNormSq : ∀ {u}, B.positiveActionCocycle.IsSmoothSection u → 𝒜.IsContinuous fun a x => P.weightedMomentMapNormSq t (u a x)
  isSmoothSection_imQuaternionTensorAction : ∀ {w u}, (B.selfDualCocycle B.adjointCocycle).IsSmoothSection w → B.positiveActionCocycle.IsSmoothSection u →
    B.positiveActionCocycle.IsSmoothSection fun a x => P.imQuaternionTensorAction (fun b => w a x b) (u a x)
  isSmoothSection_curvatureResidual : ∀ {c}, M.IsSmoothConfiguration c → (B.selfDualCocycle B.adjointCocycle).IsSmoothSection fun a => P.curvatureResidual t (M.frame a) (c.potential a) (c.matterField a)
  isSmoothSection_infinitesimalGaugeAction : ∀ {c ξ}, M.IsSmoothConfiguration c → B.adjointCocycle.IsSmoothSection ξ → ((B.adjointCocycle.cotangentTensor M.frameGeometry).orthogonalSum B.positiveActionCocycle).IsSmoothSection fun a =>
    P.infinitesimalGaugeAction (M.frame a) (c.potential a) (c.matterField a) (ξ a)
  deformation_zero : ∀ {Φ u}, B.positiveActionCocycle.IsSmoothSection Φ → ((B.adjointCocycle.cotangentTensor M.frameGeometry).orthogonalSum B.positiveActionCocycle).IsSmoothSection u →
    ((B.adjointCocycle.orthogonalSum (B.selfDualCocycle B.adjointCocycle)).orthogonalSum B.negativeActionCocycle).IsSmoothSection fun a x => P.zerothOrderDeformation t (Φ a x) (u a x)
  isSmoothSection_deformationOperator : ∀ {c u}, M.IsSmoothConfiguration c → ((B.adjointCocycle.cotangentTensor M.frameGeometry).orthogonalSum B.positiveActionCocycle).IsSmoothSection u →
    ((B.adjointCocycle.orthogonalSum (B.selfDualCocycle B.adjointCocycle)).orthogonalSum B.negativeActionCocycle).IsSmoothSection fun a =>
      P.deformationOperator t (M.frame a) (c.potential a) (c.matterField a) (u a)
  isSolution_congr : ∀ {η η' c c'}, M.IsSolution t η c → 𝒜.EqOnTargets η' η → 𝒜.EqOnTargets c'.potential c.potential → 𝒜.EqOnTargets c'.matterField c.matterField →
    M.IsSolution t η' c'

structure CompatibleMetric.GaugeActionLaws (M : CompatibleMetric B) (t : GaugeFactor r s → ℝ) : Prop where
  isGaugeTransformation_one : B.IsGaugeTransformation fun _ _ => 1
  isGaugeTransformation_mul : ∀ {g g'}, B.IsGaugeTransformation g → B.IsGaugeTransformation g' → B.IsGaugeTransformation fun a x => g a x * g' a x
  isGaugeTransformation_star : ∀ {g}, B.IsGaugeTransformation g → B.IsGaugeTransformation fun a x => star (g a x)
  isGaugeTransformation_exp : ∀ {ξ}, B.adjointCocycle.IsSmoothSection ξ → B.IsGaugeTransformation fun a x => NormedSpace.exp (InfinitesimalGaugeAlgebra.toGaugeAlgebra (ξ a x))
  gaugeTransform_one : ∀ c : Configuration 𝒜 r s V, M.applyGauge (fun _ _ => 1) c = c
  gaugeTransform_mul : ∀ {g g'}, B.IsGaugeTransformation g → B.IsGaugeTransformation g' → ∀ c : Configuration 𝒜 r s V,
    𝒜.EqOnTargets (M.applyGauge (fun a x => g a x * g' a x) c).potential (M.applyGauge g (M.applyGauge g' c)).potential ∧
    𝒜.EqOnTargets (M.applyGauge (fun a x => g a x * g' a x) c).matterField (M.applyGauge g (M.applyGauge g' c)).matterField
  isGaugeEquivalent_equivalence : Equivalence M.IsGaugeEquivalent
  isConnection_gaugeTransform : ∀ {g A}, B.IsGaugeTransformation g → M.IsConnection A → M.IsConnection fun a => gaugeTransform (M.frame a) (g a) (A a)
  isSmoothConfiguration_gaugeTransform : ∀ {g c}, B.IsGaugeTransformation g → M.IsSmoothConfiguration c → M.IsSmoothConfiguration (M.applyGauge g c)
  isSolution_applyGauge : ∀ {g η c}, B.IsGaugeTransformation g → M.IsSolution t η c →
    M.IsSolution t (fun a x => selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction (g a x)) (η a x)) (M.applyGauge g c)
  isSolution_zero_of_isGaugeEquivalent : ∀ {c c'}, M.IsSolution t 0 c → M.IsGaugeEquivalent c c' → M.IsSolution t 0 c'
  norm_iteratedCovariantDeriv_matterField : ∀ {g c}, B.IsGaugeTransformation g → M.IsSmoothConfiguration c → ∀ k a, ∀ x ∈ 𝒜.chartTarget a,
    ‖iteratedCovariantDerivTensor (M.frame a) (P.positiveSpinorConnection (M.frame a) ((M.applyGauge g c).potential a)) k ((M.applyGauge g c).matterField a) x‖ =
      ‖iteratedCovariantDerivTensor (M.frame a) (P.positiveSpinorConnection (M.frame a) (c.potential a)) k (c.matterField a) x‖
  norm_iteratedCovariantDeriv_fieldStrength : ∀ {g A}, B.IsGaugeTransformation g → M.IsConnection A → ∀ k a, ∀ x ∈ 𝒜.chartTarget a,
    ‖iteratedCovariantDerivTensor (M.frame a) (((adjointConnection (gaugeTransform (M.frame a) (g a) (A a))).cotangentTensor (M.frame a)).cotangentTensor (M.frame a)) k
        (fieldStrength (M.frame a) (gaugeTransform (M.frame a) (g a) (A a))) x‖ =
      ‖iteratedCovariantDerivTensor (M.frame a) (((adjointConnection (A a)).cotangentTensor (M.frame a)).cotangentTensor (M.frame a)) k (fieldStrength (M.frame a) (A a)) x‖
  curvatureDensity_gaugeTransform_eq : ∀ {g A}, B.IsGaugeTransformation g → M.IsConnection A → ∀ f a, ∀ x ∈ 𝒜.chartTarget a,
    topologicalChargeDensity f (fieldStrength (M.frame a) (gaugeTransform (M.frame a) (g a) (A a)) x) = topologicalChargeDensity f (fieldStrength (M.frame a) (A a) x)
end

def HasAssociatedBundleCocycles : Prop := ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
    [IsManifold (𝓡 4) ∞ X]
    {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] (κ : TransitionCocycle 𝒜 W), P.IsQuaternionicUnitary → B.HasOrthogonalAssociatedCocycles κ
def HasEquivariantBundleMaps : Prop := ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
    [IsManifold (𝓡 4) ∞ X]
    {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B)
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] (κ : TransitionCocycle 𝒜 W),
  P.IsQuaternionicUnitary → κ.IsOrthogonalCocycle → M.HasConstantBundleMaps κ
def HasSmoothOperations : Prop := ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
    [IsManifold (𝓡 4) ∞ X]
    {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) (t : GaugeFactor r s → ℝ), P.IsQuaternionicUnitary → M.HasSmoothGaugeOperations t
def HasGaugeActionLaws : Prop := ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
    [IsManifold (𝓡 4) ∞ X]
    {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) (t : GaugeFactor r s → ℝ), P.IsQuaternionicUnitary → M.GaugeActionLaws t
def ExistsConnection : Prop := ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
    [IsManifold (𝓡 4) ∞ X]
    {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B), P.IsQuaternionicUnitary → ∃ A, M.IsConnection A

def SolutionTraceSecondDerivNormSqIdentity : Prop := ∀ {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {P : QuaternionicRepresentation r s V} {t : GaugeFactor r s → ℝ} {e : Frame} {U : Set RealFourSpace}
    {η : RealFourSpace → SelfDualTensor (InfinitesimalGaugeAlgebra r s)} {A : GaugePotential r s} {Φ : RealFourSpace → V}, P.IsQuaternionicUnitary → e.IsSmoothOn U →
  P.IsSolutionOn t e U η A Φ → ∀ x ∈ U,
    divCovariantDeriv e (0 : Connection ℝ) (fun y => ‖Φ y‖ ^ 2) x / 2 = ‖covariantDeriv e (P.positiveSpinorConnection e A) Φ x‖ ^ 2 +
      e.scalarCurvature x / 4 * ‖Φ x‖ ^ 2 + P.weightedMomentMapNormSq t (Φ x) + ⟪P.imQuaternionTensorAction (fun b => η x b) (Φ x), Φ x⟫

def MatterFieldNormSqBound : Prop := ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
    [IsManifold (𝓡 4) ∞ X]
    {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) {t : GaugeFactor r s → ℝ}
    {η : 𝒜.LocalFamily (SelfDualTensor (InfinitesimalGaugeAlgebra r s))} {c : Configuration 𝒜 r s V} {v S H : ℝ}, P.IsQuaternionicUnitary → 0 < v → 0 ≤ S → 0 ≤ H →
  (∀ w, v * ‖w‖ ^ 4 ≤ P.weightedMomentMapNormSq t w) → M.IsSolution t η c → (∀ a, ∀ x ∈ 𝒜.chartTarget a, -S ≤ (M.frame a).scalarCurvature x) →
  (∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖P.imQuaternionTensorAction fun b => η a x b‖ ≤ H) →
  ∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖c.matterField a x‖ ^ 2 ≤ (S / 4 + H) / v

def IntegratedEnergyIdentities : Prop := ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
    [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X]
    {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) (t : GaugeFactor r s → ℝ), P.IsQuaternionicUnitary →
  (∀ η c, M.IsSolution t η c →
    M.frameGeometry.integral (fun a x => ‖covariantDeriv (M.frame a) (P.positiveSpinorConnection (M.frame a) (c.potential a)) (c.matterField a) x‖ ^ 2) +
      M.frameGeometry.integral (fun a x => (M.frame a).scalarCurvature x / 4 * ‖c.matterField a x‖ ^ 2) +
      M.frameGeometry.integral (fun a x => P.weightedMomentMapNormSq t (c.matterField a x)) +
      M.frameGeometry.integral (fun a x => ⟪P.imQuaternionTensorAction (fun b => η a x b) (c.matterField a x), c.matterField a x⟫) = 0) ∧
  (∀ A, M.IsConnection A → ∀ f, 8 * Real.pi ^ 2 * M.topologicalCharge f A =
    M.frameGeometry.integral (fun a x => factorNormSq f (selfDualFieldStrength (M.frame a) (A a) x)) -
      M.frameGeometry.integral fun a x => factorNormSq f (antiSelfDualFieldStrength (M.frame a) (A a) x)) ∧
  ∀ c, M.IsSolution t 0 c → (∀ f, t f ≠ 0) → M.frameGeometry.integral (fun a x => P.weightedMomentMapNormSq t (c.matterField a x)) =
    ∑ f, (8 * Real.pi ^ 2 * M.topologicalCharge f c.potential +
      M.frameGeometry.integral fun a x => factorNormSq f (antiSelfDualFieldStrength (M.frame a) (c.potential a) x)) / t f

def SolutionsTrivialOfPositiveScalarCurvature : Prop := ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
    [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X]
    {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) {t : GaugeFactor r s → ℝ} {c : Configuration 𝒜 r s V},
  P.IsQuaternionicUnitary → (∀ f, 0 ≤ t f) → (∀ a, ∀ x ∈ 𝒜.chartTarget a, 0 < (M.frame a).scalarCurvature x) → M.IsSolution t 0 c →
    (∀ a, ∀ x ∈ 𝒜.chartTarget a, c.matterField a x = 0 ∧ selfDualFieldStrength (M.frame a) (c.potential a) x = 0) ∧ ∀ f, M.topologicalCharge f c.potential ≤ 0 ∧
      (M.topologicalCharge f c.potential = 0 → ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ i j α, α.factor = f →
        fieldStrength (M.frame a) (c.potential a) x i j α = 0)

def TopologicalChargeDensityFormulas : Prop := ∀ {r s : ℕ} (f : GaugeFactor r s) (F : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s))), (∀ i j, F j i = -F i j) →
  topologicalChargeDensity f F = factorNormSq f (selfDualComponents _ F) - factorNormSq f (antiSelfDualComponents _ F) ∧
  topologicalChargeDensity f F = (∑ i, ∑ j, ∑ k, ∑ l, alternatingSymbolFour i j k l * factorInner f (F i j) (F k l)) / 2 ∧
  ∀ h : RealFourSpace →L[ℝ] RealFourSpace,
    topologicalChargeDensity f (pullbackTensorMap h (pullbackTensorMap h (ContinuousLinearMap.id ℝ _)) F) = h.det * topologicalChargeDensity f F

def TopologicalChargeDensityTransgression : Prop := ∀ {r s : ℕ} (f : GaugeFactor r s) {e : Frame} {U : Set RealFourSpace} {A a : GaugePotential r s},
  e.IsSmoothOn U → ContDiffOn ℝ ∞ A U → ContDiffOn ℝ ∞ a U → ContDiffOn ℝ ∞ (transgressionVectorField f e A a) U ∧
    ∀ x ∈ U, topologicalChargeDensity f (fieldStrength e (fun y => A y + a y) x) - topologicalChargeDensity f (fieldStrength e A x) =
      divergence e (0 : Connection ℝ) (transgressionVectorField f e A a) x

def TopologicalChargeIndepConnection : Prop := ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
    [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X]
    {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) {A A' : Fin 𝒜.numCharts → GaugePotential r s}, P.IsQuaternionicUnitary →
  M.IsConnection A → M.IsConnection A' → ∀ f, M.topologicalCharge f A = M.topologicalCharge f A'

def FieldStrengthChangeOfFrame : Prop := ∀ {r s : ℕ} {e e' : Frame} {U : Set RealFourSpace} {A : GaugePotential r s}, e.IsSmoothOn U →
  e'.IsSmoothOn U → ContDiffOn ℝ ∞ A U → ContDiffOn ℝ ∞ (changeFrame e e' A) U ∧ ∀ x ∈ U,
    fieldStrength e' (changeFrame e e' A) x = pullbackTensorMap (e.coframe x ∘L e' x)
      (pullbackTensorMap (e.coframe x ∘L e' x) (ContinuousLinearMap.id ℝ _)) (fieldStrength e A x) ∧
    changeFrame e' e (changeFrame e e' A) x = A x ∧
    (0 < (e.coframe x ∘L e' x).det → ∀ f,
      topologicalChargeDensity f (fieldStrength e' (changeFrame e e' A) x) * e'.volumeDensity x = topologicalChargeDensity f (fieldStrength e A x) * e.volumeDensity x)

def TopologicalChargeIndepMetric : Prop := ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
    [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X]
    {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}, P.IsQuaternionicUnitary →
  (∀ (M M' : CompatibleMetric B) (A : Fin 𝒜.numCharts → GaugePotential r s), M.IsConnection A →
    (M'.IsConnection fun a => changeFrame (M.frame a) (M'.frame a) (A a)) ∧
    ((∀ a, ∀ x ∈ 𝒜.chartTarget a, 0 < ((M.frame a).coframe x ∘L M'.frame a x).det) → ∀ A', M'.IsConnection A' → ∀ f,
      M'.topologicalCharge f A' = M.topologicalCharge f A)) ∧
  ∀ M : ℝ → CompatibleMetric B, CompatibleMetric.IsSmoothFamily M → ∀ τ τ' a, ∀ x ∈ 𝒜.chartTarget a,
    0 < (((M τ).frame a).coframe x ∘L (M τ').frame a x).det

end MonopoleEquations
