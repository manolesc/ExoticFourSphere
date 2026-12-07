import MonopoleEquations.ProductDecompositionDegree.CoupledTheoryData
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations

section
variable {X₁ Y₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys G₁ G : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
  [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [NormedAddCommGroup L₁] [NormedSpace ℝ L₁]
  [NormedAddCommGroup L₁'] [NormedSpace ℝ L₁'] [NormedAddCommGroup Xb] [NormedSpace ℝ Xb]
  [NormedAddCommGroup Yb] [NormedSpace ℝ Yb] [NormedAddCommGroup Lb] [NormedSpace ℝ Lb]
  [NormedAddCommGroup Lb'] [NormedSpace ℝ Lb'] [NormedAddCommGroup Xs] [NormedSpace ℝ Xs]
  [NormedAddCommGroup Ys] [NormedSpace ℝ Ys] [Group G₁] [Group G]
namespace NonlinearData
variable (D : NonlinearData X₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys G₁ G) (𝒢₁ : ParametrizedGaugeSystem X₁ Y₁ L₁ L₁' G₁) (t₁ : ℝ)
  (𝒢 : ParametrizedGaugeSystem (X₁ × Xb × Xs) ((Y₁ × Yb × Ys) × RealCoordinateSpace 1) (L₁ × Lb) (L₁' × Lb') G) (t : ℝ)
def IsActionSplit : Prop := (∀ g z, 𝒢.action t g z = (𝒢₁.action t₁ (D.groupProjection g) z.1, z.2.1 + D.baseTranslation g, D.fiberAction g z.2.2)) ∧
  ∀ g y, 𝒢.equationAction g y = ((𝒢₁.equationAction (D.groupProjection g) y.1.1, y.1.2.1, D.fiberEquationAction g y.1.2.2), y.2)
def IsComplexEquivariant : Prop := ∀ g, D.fiberAction g ∘L D.complexStructure = D.complexStructure ∘L D.fiberAction g ∧ D.fiberEquationAction g ∘L D.targetComplexStructure = D.targetComplexStructure ∘L D.fiberEquationAction g ∧
  ∀ x y, D.spinorInner (D.fiberAction g x) (D.fiberAction g y) = D.spinorInner x y
def IsExpCompatible : Prop := ∀ ξ f, D.groupProjection (𝒢.expMap (ξ, f)) = 𝒢₁.expMap ξ ∧ D.baseTranslation (𝒢.expMap (ξ, f)) = D.functionDifferential f
def IsScalarStabilizer : Prop := (∀ g, (∀ y, 𝒢₁.action t₁ (D.groupProjection g) y = y) → D.baseTranslation g = 0 →
    ∃ a b : ℝ, D.fiberAction g = a • 1 + b • D.complexStructure ∧ D.fiberEquationAction g = a • 1 + b • D.targetComplexStructure) ∧
  ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 → ∃ g, D.groupProjection g = 1 ∧ D.baseTranslation g = 0 ∧ D.fiberAction g = a • 1 + b • D.complexStructure
def IsIndexTwoClosedRangeFamily : Prop := ContDiff ℝ ∞ D.fiberOperator ∧ ∀ w, IsFiniteIndex (D.fiberOperator w) ∧ index (D.fiberOperator w) = 2 ∧ D.fiberOperator w ∘L D.complexStructure = D.targetComplexStructure ∘L D.fiberOperator w ∧
  (∀ w', IsFiniteRankLimit (D.fiberOperator w - D.fiberOperator w')) ∧ ∀ x, IsFiniteRankLimit (fderiv ℝ (fun w' => D.fiberOperator w' x) w)
def IsInvariantOpen : Prop := IsOpen D.zeroNeighborhood ∧ ∀ g y, y ∈ D.zeroNeighborhood → 𝒢₁.action t₁ g y ∈ D.zeroNeighborhood
def IsEquationSplit : Prop := ∀ z : X₁ × Xb × Xs, z.1 ∈ D.zeroNeighborhood → D.spinorInner z.2.2 z.2.2 < D.profileBound → 𝒢.fieldEquation t z =
  ((𝒢₁.fieldEquation t₁ z.1, D.circleSelfDualDiff z.2.1, D.fiberOperator (z.1, z.2.1) z.2.2), D.radialProfile (D.spinorInner z.2.2 z.2.2) • unitVector)
def IsGaugeFixingSplit : Prop := ∀ z v : X₁ × Xb × Xs, 𝒢.gaugeFixing t z v =
  (𝒢₁.gaugeFixing t₁ z.1 v.1 + D.spinorPairingGauge z.2.2 v.2.2, D.codifferential v.2.1 + D.spinorPairingForm z.2.2 v.2.2)
def AdjointIdentities : Prop := (∀ y u ξ, D.factorPairing (𝒢₁.gaugeFixing t₁ y u) ξ = D.factorInner u (𝒢₁.infinitesimalAction t₁ y ξ)) ∧
  (∀ z x ξ f, D.factorPairing (D.spinorPairingGauge z.2.2 x) ξ + D.circlePairing (D.spinorPairingForm z.2.2 x) f = D.spinorInner x (𝒢.infinitesimalAction t z (ξ, f)).2.2) ∧
  ∀ z, (𝒢.infinitesimalAction t z (0, D.constOne)).2.2 = D.complexStructure z.2.2
def MemRegularOfFreeInjective : Prop := ∀ z : X₁ × Xb × Xs, z.1 ∈ D.zeroNeighborhood → Function.Injective (𝒢.gaugeFixing t z ∘L 𝒢.infinitesimalAction t z) →
  (∀ g, 𝒢.action t g z = z → ∀ z', 𝒢.action t g z' = z') → (t, z) ∈ 𝒢.domain
def ZerosInDomain : Prop := (∀ y, (t₁, y) ∈ 𝒢₁.zeroSet → y ∈ D.zeroNeighborhood) ∧
  ∀ z, (t, z) ∈ 𝒢.zeroSet → z.1 ∈ D.zeroNeighborhood ∧ (t₁, z.1) ∈ 𝒢₁.domain ∧ D.spinorInner z.2.2 z.2.2 < D.profileBound
end NonlinearData
end

def CompletedSpaceExtensionExists : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
    [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X),
  ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ (κ : TransitionCocycle 𝒜 W) (σ : InnerProductScale (TransitionCocycle.smoothSections κ)), TransitionCocycle.IsOrthogonalCocycle κ → IsEquivalentToCoordinateNorm σ →
  (∀ (G : OrthonormalFrameMetric 𝒜) (j k : ℕ), (∀ c, ∃ p, ExtendsScaledL2Inner G σ j k c p) ∧
    ∀ p, ExtendsScaledL2Inner G σ j j 1 p → (∀ x y, p x y = p y x) ∧ ∀ x, x ≠ 0 → 0 < p x x) ∧
  ∀ (W' : Type) [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W'],
  ∀ (κ' : TransitionCocycle 𝒜 W') (σ' : InnerProductScale (TransitionCocycle.smoothSections κ')), TransitionCocycle.IsOrthogonalCocycle κ' → IsEquivalentToCoordinateNorm σ' →
    (∀ L : W →L[ℝ] W', κ.IsConstantBundleMap κ' L → ∀ j k, k ≤ j → ∃ T : σ.CompletedLevel j →L[ℝ] σ'.CompletedLevel k, ExtendsFibreMap σ σ' j k L T) ∧
    (∀ (j k : ℕ) f (T T' : σ.CompletedLevel j → σ'.CompletedLevel k), Continuous T → Continuous T' → ExtendsLocalOperator σ σ' j k f T →
      ExtendsLocalOperator σ σ' j k f T' → T = T') ∧
    ∀ (W'' : Type) [NormedAddCommGroup W''] [InnerProductSpace ℝ W''] [FiniteDimensional ℝ W''],
    ∀ (κ'' : TransitionCocycle 𝒜 W'') (σ'' : InnerProductScale (TransitionCocycle.smoothSections κ'')), TransitionCocycle.IsOrthogonalCocycle κ'' → IsEquivalentToCoordinateNorm σ'' →
      ∀ β : W →L[ℝ] W' →L[ℝ] W'',
      (∀ a b, ∀ x ∈ 𝒜.overlap a b, ∀ v w, β (κ a b x v) (κ' a b x w) = κ'' a b x (β v w)) →
      (∃ T : σ.CompletedLevel (7 + 1) →L[ℝ] σ'.CompletedLevel (7 + 1) →L[ℝ] σ''.CompletedLevel 7, ExtendsPointwiseBinaryMap σ σ' σ'' (7 + 1) (7 + 1) 7 (fun v w => β v w) fun x y => T x y) ∧
      ∀ T : σ.CompletedLevel (7 + 1) →L[ℝ] σ'.CompletedLevel (7 + 1) →L[ℝ] σ''.CompletedLevel 7,
        ExtendsPointwiseBinaryMap σ σ' σ'' (7 + 1) (7 + 1) 7 (fun v w => β v w) (fun x y => T x y) → (∀ x, IsFiniteRankLimit (T x)) ∧ ∀ y, IsFiniteRankLimit (T.flip y)

def PassiveBlockFibreAlgebra : Prop := ∀ (r s s₁ : ℕ),
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V],
  ∀ (V₁ : Type) [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁],
  ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ (P : QuaternionicRepresentation r s V) (P₁ : QuaternionicRepresentation r s₁ V₁) σ ι ρ (Q : QuaternionicRepresentation r s W)
  ι' ρ' b₀, IsSplitWithCircleFactor P P₁ σ ι ρ Q ι' ρ' b₀ →
  (∀ ξ : InfinitesimalGaugeAlgebra r s₁, InfinitesimalGaugeAlgebra.restrict σ (InfinitesimalGaugeAlgebra.extendByZero σ ξ) = ξ ∧ InfinitesimalGaugeAlgebra.circleFactorCoord b₀ (InfinitesimalGaugeAlgebra.extendByZero σ ξ) = 0 ∧ ∀ η, ⟪InfinitesimalGaugeAlgebra.extendByZero σ ξ, η⟫ = ⟪ξ, InfinitesimalGaugeAlgebra.restrict σ η⟫) ∧
  (InfinitesimalGaugeAlgebra.restrict σ (InfinitesimalGaugeAlgebra.basisVector (.inr b₀) : InfinitesimalGaugeAlgebra r s) = 0 ∧ InfinitesimalGaugeAlgebra.circleFactorCoord b₀ (InfinitesimalGaugeAlgebra.basisVector (.inr b₀) : InfinitesimalGaugeAlgebra r s) = 1) ∧
  (∀ ξ : InfinitesimalGaugeAlgebra r s, InfinitesimalGaugeAlgebra.extendByZero σ (InfinitesimalGaugeAlgebra.restrict σ ξ) + InfinitesimalGaugeAlgebra.circleFactorCoord b₀ ξ • InfinitesimalGaugeAlgebra.basisVector (.inr b₀) = ξ) ∧
  (∀ v, ρ' (ι v) = 0) ∧
  (∀ g v, ρ (P.groupAction g v) = P₁.groupAction (GaugeAmbientAlgebra.restrict σ g) (ρ v) ∧ ρ' (P.groupAction g v) = Q.groupAction g (ρ' v)) ∧
  (∀ a v, ρ (P.quaternionMul a v) = P₁.quaternionMul a (ρ v) ∧ ρ' (P.quaternionMul a v) = Q.quaternionMul a (ρ' v)) ∧
  (∀ ξ v, ρ (P.infinitesimalAction ξ v) = P₁.infinitesimalAction (InfinitesimalGaugeAlgebra.restrict σ ξ) (ρ v) ∧ ρ' (P.infinitesimalAction ξ v) = Q.infinitesimalAction ξ (ρ' v)) ∧
  (∀ g ∈ unitary (GaugeAmbientAlgebra r s), ∀ ξ, InfinitesimalGaugeAlgebra.restrict σ (InfinitesimalGaugeAlgebra.adjointAction g ξ) = InfinitesimalGaugeAlgebra.adjointAction (GaugeAmbientAlgebra.restrict σ g) (InfinitesimalGaugeAlgebra.restrict σ ξ) ∧
    InfinitesimalGaugeAlgebra.circleFactorCoord b₀ (InfinitesimalGaugeAlgebra.adjointAction g ξ) = InfinitesimalGaugeAlgebra.circleFactorCoord b₀ ξ ∧ FibreAlgebra.restrict σ ι ρ (P.gaugeToFibreAlgebra g) = P₁.gaugeToFibreAlgebra (GaugeAmbientAlgebra.restrict σ g)) ∧
  (∀ ξ η : InfinitesimalGaugeAlgebra r s, InfinitesimalGaugeAlgebra.restrict σ (InfinitesimalGaugeAlgebra.bracket ξ η) = InfinitesimalGaugeAlgebra.bracket (InfinitesimalGaugeAlgebra.restrict σ ξ) (InfinitesimalGaugeAlgebra.restrict σ η) ∧ InfinitesimalGaugeAlgebra.circleFactorCoord b₀ (InfinitesimalGaugeAlgebra.bracket ξ η) = 0) ∧
  (∀ ξ, FibreAlgebra.restrict σ ι ρ (P.infinitesimalToFibreAlgebra ξ) = P₁.infinitesimalToFibreAlgebra (InfinitesimalGaugeAlgebra.restrict σ ξ) ∧ GaugeAmbientAlgebra.restrict σ (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) = InfinitesimalGaugeAlgebra.toGaugeAlgebra (InfinitesimalGaugeAlgebra.restrict σ ξ)) ∧
  (∀ v w, P.infinitesimalActionDual v w = InfinitesimalGaugeAlgebra.extendByZero σ (P₁.infinitesimalActionDual (ρ v) (ρ w)) + Q.infinitesimalActionDual (ρ' v) (ρ' w) ∧
    ∀ a, P.polarizedMomentMap a v w = InfinitesimalGaugeAlgebra.extendByZero σ (P₁.polarizedMomentMap a (ρ v) (ρ w)) + Q.polarizedMomentMap a (ρ' v) (ρ' w)) ∧
  (∀ c (ξ : InfinitesimalGaugeAlgebra r s), InfinitesimalGaugeAlgebra.restrict σ (InfinitesimalGaugeAlgebra.couplingScale c ξ) = InfinitesimalGaugeAlgebra.couplingScale (c ∘ GaugeFactor.inclusion σ) (InfinitesimalGaugeAlgebra.restrict σ ξ)) ∧
  (∃ L : FibreAlgebra r s V →L[ℝ] FibreAlgebra r s₁ V₁, ∀ w, L w = FibreAlgebra.restrict σ ι ρ w) ∧
  ∃ (L : FibreAlgebra r s₁ V₁ →L[ℝ] FibreAlgebra r s V) (w₀ : FibreAlgebra r s V), (∀ w, FibreAlgebra.restrict σ ι ρ (L w + w₀) = w) ∧
    (∀ g ∈ unitary (GaugeAmbientAlgebra r s), g.2 b₀ = 1 → L (P₁.gaugeToFibreAlgebra (GaugeAmbientAlgebra.restrict σ g)) + w₀ = P.gaugeToFibreAlgebra g) ∧
    ∀ (X : Type) [TopologicalSpace X] [ChartedSpace RealFourSpace X] (𝒜 : FiniteAtlas X) (B : LiftedPrincipalBundle P 𝒜) (B₁ : LiftedPrincipalBundle P₁ 𝒜), IsRestriction σ B B₁ →
      (∀ L' : FibreAlgebra r s V →L[ℝ] FibreAlgebra r s₁ V₁, (∀ w, L' w = FibreAlgebra.restrict σ ι ρ w) → B.fibreAlgebraCocycle.IsConstantBundleMap B₁.fibreAlgebraCocycle L') ∧
      B₁.fibreAlgebraCocycle.IsConstantBundleMap B.fibreAlgebraCocycle L ∧ ∀ a b, ∀ x ∈ 𝒜.overlap a b, B.fibreAlgebraCocycle a b x w₀ = w₀

def CompatibleSplittingExists : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
    [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X), ConnectedSpace X →
  ∀ (r s s₁ : ℕ),
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V],
  ∀ (V₁ : Type) [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁],
  ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ S : CoupledTheoryData r s s₁ V V₁ W 𝒜, CoupledTheoryData.IsAdmissible S → ∃ Y : S.CompletedSpaceSplitting, Y.IsCompatible

def GaugeGroupSurjective : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
    [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X), ConnectedSpace X →
  ∀ (r s s₁ : ℕ),
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V],
  ∀ (V₁ : Type) [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁],
  ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ S : CoupledTheoryData r s s₁ V V₁ W 𝒜, CoupledTheoryData.IsAdmissible S → ∀ Y : CoupledTheoryData.CompletedSpaceSplitting S, CoupledTheoryData.CompletedSpaceSplitting.IsCompatible Y →
  (∀ g, ∃ g₁, S.reducedRealization.gaugeGroupValue g₁ = Y.algebraRestriction (S.realization.groupToAlgebra g)) ∧ (∀ g₁, ∃ g, S.reducedRealization.gaugeGroupValue g₁ = Y.algebraRestriction (S.realization.groupToAlgebra g)) ∧
  ∀ (Z : Type) [TopologicalSpace Z] [T2Space Z] (φ ψ : S.algebraScale.CompletedLevel (7 + 2) → Z), Continuous φ → Continuous ψ →
    (∀ g w γ, S.bundle.IsGaugeTransformation g → (∀ a, ∀ x ∈ 𝒜.chartTarget a, w.1 a x = S.jointRepresentation.gaugeToFibreAlgebra (g a x)) → S.realization.groupToAlgebra γ = S.algebraScale.toCompletedLevel (7 + 2) w →
      φ (S.realization.groupToAlgebra γ) = ψ (S.realization.groupToAlgebra γ)) → ∀ γ, φ (S.realization.groupToAlgebra γ) = ψ (S.realization.groupToAlgebra γ)

def CompatibleComponentDataExists : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
    [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X), ConnectedSpace X →
  ∀ (r s s₁ : ℕ),
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V],
  ∀ (V₁ : Type) [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁],
  ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ S : CoupledTheoryData r s s₁ V V₁ W 𝒜, CoupledTheoryData.IsAdmissible S → ∀ Y : CoupledTheoryData.CompletedSpaceSplitting S, CoupledTheoryData.CompletedSpaceSplitting.IsCompatible Y → ∃ D, Y.IsCompatibleData D

def LinearDataAdmissible : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
    [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X), ConnectedSpace X →
  ∀ (r s s₁ : ℕ),
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V],
  ∀ (V₁ : Type) [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁],
  ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ S : CoupledTheoryData r s s₁ V V₁ W 𝒜, CoupledTheoryData.IsAdmissible S → ∀ Y : CoupledTheoryData.CompletedSpaceSplitting S, CoupledTheoryData.CompletedSpaceSplitting.IsCompatible Y →
  ∀ D : CoupledTheoryData.CompletedSpaceSplitting.ComponentData Y, CoupledTheoryData.CompletedSpaceSplitting.IsCompatibleData Y D → D.toLinearPairingData.IsAdmissible

def ComponentActionSplits : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
    [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X), ConnectedSpace X →
  ∀ (r s s₁ : ℕ),
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V],
  ∀ (V₁ : Type) [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁],
  ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ S : CoupledTheoryData r s s₁ V V₁ W 𝒜, CoupledTheoryData.IsAdmissible S → ∀ Y : CoupledTheoryData.CompletedSpaceSplitting S, CoupledTheoryData.CompletedSpaceSplitting.IsCompatible Y →
  ∀ D : CoupledTheoryData.CompletedSpaceSplitting.ComponentData Y, CoupledTheoryData.CompletedSpaceSplitting.IsCompatibleData Y D → D.IsActionSplit (S.reducedRealization.perturbedSystem S.pointwisePerturbation S.reducedDomain) S.reducedTime Y.productGaugeSystem S.time

def ComponentComplexEquivariant : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
    [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X), ConnectedSpace X →
  ∀ (r s s₁ : ℕ),
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V],
  ∀ (V₁ : Type) [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁],
  ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ S : CoupledTheoryData r s s₁ V V₁ W 𝒜, CoupledTheoryData.IsAdmissible S → ∀ Y : CoupledTheoryData.CompletedSpaceSplitting S, CoupledTheoryData.CompletedSpaceSplitting.IsCompatible Y →
  ∀ D : CoupledTheoryData.CompletedSpaceSplitting.ComponentData Y, CoupledTheoryData.CompletedSpaceSplitting.IsCompatibleData Y D → D.IsComplexEquivariant ∧ D.IsInvariantOpen (S.reducedRealization.perturbedSystem S.pointwisePerturbation S.reducedDomain) S.reducedTime

def ComponentExpCompatible : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
    [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X), ConnectedSpace X →
  ∀ (r s s₁ : ℕ),
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V],
  ∀ (V₁ : Type) [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁],
  ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ S : CoupledTheoryData r s s₁ V V₁ W 𝒜, CoupledTheoryData.IsAdmissible S → ∀ Y : CoupledTheoryData.CompletedSpaceSplitting S, CoupledTheoryData.CompletedSpaceSplitting.IsCompatible Y →
  ∀ D : CoupledTheoryData.CompletedSpaceSplitting.ComponentData Y, CoupledTheoryData.CompletedSpaceSplitting.IsCompatibleData Y D → D.IsExpCompatible (S.reducedRealization.perturbedSystem S.pointwisePerturbation S.reducedDomain) Y.productGaugeSystem

def ForallScalarCondition : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
    [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X), ConnectedSpace X →
  ∀ (r s s₁ : ℕ),
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V],
  ∀ (V₁ : Type) [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁],
  ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ S : CoupledTheoryData r s s₁ V V₁ W 𝒜, CoupledTheoryData.IsAdmissible S → ∀ Y : CoupledTheoryData.CompletedSpaceSplitting S, CoupledTheoryData.CompletedSpaceSplitting.IsCompatible Y →
  ∀ D : CoupledTheoryData.CompletedSpaceSplitting.ComponentData Y, CoupledTheoryData.CompletedSpaceSplitting.IsCompatibleData Y D → D.IsScalarStabilizer (S.reducedRealization.perturbedSystem S.pointwisePerturbation S.reducedDomain) S.reducedTime

def ForallDirectionCondition : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
    [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X), ConnectedSpace X →
  ∀ (r s s₁ : ℕ),
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V],
  ∀ (V₁ : Type) [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁],
  ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ S : CoupledTheoryData r s s₁ V V₁ W 𝒜, CoupledTheoryData.IsAdmissible S → ∀ Y : CoupledTheoryData.CompletedSpaceSplitting S, CoupledTheoryData.CompletedSpaceSplitting.IsCompatible Y →
  ∀ D : CoupledTheoryData.CompletedSpaceSplitting.ComponentData Y, CoupledTheoryData.CompletedSpaceSplitting.IsCompatibleData Y D → D.IsIndexTwoClosedRangeFamily

def ExistsContinuousBlockNorms : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
    [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X), ConnectedSpace X →
  ∀ (r s s₁ : ℕ),
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V],
  ∀ (V₁ : Type) [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁],
  ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ S : CoupledTheoryData r s s₁ V V₁ W 𝒜, CoupledTheoryData.IsAdmissible S → ∀ Y : CoupledTheoryData.CompletedSpaceSplitting S, CoupledTheoryData.CompletedSpaceSplitting.IsCompatible Y →
  ∀ D : CoupledTheoryData.CompletedSpaceSplitting.ComponentData Y, CoupledTheoryData.CompletedSpaceSplitting.IsCompatibleData Y D →
  ∃ n : ℝ × S.configScale.CompletedLevel (7 + 1) → Fin 3 → ℝ, Continuous n ∧
  (∀ t u, n (t, S.configScale.toCompletedLevel (7 + 1) u) = S.extension.blockSqNorms (S.path.metric t) (S.path.configuration t u.1)) ∧
  ∀ z, ((Y.configEquiv z).1 ∈ D.zeroNeighborhood ↔ S.profile.saturationPoint < n (S.time, z) 1) ∧ D.spinorInner (Y.configEquiv z).2.2 (Y.configEquiv z).2.2 = n (S.time, z) 2

def ForallMapCondition : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
    [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X), ConnectedSpace X →
  ∀ (r s s₁ : ℕ),
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V],
  ∀ (V₁ : Type) [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁],
  ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ S : CoupledTheoryData r s s₁ V V₁ W 𝒜, CoupledTheoryData.IsAdmissible S → ∀ Y : CoupledTheoryData.CompletedSpaceSplitting S, CoupledTheoryData.CompletedSpaceSplitting.IsCompatible Y →
  ∀ D : CoupledTheoryData.CompletedSpaceSplitting.ComponentData Y, CoupledTheoryData.CompletedSpaceSplitting.IsCompatibleData Y D → D.IsEquationSplit (S.reducedRealization.perturbedSystem S.pointwisePerturbation S.reducedDomain) S.reducedTime Y.productGaugeSystem S.time

def ForallDifferenceCondition : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
    [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X), ConnectedSpace X →
  ∀ (r s s₁ : ℕ),
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V],
  ∀ (V₁ : Type) [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁],
  ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ S : CoupledTheoryData r s s₁ V V₁ W 𝒜, CoupledTheoryData.IsAdmissible S → ∀ Y : CoupledTheoryData.CompletedSpaceSplitting S, CoupledTheoryData.CompletedSpaceSplitting.IsCompatible Y →
  ∀ D : CoupledTheoryData.CompletedSpaceSplitting.ComponentData Y, CoupledTheoryData.CompletedSpaceSplitting.IsCompatibleData Y D → D.IsGaugeFixingSplit (S.reducedRealization.perturbedSystem S.pointwisePerturbation S.reducedDomain) S.reducedTime Y.productGaugeSystem S.time

def ForallAdjointCondition : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
    [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X), ConnectedSpace X →
  ∀ (r s s₁ : ℕ),
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V],
  ∀ (V₁ : Type) [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁],
  ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ S : CoupledTheoryData r s s₁ V V₁ W 𝒜, CoupledTheoryData.IsAdmissible S → ∀ Y : CoupledTheoryData.CompletedSpaceSplitting S, CoupledTheoryData.CompletedSpaceSplitting.IsCompatible Y →
  ∀ D : CoupledTheoryData.CompletedSpaceSplitting.ComponentData Y, CoupledTheoryData.CompletedSpaceSplitting.IsCompatibleData Y D → D.AdjointIdentities (S.reducedRealization.perturbedSystem S.pointwisePerturbation S.reducedDomain) S.reducedTime Y.productGaugeSystem S.time

def ForallCurvatureCondition : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
    [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X), ConnectedSpace X →
  ∀ (r s s₁ : ℕ),
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V],
  ∀ (V₁ : Type) [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁],
  ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ S : CoupledTheoryData r s s₁ V V₁ W 𝒜, CoupledTheoryData.IsAdmissible S → ∀ Y : CoupledTheoryData.CompletedSpaceSplitting S, CoupledTheoryData.CompletedSpaceSplitting.IsCompatible Y →
  ∀ D : CoupledTheoryData.CompletedSpaceSplitting.ComponentData Y, CoupledTheoryData.CompletedSpaceSplitting.IsCompatibleData Y D → D.MemRegularOfFreeInjective Y.productGaugeSystem S.time

def ForallZeroCondition : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
    [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X), ConnectedSpace X →
  ∀ (r s s₁ : ℕ),
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V],
  ∀ (V₁ : Type) [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁],
  ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ S : CoupledTheoryData r s s₁ V V₁ W 𝒜, CoupledTheoryData.IsAdmissible S → ∀ Y : CoupledTheoryData.CompletedSpaceSplitting S, CoupledTheoryData.CompletedSpaceSplitting.IsCompatible Y →
  ∀ D : CoupledTheoryData.CompletedSpaceSplitting.ComponentData Y, CoupledTheoryData.CompletedSpaceSplitting.IsCompatibleData Y D → D.ZerosInDomain (S.reducedRealization.perturbedSystem S.pointwisePerturbation S.reducedDomain) S.reducedTime Y.productGaugeSystem S.time

def DegreeProductProperty : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
    [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X), ConnectedSpace X →
  ∀ (r s s₁ : ℕ),
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V],
  ∀ (V₁ : Type) [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁],
  ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ S : CoupledTheoryData r s s₁ V V₁ W 𝒜, CoupledTheoryData.IsAdmissible S →
  ∀ n, S.reducedRealization.HasPerturbedDegree S.pointwisePerturbation S.reducedDomain S.reducedTime n → S.realization.HasDegree S.time n ∨ S.realization.HasDegree S.time (-n)
end MonopoleEquations
