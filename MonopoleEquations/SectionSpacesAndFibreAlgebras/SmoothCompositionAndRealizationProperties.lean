import MonopoleEquations.SectionSpacesAndFibreAlgebras.PerturbedSolutionsAndRealizations
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations

def SmoothCompositionNormBound : Prop :=
  ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ (W' : Type) [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W'],
  ∀ (Q : Type) [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q],
  ∀ (K K' U : Set RealFourSpace) (n : Q × RealFourSpace × W → W') (T : Set Q) (m : ℕ) (R : ℝ),
  CompactNesting K K' U → ContDiffOn ℝ ∞ n (univ ×ˢ U ×ˢ univ) → IsCompact T → 8 ≤ m →
  ∃ C, ∀ p ∈ T, ∀ f : RealFourSpace → W, ContDiffOn ℝ ∞ f U → integralJetNormSq K' m f ≤ R → integralJetNormSq K m (fun x => n (p, x, f x)) ≤ C

def SmoothCompositionContinuous : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
    [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X),
  ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ (κ : TransitionCocycle 𝒜 W), TransitionCocycle.IsOrthogonalCocycle κ →
  ∀ (W' : Type) [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W'],
  ∀ (κ' : TransitionCocycle 𝒜 W'), TransitionCocycle.IsOrthogonalCocycle κ' →
  ∀ (σ : InnerProductScale κ.smoothSections) (σ' : InnerProductScale κ'.smoothSections), IsEquivalentToCoordinateNorm σ → IsEquivalentToCoordinateNorm σ' →
  ∀ n, κ.IsSmoothFibreMapFamily κ' n → (∀ t (u : κ.smoothSections), ∃ u' : κ'.smoothSections, ∀ a, ∀ x ∈ 𝒜.chartTarget a, u'.1 a x = n t a x (u.1 a x)) ∧
  ∀ m, 8 ≤ m → ∃ f : ℝ → σ.CompletedLevel m → σ'.CompletedLevel m, (Continuous fun z : ℝ × σ.CompletedLevel m => f z.1 z.2) ∧
    ∀ t (u : κ.smoothSections) (u' : κ'.smoothSections), (∀ a, ∀ x ∈ 𝒜.chartTarget a, u'.1 a x = n t a x (u.1 a x)) → f t (σ.toCompletedLevel m u) = σ'.toCompletedLevel m u'

def SmoothCompositionDifferentiable : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
    [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X),
  ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ (κ : TransitionCocycle 𝒜 W), TransitionCocycle.IsOrthogonalCocycle κ →
  ∀ (W' : Type) [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W'],
  ∀ (κ' : TransitionCocycle 𝒜 W'), TransitionCocycle.IsOrthogonalCocycle κ' →
  ∀ (σ : InnerProductScale κ.smoothSections) (σ' : InnerProductScale κ'.smoothSections), IsEquivalentToCoordinateNorm σ → IsEquivalentToCoordinateNorm σ' →
  ∀ n, κ.IsSmoothFibreMapFamily κ' n → ∀ m, 8 ≤ m → IsSuperpositionOperator σ σ' m n (superpositionOperator σ σ' m n) ∧
    (∀ t y, σ'.inclusion (m + 1) m (superpositionOperator σ σ' (m + 1) n t y) = superpositionOperator σ σ' m n t (σ.inclusion (m + 1) m y)) ∧
    ∀ t (u v : κ.smoothSections) (v' : κ'.smoothSections),
      (∀ a, ∀ x ∈ 𝒜.chartTarget a, v'.1 a x = fderiv ℝ (n t a x) (u.1 a x) (v.1 a x)) →
      fderiv ℝ (superpositionOperator σ σ' m n t) (σ.toCompletedLevel m u) (σ.toCompletedLevel m v) = σ'.toCompletedLevel m v'

def ScaledSystemAdmissible : Prop :=
  ∀ (SX SY SL SA ST : Type) [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
    [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST]
    (𝒮 : ScaledGaugeSystem SX SY SL SA ST), ScaledGaugeSystem.IsAdmissible 𝒮 → ∀ k : ℕ, 7 ≤ k → ∀ (J : Set ℝ) (G : Type) [Group G]
    (𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) (𝒮.infinitesimalScale.CompletedLevel (k + 2)) (𝒮.infinitesimalScale.CompletedLevel k) G) (val : G → 𝒮.algebraScale.CompletedLevel (k + 2)),
    ScaledGaugeSystem.IsLevelCompletion 𝒮 k J 𝒢 val → 𝒢.AdmitsCutoffPerturbation ∧ (IsOpen J → 𝒢.IsAdmissible)

def ScaledSystemOrientable : Prop :=
  ∀ (SX SY SL SA ST : Type) [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
    [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST]
    (𝒮 : ScaledGaugeSystem SX SY SL SA ST), ScaledGaugeSystem.IsAdmissible 𝒮 → ∀ k : ℕ, 7 ≤ k → ∀ (J : Set ℝ) (G : Type) [Group G]
    (𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) (𝒮.infinitesimalScale.CompletedLevel (k + 2)) (𝒮.infinitesimalScale.CompletedLevel k) G) (val : G → 𝒮.algebraScale.CompletedLevel (k + 2)),
    ScaledGaugeSystem.IsLevelCompletion 𝒮 k J 𝒢 val →
  ∀ (a b : ℝ) (r : ℕ), J ⊆ Icc a b → (∀ t x, index (𝒢.deformationOperator t x) = r) →
  (∀ t, ∀ g ∈ 𝒮.gaugeGroup, ∀ γ, val γ = 𝒮.algebraScale.toCompletedLevel (k + 2) g →
    orientationActionSign (𝒢.deformationOperator t 0) (𝒢.configurationAction γ) ((𝒢.equationAction γ).prodCongr (𝒢.gaugeFixingAction γ)) = 1) → ∃ R, 𝒢.InvariantOrientation r R

def GeometricIndexAndOrientation : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
    [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X),
  ∀ (r s : ℕ), ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V],
  ∀ (P : QuaternionicRepresentation r s V), QuaternionicRepresentation.IsQuaternionicUnitary P → ∀ (B : LiftedPrincipalBundle P 𝒜),
  ∀ (𝒟 : DeformationPath B) (𝒮 : B.ScaledSystem), 𝒟.IsGeometric 𝒮 → ∀ k : ℕ, 7 ≤ k →
  ∀ (J : Set ℝ) (G : Type) [Group G]
    (𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) (𝒮.infinitesimalScale.CompletedLevel (k + 2)) (𝒮.infinitesimalScale.CompletedLevel k) G) (val : G → 𝒮.algebraScale.CompletedLevel (k + 2)),
    𝒮.IsLevelCompletion k J 𝒢 val → (∀ t x, index (𝒢.deformationOperator t x) = B.deformationPair.index (𝒟.metric t).frameGeometry) ∧
    (P.PreservesSpinorOrientation → ∀ t, ∀ g ∈ 𝒮.gaugeGroup, ∀ γ, val γ = 𝒮.algebraScale.toCompletedLevel (k + 2) g →
      orientationActionSign (𝒢.deformationOperator t 0) (𝒢.configurationAction γ) ((𝒢.equationAction γ).prodCongr (𝒢.gaugeFixingAction γ)) = 1)

def GeometricIrreducibleIff : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
    [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X),
  ∀ (r s : ℕ), ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V],
  ∀ (P : QuaternionicRepresentation r s V), QuaternionicRepresentation.IsQuaternionicUnitary P → ∀ (B : LiftedPrincipalBundle P 𝒜),
  ∀ (𝒟 : DeformationPath B) (𝒮 : B.ScaledSystem), 𝒟.IsGeometric 𝒮 → ∀ t u,
  𝒮.IsIrreducible t u ↔ (𝒟.metric t).HasTrivialStabilizer (𝒟.configuration t u.1)

def DeformationOperatorProperties : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
    [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X),
  ∀ (r s : ℕ), ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V],
  ∀ (P : QuaternionicRepresentation r s V), QuaternionicRepresentation.IsQuaternionicUnitary P → ∀ (B : LiftedPrincipalBundle P 𝒜),
  ∀ (M : CompatibleMetric B) (c : GaugeFactor r s → ℝ) (N : 𝒜.LocalFamily (V → EquationFibre r s V)), IsEquivariantPointwisePerturbation B (fun _ => N) →
  ∀ cf, M.IsSmoothConfiguration cf → (∃ T, M.IsDeformationOperator c N cf T) ∧ (∀ T T', M.IsDeformationOperator c N cf T → M.IsDeformationOperator c N cf T' → T = T') ∧
    (∀ T, M.IsDeformationOperator c N cf T → IsFirstOrderWithSymbol M.frameGeometry B.deformationPair.symbol (κ := B.deformationPair.sourceCocycle) (κ' := B.deformationPair.targetCocycle) T ∧
      InnerProductScale.algebraicIndex T = B.deformationPair.index M.frameGeometry ∧
      (B.deformationPair.index M.frameGeometry = 0 → Function.Injective T → Function.Bijective T)) ∧
    (M.IsRegular c N cf → B.deformationPair.index M.frameGeometry = 0) ∧
    ∀ cf', M.IsSmoothConfiguration cf' → M.IsRegular c N cf → M.IsRegular c N cf' →
      ∀ (σ : InnerProductScale B.configCocycle.smoothSections) (σ' : InnerProductScale B.gaugeFixedEquationCocycle.smoothSections) (T T' : B.configCocycle.smoothSections →ₗ[ℝ] B.gaugeFixedEquationCocycle.smoothSections), IsEquivalentToCoordinateNorm σ → IsEquivalentToCoordinateNorm σ' →
        M.IsDeformationOperator c N cf T → M.IsDeformationOperator c N cf' T' →
        M.configurationRelativeSign c N cf cf' = relativeSign (σ.continuousExtension σ' (7 + 1) 7 T) (σ.continuousExtension σ' (7 + 1) 7 T')

def OrientedRealizationExists : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
    [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X),
  ∀ (r s : ℕ), ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V],
  ∀ (P : QuaternionicRepresentation r s V), QuaternionicRepresentation.IsQuaternionicUnitary P → ∀ (B : LiftedPrincipalBundle P 𝒜),
  ∀ (𝒟 : DeformationPath B) (J : Set ℝ) (a b t₀ : ℝ), P.PreservesSpinorOrientation → IsOpen J → J ⊆ Icc a b →
  B.deformationPair.index (𝒟.metric t₀).frameGeometry = 0 → Nonempty (OrientedCompletedRealization 𝒟 J)

def RealizationPerturbationAdmissible : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
    [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X),
  ∀ (r s : ℕ), ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V],
  ∀ (P : QuaternionicRepresentation r s V), QuaternionicRepresentation.IsQuaternionicUnitary P → ∀ (B : LiftedPrincipalBundle P 𝒜),
  ∀ (𝒟 : DeformationPath B) (J : Set ℝ) (ℛ : OrientedCompletedRealization 𝒟 J) (N : ℝ → 𝒜.LocalFamily (V → EquationFibre r s V)), IsEquivariantPointwisePerturbation B N →
  ℛ.gaugeSystem.IsEquivariantPerturbation univ (ℛ.perturbationTerm N) ∧ ∀ O, 𝒟.IsAdmissibleDomain O → ℛ.gaugeSystem.IsOpenInvariant (ℛ.completedDomain O) ∧
  (∀ t u, (t, ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u) ∈ ℛ.completedDomain O ↔ (t, u) ∈ O) ∧ (ℛ.perturbedSystem N O).IsOrientedIndexZero ℛ.referenceOperator

def RealizationZerosProperties : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
    [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X),
  ∀ (r s : ℕ), ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V],
  ∀ (P : QuaternionicRepresentation r s V), QuaternionicRepresentation.IsQuaternionicUnitary P → ∀ (B : LiftedPrincipalBundle P 𝒜),
  ∀ (𝒟 : DeformationPath B) (J : Set ℝ) (ℛ : OrientedCompletedRealization 𝒟 J) (N : ℝ → 𝒜.LocalFamily (V → EquationFibre r s V)), IsEquivariantPointwisePerturbation B N →
  ∀ O, 𝒟.IsAdmissibleDomain O →
  (∀ t u, (t, ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u) ∈ (ℛ.perturbedSystem N O).zeroSet ↔
    t ∈ J ∧ 𝒟.IsSolutionInDomain N O (t, u) ∧ (𝒟.metric t).HasTrivialStabilizer (𝒟.configuration t u.1)) ∧
  (∀ z ∈ (ℛ.perturbedSystem N O).zeroSet, ∃ γ u, ℛ.gaugeSystem.action z.1 γ z.2 = ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u) ∧
  (∀ t u u', (∃ γ, ℛ.gaugeSystem.action t γ (ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u) = ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u') ↔
    (𝒟.metric t).IsGaugeEquivalent (𝒟.configuration t u.1) (𝒟.configuration t u'.1)) ∧
  ∀ S ⊆ J, IsCompact S → 𝒟.IsCompactModuloGauge N O S → IsCompact ((ℛ.perturbedSystem N O).orbitZeroSetOn S)

def RealizationSignProperties : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
    [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X),
  ∀ (r s : ℕ), ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V],
  ∀ (P : QuaternionicRepresentation r s V), QuaternionicRepresentation.IsQuaternionicUnitary P → ∀ (B : LiftedPrincipalBundle P 𝒜),
  ∀ (𝒟 : DeformationPath B) (J : Set ℝ) (ℛ : OrientedCompletedRealization 𝒟 J) (N : ℝ → 𝒜.LocalFamily (V → EquationFibre r s V)), IsEquivariantPointwisePerturbation B N →
  ∀ t ∈ J, ∀ u : B.configCocycle.smoothSections,
  ((𝒟.metric t).IsRegular (𝒟.coupling t) (N t) (𝒟.configuration t u.1) ↔
    ((ℛ.perturbedSystem N univ).deformationOperator t (ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u)).IsInvertible) ∧
  (ℛ.configurationSign N t u = 1 ∨ ℛ.configurationSign N t u = -1) ∧
  ∀ u' : B.configCocycle.smoothSections, (𝒟.metric t).HasTrivialStabilizer (𝒟.configuration t u.1) → (𝒟.metric t).IsRegular (𝒟.coupling t) (N t) (𝒟.configuration t u.1) →
    (𝒟.metric t).IsRegular (𝒟.coupling t) (N t) (𝒟.configuration t u'.1) →
    ℛ.configurationSign N t u * ℛ.configurationSign N t u' = (𝒟.metric t).configurationRelativeSign (𝒟.coupling t) (N t) (𝒟.configuration t u.1) (𝒟.configuration t u'.1)

def GaugeDegreeProperties : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
    [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X),
  ∀ (r s : ℕ), ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V],
  ∀ (P : QuaternionicRepresentation r s V), QuaternionicRepresentation.IsQuaternionicUnitary P → ∀ (B : LiftedPrincipalBundle P 𝒜),
  ∀ (𝒟 : DeformationPath B) (J : Set ℝ) (ℛ : OrientedCompletedRealization 𝒟 J) (N : ℝ → 𝒜.LocalFamily (V → EquationFibre r s V)), IsEquivariantPointwisePerturbation B N →
  ∀ O, 𝒟.IsAdmissibleDomain O → ∀ t ∈ J,
  (∀ m n, ℛ.HasPerturbedDegree N O t m → ℛ.HasPerturbedDegree N O t n → m = n) ∧ (𝒟.IsCompactModuloGauge N O {t} → ∃ n, ℛ.HasPerturbedDegree N O t n) ∧
  ((∀ u, ¬ 𝒟.IsSolutionInDomain N O (t, u)) → ℛ.HasPerturbedDegree N O t 0) ∧
  (∀ t' n, uIcc t t' ⊆ J → 𝒟.IsCompactModuloGauge N O (uIcc t t') → ℛ.HasPerturbedDegree N O t n → ℛ.HasPerturbedDegree N O t' n) ∧
  (∀ (n : ℕ) (u : Fin n → B.configCocycle.smoothSections), (∀ i, 𝒟.IsSolutionInDomain N O (t, u i) ∧ (𝒟.metric t).HasTrivialStabilizer (𝒟.configuration t (u i).1) ∧
      (𝒟.metric t).IsRegular (𝒟.coupling t) (N t) (𝒟.configuration t (u i).1)) →
    (∀ i j, (𝒟.metric t).IsGaugeEquivalent (𝒟.configuration t (u i).1) (𝒟.configuration t (u j).1) → i = j) →
    (∀ v, 𝒟.IsSolutionInDomain N O (t, v) → ∃ i, (𝒟.metric t).IsGaugeEquivalent (𝒟.configuration t (u i).1) (𝒟.configuration t v.1)) →
    ℛ.HasPerturbedDegree N O t (∑ i, ℛ.configurationSign N t (u i))) ∧
  ∀ O₁ O₂ n₁ n₂, 𝒟.IsAdmissibleDomain O₁ → 𝒟.IsAdmissibleDomain O₂ → O₁ ⊆ O → O₂ ⊆ O →
    ((∀ u, 𝒟.IsSolutionInDomain N O (t, u) → (t, u) ∈ O₁) → (ℛ.HasPerturbedDegree N O t n₁ ↔ ℛ.HasPerturbedDegree N O₁ t n₁)) ∧
    (Disjoint O₁ O₂ → (∀ u, 𝒟.IsSolutionInDomain N O (t, u) → (t, u) ∈ O₁ ∪ O₂) → ℛ.HasPerturbedDegree N O₁ t n₁ →
      ℛ.HasPerturbedDegree N O₂ t n₂ → ℛ.HasPerturbedDegree N O t (n₁ + n₂))

end MonopoleEquations
