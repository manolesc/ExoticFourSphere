import MonopoleEquations.APrioriEstimates.ExoticSmoothStructureComparisonPath
import MonopoleEquations.BubblingCompactness.EllipticRegularityStatements
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜}
structure IsGaugeInvariantC1Open (M : ℝ → CompatibleMetric B) (O : Set (ℝ × Configuration 𝒜 r s V)) : Prop where
  mem_of_isGaugeEquivalent : ∀ t c c', (t, c) ∈ O → (M t).IsSmoothConfiguration c → (M t).IsGaugeEquivalent c c' → (t, c') ∈ O
  exists_nhds_subset : ∀ z ∈ O, (M z.1).IsSmoothConfiguration z.2 → ∃ (K : CompactShrinking 𝒜) (ε : ℝ), 0 < ε ∧ ∀ z' : ℝ × Configuration 𝒜 r s V, (M z'.1).IsSmoothConfiguration z'.2 →
    |z'.1 - z.1| < ε → (∀ a, ∀ x ∈ K.compactPiece a, jetNormSq 1 (z'.2.potential a - z.2.potential a) x < ε ∧
      jetNormSq 1 (z'.2.matterField a - z.2.matterField a) x < ε) → z' ∈ O
structure IsCompactModuliFamily (M : ℝ → CompatibleMetric B) (c : ℝ → GaugeFactor r s → ℝ) (N : ℝ → 𝒜.LocalFamily (V → EquationFibre r s V))
    (O : Set (ℝ × Configuration 𝒜 r s V)) (S : Set ℝ) : Prop where
  isIrreducible_of_isPerturbedSolution : ∀ z ∈ O, z.1 ∈ S → (M z.1).IsPerturbedSolution (c z.1) 0 (N z.1) z.2 → (M z.1).HasTrivialStabilizer z.2
  exists_subseq_gauge_tendsto : ∀ z : ℕ → ℝ × Configuration 𝒜 r s V, (∀ n, z n ∈ O ∧ (z n).1 ∈ S ∧ (M (z n).1).IsPerturbedSolution (c (z n).1) 0 (N (z n).1) (z n).2) →
    ∃ (φ : ℕ → ℕ) (g : ℕ → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)) (z₀ : ℝ × Configuration 𝒜 r s V), StrictMono φ ∧ (∀ n, B.IsGaugeTransformation (g n)) ∧
      z₀ ∈ O ∧ z₀.1 ∈ S ∧ (M z₀.1).IsPerturbedSolution (c z₀.1) 0 (N z₀.1) z₀.2 ∧
      Tendsto (fun n => (z (φ n)).1) atTop (𝓝 z₀.1) ∧ ∀ a,
        TendstoSmoothLocally atTop (𝒜.chartTarget a) (fun n => ((M (z (φ n)).1).applyGauge (g n) (z (φ n)).2).potential a) (z₀.2.potential a) ∧
        TendstoSmoothLocally atTop (𝒜.chartTarget a) (fun n => ((M (z (φ n)).1).applyGauge (g n) (z (φ n)).2).matterField a) (z₀.2.matterField a)
def CompatibleMetric.IsAdmissibleDomain (M : CompatibleMetric B) (O : Set (Configuration 𝒜 r s V)) : Prop := IsGaugeInvariantC1Open (fun _ => M) (univ ×ˢ O)
def CompatibleMetric.IsCompactModuli (M : CompatibleMetric B) (c : GaugeFactor r s → ℝ) (N : 𝒜.LocalFamily (V → EquationFibre r s V)) (O : Set (Configuration 𝒜 r s V)) : Prop :=
  IsCompactModuliFamily (fun _ => M) (fun _ => c) (fun _ => N) (univ ×ˢ O) {0}
def Configuration.chargeConj (b : Fin s) (cc : V →L[ℝ] V) (c : Configuration 𝒜 r s V) : Configuration 𝒜 r s V :=
  ⟨fun a x => pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.conjFactorDifferential b) (c.potential a x), fun a x => cc (c.matterField a x)⟩
def EquationFibre.chargeConj (b : Fin s) (cc : V →L[ℝ] V) (y : EquationFibre r s V) : EquationFibre r s V :=
  WithLp.toLp 2 (selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.conjFactorDifferential b) y.fst, cc y.snd)
end

def ExistsDeformationPathOfSmooth : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (r s : ℕ) (V : Type)
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (P : QuaternionicRepresentation r s V),
  QuaternionicRepresentation.IsQuaternionicUnitary P → ∀ (B : LiftedPrincipalBundle P 𝒜),
  ∀ (M : ℝ → CompatibleMetric B) (c : ℝ → GaugeFactor r s → ℝ), CompatibleMetric.IsSmoothFamily M → ContDiff ℝ ∞ c →
  ∃ 𝒟 : DeformationPath B, 𝒟.metric = M ∧ 𝒟.coupling = c ∧ 𝒟.perturbation = 0
def RealizationGaugeGroupsCorrespond : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (r s : ℕ) (V : Type)
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (P : QuaternionicRepresentation r s V),
  QuaternionicRepresentation.IsQuaternionicUnitary P → ∀ (B : LiftedPrincipalBundle P 𝒜),
  ∀ (𝒟 𝒟' : DeformationPath B) (J J' : Set ℝ) (ℛ : OrientedCompletedRealization 𝒟 J) (ℛ' : OrientedCompletedRealization 𝒟' J') (t t' : ℝ)
  (u₀ : B.configCocycle.smoothSections), 𝒜.EqOnTargets (𝒟.metric t).frame (𝒟'.metric t').frame →
  (∀ a, ∀ x ∈ 𝒜.chartTarget a, (u₀.1 a x).fst = 𝒟.referencePotential t a x - 𝒟'.referencePotential t' a x ∧ (u₀.1 a x).snd = 0) →
  (∀ γ, (∀ x, ℛ.gaugeSystem.action t γ x = x) → ℛ.gaugeSystem.ActsTrivially γ) ∧ ∀ γ, ∃ γ',
    ℛ'.gaugeGroupValue γ' = ℛ.scaledSystem.algebraScale.continuousExtension ℛ'.scaledSystem.algebraScale (7 + 2) (7 + 2) LinearMap.id (ℛ.gaugeGroupValue γ) ∧
    (∀ x, ℛ'.gaugeSystem.action t' γ' (ℛ.scaledSystem.configScale.continuousExtension ℛ'.scaledSystem.configScale (7 + 1) (7 + 1) LinearMap.id x + ℛ'.scaledSystem.configScale.toCompletedLevel (7 + 1) u₀) =
      ℛ.scaledSystem.configScale.continuousExtension ℛ'.scaledSystem.configScale (7 + 1) (7 + 1) LinearMap.id (ℛ.gaugeSystem.action t γ x) + ℛ'.scaledSystem.configScale.toCompletedLevel (7 + 1) u₀) ∧
    ∀ y, ℛ'.gaugeSystem.equationAction γ' (ℛ.scaledSystem.equationScale.continuousExtension ℛ'.scaledSystem.equationScale 7 7 LinearMap.id y) = ℛ.scaledSystem.equationScale.continuousExtension ℛ'.scaledSystem.equationScale 7 7 LinearMap.id (ℛ.gaugeSystem.equationAction γ y)
def RealizationDegreeUniqueUpToSign : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (r s : ℕ) (V : Type)
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (P : QuaternionicRepresentation r s V),
  QuaternionicRepresentation.IsQuaternionicUnitary P → ∀ (B : LiftedPrincipalBundle P 𝒜),
  ∀ (𝒟 𝒟' : DeformationPath B) (J J' : Set ℝ) (ℛ : OrientedCompletedRealization 𝒟 J) (ℛ' : OrientedCompletedRealization 𝒟' J')
  (N N' : ℝ → 𝒜.LocalFamily (V → EquationFibre r s V)) (O O' : Set (ℝ × B.configCocycle.smoothSections)) (t t' : ℝ), t ∈ J → t' ∈ J' → IsEquivariantPointwisePerturbation B N →
  IsEquivariantPointwisePerturbation B N' → 𝒟.IsAdmissibleDomain O → 𝒟'.IsAdmissibleDomain O' → 𝒜.EqOnTargets (𝒟.metric t).frame (𝒟'.metric t').frame → 𝒟.coupling t = 𝒟'.coupling t' →
  𝒜.EqOnTargets (𝒟.perturbation t) (𝒟'.perturbation t') → 𝒜.EqOnTargets (N t) (N' t') →
  (∀ u u' : B.configCocycle.smoothSections, 𝒜.EqOnTargets (𝒟.configuration t u.1).potential (𝒟'.configuration t' u'.1).potential → 𝒜.EqOnTargets (𝒟.configuration t u.1).matterField (𝒟'.configuration t' u'.1).matterField →
    ((t, u) ∈ O ↔ (t', u') ∈ O')) →
  ∀ n, ℛ.HasPerturbedDegree N O t n → ℛ'.HasPerturbedDegree N' O' t' n ∨ ℛ'.HasPerturbedDegree N' O' t' (-n)
def ExistsOppositeOrientationRealization : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (r s : ℕ) (V : Type)
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (P : QuaternionicRepresentation r s V),
  QuaternionicRepresentation.IsQuaternionicUnitary P → ∀ (B : LiftedPrincipalBundle P 𝒜),
  Nonempty X → Nontrivial V → ∀ (𝒟 : DeformationPath B) (J : Set ℝ) (ℛ : OrientedCompletedRealization 𝒟 J),
  ∃ ℛ' : OrientedCompletedRealization 𝒟 J, ∀ N O t n, t ∈ J → IsEquivariantPointwisePerturbation B N → 𝒟.IsAdmissibleDomain O → ℛ.HasPerturbedDegree N O t n → ℛ'.HasPerturbedDegree N O t (-n)
def EquationDegreeHomotopyInvariant : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (r s : ℕ) (V : Type)
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (P : QuaternionicRepresentation r s V),
  QuaternionicRepresentation.IsQuaternionicUnitary P → ∀ (B : LiftedPrincipalBundle P 𝒜),
  P.PreservesSpinorOrientation → ∀ (M : ℝ → CompatibleMetric B) (c : ℝ → GaugeFactor r s → ℝ) (N : ℝ → 𝒜.LocalFamily (V → EquationFibre r s V))
  (O : Set (ℝ × Configuration 𝒜 r s V)), CompatibleMetric.IsSmoothFamily M → ContDiff ℝ ∞ c → B.deformationPair.index (M 0).frameGeometry = 0 → IsEquivariantPointwisePerturbation B N →
  IsGaugeInvariantC1Open M O → IsCompactModuliFamily M c N O (Icc 0 1) → ∀ n, HasEquationDegree (M 0) (c 0) (N 0) {z | (0, z) ∈ O} n →
  ∃ m, (m = n ∨ m = -n) ∧ HasEquationDegree (M 1) (c 1) (N 1) {z | (1, z) ∈ O} m
def EquationDegreeBasicProperties : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (r s : ℕ) (V : Type)
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (P : QuaternionicRepresentation r s V),
  QuaternionicRepresentation.IsQuaternionicUnitary P → ∀ (B : LiftedPrincipalBundle P 𝒜),
  Nonempty X → Nontrivial V → QuaternionicRepresentation.PreservesSpinorOrientation P → ∀ (M : CompatibleMetric B) (c : GaugeFactor r s → ℝ) (N : 𝒜.LocalFamily (V → EquationFibre r s V)),
  BundlePairWithSymbol.index (LiftedPrincipalBundle.deformationPair B) (CompatibleMetric.frameGeometry M) = 0 → IsEquivariantPointwisePerturbation B (fun _ => N) →
  ∀ O, M.IsAdmissibleDomain O → (M.IsCompactModuli c N O → ∃ n, HasEquationDegree M c N O n) ∧
  ((∀ z ∈ O, ¬ M.IsPerturbedSolution c 0 N z) → HasEquationDegree M c N O 0) ∧ (∀ n, HasEquationDegree M c N O n → HasEquationDegree M c N O (-n)) ∧
  (∀ (n : ℕ) (z : Fin (n + 1) → Configuration 𝒜 r s V),
    (∀ i, z i ∈ O ∧ M.IsPerturbedSolution c 0 N (z i) ∧ M.HasTrivialStabilizer (z i) ∧ M.IsRegular c N (z i)) →
    (∀ i j, M.IsGaugeEquivalent (z i) (z j) → i = j) → (∀ z' ∈ O, M.IsPerturbedSolution c 0 N z' → ∃ i, M.IsGaugeEquivalent (z i) z') →
    HasEquationDegree M c N O (∑ i, M.configurationRelativeSign c N (z 0) (z i))) ∧
  ∀ O₁ O₂ n₁ n₂, M.IsAdmissibleDomain O₁ → M.IsAdmissibleDomain O₂ → O₁ ⊆ O → O₂ ⊆ O →
    ((∀ z ∈ O, M.IsPerturbedSolution c 0 N z → z ∈ O₁) → (HasEquationDegree M c N O n₁ ↔ HasEquationDegree M c N O₁ n₁)) ∧
    ((∀ z ∈ O₁, M.IsSmoothConfiguration z → z ∉ O₂) → (∀ z ∈ O, M.IsPerturbedSolution c 0 N z → z ∈ O₁ ∪ O₂) → HasEquationDegree M c N O₁ n₁ →
      HasEquationDegree M c N O₂ n₂ → HasEquationDegree M c N O (n₁ + n₂) ∨ HasEquationDegree M c N O (n₁ - n₂))
def RealizationDegreeChargeConjInvariant : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (r s : ℕ) (V : Type)
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (P : QuaternionicRepresentation r s V),
  QuaternionicRepresentation.IsQuaternionicUnitary P → ∀ (B : LiftedPrincipalBundle P 𝒜),
  ∀ (𝒟 : DeformationPath B) (J : Set ℝ) (ℛ : OrientedCompletedRealization 𝒟 J) (N : ℝ → 𝒜.LocalFamily (V → EquationFibre r s V))
  (O O' : Set (ℝ × B.configCocycle.smoothSections)) (t : ℝ) (b : Fin s) (cc : V →L[ℝ] V), t ∈ J → IsEquivariantPointwisePerturbation B N → 𝒟.IsAdmissibleDomain O → 𝒟.IsAdmissibleDomain O' →
  P.IsConjFactorLift b cc → (∀ a a', ∀ x ∈ 𝒜.overlap a a', GaugeAmbientAlgebra.conjFactor b (SpinGaugeMonoid.gaugePart (B.liftedTransition a a') x) = SpinGaugeMonoid.gaugePart (B.liftedTransition a a') x) →
  (𝒟.metric t).ConjPreservesOrientation b cc → 𝒜.EqOnTargets (𝒟.perturbation t) 0 →
  (∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ v, N t a x (cc v) = EquationFibre.chargeConj b cc (N t a x v)) →
  (∀ u u' : B.configCocycle.smoothSections, 𝒜.EqOnTargets ((𝒟.configuration t u.1).chargeConj b cc).potential (𝒟.configuration t u'.1).potential →
    𝒜.EqOnTargets ((𝒟.configuration t u.1).chargeConj b cc).matterField (𝒟.configuration t u'.1).matterField → ((t, u) ∈ O ↔ (t, u') ∈ O')) →
  ∀ n, ℛ.HasPerturbedDegree N O t n → ℛ.HasPerturbedDegree N O' t n
def EquationDegreeChargeConjDoubling : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (r s : ℕ) (V : Type)
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (P : QuaternionicRepresentation r s V),
  QuaternionicRepresentation.IsQuaternionicUnitary P → ∀ (B : LiftedPrincipalBundle P 𝒜),
  Nonempty X → Nontrivial V → QuaternionicRepresentation.PreservesSpinorOrientation P → ∀ (M : CompatibleMetric B) (c : GaugeFactor r s → ℝ) (N : 𝒜.LocalFamily (V → EquationFibre r s V)),
  BundlePairWithSymbol.index (LiftedPrincipalBundle.deformationPair B) (CompatibleMetric.frameGeometry M) = 0 → IsEquivariantPointwisePerturbation B (fun _ => N) →
  ∀ (b : Fin s) (cc : V →L[ℝ] V), P.IsConjFactorLift b cc →
  (∀ a a', ∀ x ∈ 𝒜.overlap a a', GaugeAmbientAlgebra.conjFactor b (SpinGaugeMonoid.gaugePart (B.liftedTransition a a') x) = SpinGaugeMonoid.gaugePart (B.liftedTransition a a') x) → M.ConjPreservesOrientation b cc →
  (∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ v, N a x (cc v) = EquationFibre.chargeConj b cc (N a x v)) →
  (∀ z, M.IsPerturbedSolution c 0 N z → M.IsPerturbedSolution c 0 N (z.chargeConj b cc)) ∧
  ∀ O O₁, M.IsAdmissibleDomain O → M.IsAdmissibleDomain O₁ → M.IsAdmissibleDomain {z | z.chargeConj b cc ∈ O₁} ∧ (O₁ ⊆ O → {z | z.chargeConj b cc ∈ O₁} ⊆ O →
    (∀ z ∈ O₁, M.IsSmoothConfiguration z → z.chargeConj b cc ∉ O₁) → (∀ z ∈ O, M.IsPerturbedSolution c 0 N z → z ∈ O₁ ∨ z.chargeConj b cc ∈ O₁) →
    ∀ n, HasEquationDegree M c N O₁ n → HasEquationDegree M c N O (2 * n))
end MonopoleEquations
