import MonopoleEquations.SectionSpacesAndFibreAlgebras.GaugeGroupAndDeformationHypotheses
import MonopoleEquations.ThickenedFiniteIndexSystems.DegreeProperties
import MonopoleEquations.BundlePairOrientation.OrientationSignProperties
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W'] [InnerProductSpace ℝ W']
structure TransitionCocycle.IsSmoothFibreMapFamily (κ : TransitionCocycle 𝒜 W) (κ' : TransitionCocycle 𝒜 W') (n : ℝ → 𝒜.LocalFamily (W → W')) : Prop where
  contDiffOn : ∀ a, ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace × W => n z.1 a z.2.1 z.2.2) (univ ×ˢ 𝒜.chartTarget a ×ˢ univ)
  apply_transition_eq : ∀ t a b, ∀ x ∈ 𝒜.overlap a b, ∀ v, n t a x (κ a b x v) = κ' a b x (n t b (𝒜.transition a b x) v)
def IsSuperpositionOperator {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} (σ : InnerProductScale κ.smoothSections) (σ' : InnerProductScale κ'.smoothSections) (m : ℕ)
    (n : ℝ → 𝒜.LocalFamily (W → W')) (f : ℝ → σ.CompletedLevel m → σ'.CompletedLevel m) : Prop :=
  (ContDiff ℝ ∞ fun z : ℝ × σ.CompletedLevel m => f z.1 z.2) ∧ ∀ t (u : κ.smoothSections) (u' : κ'.smoothSections),
    (∀ a, ∀ x ∈ 𝒜.chartTarget a, u'.1 a x = n t a x (u.1 a x)) → f t (σ.toCompletedLevel m u) = σ'.toCompletedLevel m u'
open Classical in
def superpositionOperator {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} (σ : InnerProductScale κ.smoothSections) (σ' : InnerProductScale κ'.smoothSections) (m : ℕ)
    (n : ℝ → 𝒜.LocalFamily (W → W')) : ℝ → σ.CompletedLevel m → σ'.CompletedLevel m :=
  if h : ∃ f, IsSuperpositionOperator σ σ' m n f then h.choose else 0
def FiniteAtlas.TendstoInSmoothTopology (𝒜 : FiniteAtlas X) (u : ℕ → 𝒜.LocalFamily W) (v : 𝒜.LocalFamily W) : Prop :=
  ∀ a K k, IsCompact K → K ⊆ 𝒜.chartTarget a → ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ K, jetNormSq k (u n a - v a) x < ε
end

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜}

abbrev GaugeFixedEquationFibre (r s : ℕ) (V : Type) := OrthogonalSum (OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s))) V
def LiftedPrincipalBundle.gaugeFixedEquationCocycle (B : LiftedPrincipalBundle P 𝒜) : TransitionCocycle 𝒜 (GaugeFixedEquationFibre r s V) := (B.adjointCocycle.orthogonalSum (B.selfDualCocycle B.adjointCocycle)).orthogonalSum B.negativeActionCocycle
def EquationFibre.toGaugeFixedEquationFibre (y : EquationFibre r s V) : GaugeFixedEquationFibre r s V := WithLp.toLp 2 (WithLp.toLp 2 (0, y.fst), y.snd)
structure IsEquivariantPointwisePerturbation (B : LiftedPrincipalBundle P 𝒜) (N : ℝ → 𝒜.LocalFamily (V → EquationFibre r s V)) : Prop where
  isSmoothFibreMapFamily : B.positiveActionCocycle.IsSmoothFibreMapFamily B.equationCocycle N
  apply_groupAction_eq : ∀ t a, ∀ x ∈ 𝒜.chartTarget a, ∀ g ∈ unitary (GaugeAmbientAlgebra r s), ∀ v, N t a x (P.groupAction g v) = (P.gaugeToFibreAlgebra g).actOnEquation (N t a x v)

namespace CompatibleMetric
variable (M : CompatibleMetric B) (c : GaugeFactor r s → ℝ) (η : 𝒜.LocalFamily (SelfDualTensor (InfinitesimalGaugeAlgebra r s))) (N : 𝒜.LocalFamily (V → EquationFibre r s V))
def IsPerturbedSolution (cf : Configuration 𝒜 r s V) : Prop := M.IsSmoothConfiguration cf ∧ ∀ a, ∀ x ∈ 𝒜.chartTarget a,
  (WithLp.toLp 2 (P.curvatureResidual c (M.frame a) (cf.potential a) (cf.matterField a) x - η a x, P.chiralOperator (M.frame a) (cf.potential a) (cf.matterField a) x) : EquationFibre r s V) =
    N a x (cf.matterField a x)
def IsDeformationOperator (cf : Configuration 𝒜 r s V) (T : B.configCocycle.smoothSections →ₗ[ℝ] B.gaugeFixedEquationCocycle.smoothSections) : Prop := ∀ v a, ∀ x ∈ 𝒜.chartTarget a,
  (T v).1 a x = P.deformationOperator c (M.frame a) (cf.potential a) (cf.matterField a) (v.1 a) x -
    EquationFibre.toGaugeFixedEquationFibre (fderiv ℝ (N a x) (cf.matterField a x) (v.1 a x).snd)
def IsRegular (cf : Configuration 𝒜 r s V) : Prop := ∃ T, M.IsDeformationOperator c N cf T ∧ Function.Bijective T
open Classical in
def configurationRelativeSign (cf cf' : Configuration 𝒜 r s V) : ℤ :=
  if ∀ (σ : InnerProductScale B.configCocycle.smoothSections) (σ' : InnerProductScale B.gaugeFixedEquationCocycle.smoothSections) (T T' : B.configCocycle.smoothSections →ₗ[ℝ] B.gaugeFixedEquationCocycle.smoothSections), IsEquivalentToCoordinateNorm σ → IsEquivalentToCoordinateNorm σ' →
    M.IsDeformationOperator c N cf T → M.IsDeformationOperator c N cf' T' → relativeSign (σ.continuousExtension σ' (7 + 1) 7 T) (σ.continuousExtension σ' (7 + 1) 7 T') = 1
  then 1 else -1
def HasTrivialStabilizer (cf : Configuration 𝒜 r s V) : Prop :=
  (∀ ξ ∈ B.adjointCocycle.smoothSections, (∀ a, ∀ x ∈ 𝒜.chartTarget a, P.infinitesimalGaugeAction (M.frame a) (cf.potential a) (cf.matterField a) (ξ a) x = 0) → ξ = 0) ∧
  ∀ g, B.IsGaugeTransformation g → 𝒜.EqOnTargets cf.potential (M.applyGauge g cf).potential → 𝒜.EqOnTargets cf.matterField (M.applyGauge g cf).matterField →
    ∀ a, ∀ x ∈ 𝒜.chartTarget a, P.IsIneffectiveCentral (1, 1, g a x)
end CompatibleMetric

structure OrientedCompletedRealization (𝒟 : DeformationPath B) (J : Set ℝ) where
  scaledSystem : B.ScaledSystem
  isGeometric : 𝒟.IsGeometric scaledSystem
  gaugeGroup : Type
  [instGroupGaugeGroup : Group gaugeGroup]
  gaugeSystem : ParametrizedGaugeSystem (scaledSystem.configScale.CompletedLevel (7 + 1)) (scaledSystem.equationScale.CompletedLevel 7) (scaledSystem.infinitesimalScale.CompletedLevel (7 + 2)) (scaledSystem.infinitesimalScale.CompletedLevel 7) gaugeGroup
  gaugeGroupValue : gaugeGroup → scaledSystem.algebraScale.CompletedLevel (7 + 2)
  isLevelCompletion : scaledSystem.IsLevelCompletion 7 J gaugeSystem gaugeGroupValue
  referenceOperator : ℝ → scaledSystem.configScale.CompletedLevel (7 + 1) →L[ℝ] (scaledSystem.equationScale.CompletedLevel 7 × scaledSystem.infinitesimalScale.CompletedLevel 7) × RealCoordinateSpace 0
  isOrientedIndexZero : gaugeSystem.IsOrientedIndexZero referenceOperator
attribute [instance] OrientedCompletedRealization.instGroupGaugeGroup

namespace DeformationPath
variable (𝒟 : DeformationPath B) (N : ℝ → 𝒜.LocalFamily (V → EquationFibre r s V)) (O : Set (ℝ × B.configCocycle.smoothSections))
structure IsAdmissibleDomain : Prop where
  mem_of_isGaugeEquivalent : ∀ t u u', (t, u) ∈ O → (𝒟.metric t).IsGaugeEquivalent (𝒟.configuration t u.1) (𝒟.configuration t u'.1) → (t, u') ∈ O
  exists_jetNormSq_ball_subset : ∀ z ∈ O, ∃ (K : CompactShrinking 𝒜) (ε : ℝ), 0 < ε ∧ ∀ z' : ℝ × B.configCocycle.smoothSections, |z'.1 - z.1| < ε →
    (∀ a, ∀ x ∈ K.compactPiece a, jetNormSq 1 (z'.2.1 a - z.2.1 a) x < ε) → z' ∈ O
def IsSolutionInDomain (z : ℝ × B.configCocycle.smoothSections) : Prop :=
  z ∈ O ∧ (𝒟.metric z.1).IsPerturbedSolution (𝒟.coupling z.1) (𝒟.perturbation z.1) (N z.1) (𝒟.configuration z.1 z.2.1)
structure IsCompactModuloGauge (S : Set ℝ) : Prop where
  isIrreducible_of_isSolutionInDomain : ∀ z, 𝒟.IsSolutionInDomain N O z → z.1 ∈ S → (𝒟.metric z.1).HasTrivialStabilizer (𝒟.configuration z.1 z.2.1)
  exists_subseq_tendstoInSmoothTopology : ∀ z : ℕ → ℝ × B.configCocycle.smoothSections, (∀ n, 𝒟.IsSolutionInDomain N O (z n) ∧ (z n).1 ∈ S) →
    ∃ (φ : ℕ → ℕ) (u : ℕ → B.configCocycle.smoothSections) (z₀ : ℝ × B.configCocycle.smoothSections), StrictMono φ ∧ 𝒟.IsSolutionInDomain N O z₀ ∧ z₀.1 ∈ S ∧
      Tendsto (fun n => (z (φ n)).1) atTop (𝓝 z₀.1) ∧ 𝒜.TendstoInSmoothTopology (fun n => (u n).1) z₀.2.1 ∧
      ∀ n, (𝒟.metric (z (φ n)).1).IsGaugeEquivalent (𝒟.configuration (z (φ n)).1 (z (φ n)).2.1) (𝒟.configuration (z (φ n)).1 (u n).1)
end DeformationPath

namespace OrientedCompletedRealization
variable {𝒟 : DeformationPath B} {J : Set ℝ} (ℛ : OrientedCompletedRealization 𝒟 J) (N : ℝ → 𝒜.LocalFamily (V → EquationFibre r s V))
  (O : Set (ℝ × B.configCocycle.smoothSections))
def completedDomain : Set (ℝ × ℛ.scaledSystem.configScale.CompletedLevel (7 + 1)) :=
  {z | ∃ ε > 0, ∀ z' : ℝ × B.configCocycle.smoothSections, dist (z'.1, ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) z'.2) z < ε → z' ∈ O}
def perturbationTerm (t : ℝ) (x : ℛ.scaledSystem.configScale.CompletedLevel (7 + 1)) : ℛ.scaledSystem.equationScale.CompletedLevel 7 :=
  -ℛ.scaledSystem.equationScale.inclusion (7 + 1) 7 (superpositionOperator ℛ.scaledSystem.configScale ℛ.scaledSystem.equationScale (7 + 1) (fun t a y w => N t a y w.snd) t x)
def perturbedSystem := ℛ.gaugeSystem.withFieldEquation (fun t x => ℛ.gaugeSystem.fieldEquation t x + ℛ.perturbationTerm N t x) (ℛ.gaugeSystem.domain ∩ ℛ.completedDomain O)
def HasPerturbedDegree (t : ℝ) (n : ℤ) : Prop := (ℛ.perturbedSystem N O).HasDegree ℛ.referenceOperator t n
def configurationSign (t : ℝ) (u : B.configCocycle.smoothSections) : ℤ :=
  relativeSign (ℛ.referenceOperator t) (((ℛ.perturbedSystem N univ).deformationOperator t (ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u)).prod 0)
end OrientedCompletedRealization
end MonopoleEquations
