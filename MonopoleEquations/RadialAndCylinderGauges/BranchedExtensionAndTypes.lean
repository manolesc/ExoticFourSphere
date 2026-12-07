import MonopoleEquations.RadialAndCylinderGauges.MetricAndCovarianceProperties
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter
noncomputable section
namespace MonopoleEquations
namespace PlanarFieldEquations
def positiveClassTypes : Set (Fin 4 → ℝ) := {y |
  (((y 0 = 1 / 6 ∨ y 0 = -1 / 2) ∧ ∃ k l : ℤ, y 2 = 2 * k / 3 ∧ y 3 = 2 * l / 3) ∨
   ((y 0 = -1 / 6 ∨ y 0 = 1 / 2) ∧ ∃ k l : ℤ, y 2 = 1 / 3 + 2 * k / 3 ∧ y 3 = 1 / 3 + 2 * l / 3)) ∧
  (y 1 = 1 / 6 ∨ y 1 = -1 / 2)}
def negLastTwoCoords (y : Fin 4 → ℝ) : Fin 4 → ℝ := ![y 0, y 1, -y 2, -y 3]
def baseType : Fin 4 → ℝ := ![1 / 6, 1 / 6, 0, 0]
def typeIsotropy (y : Fin 4 → ℝ) : GaugeAmbientAlgebra 2 2 := torusExp y Real.pi * star imaginaryUnitGauge
def branchedFrameChange (y : Fin 4 → ℝ) (u : ℂ) : SpinGaugeMonoid 2 2 := rotationLift (Complex.arg u / 2) (torusExp (-(3 / 2 : ℝ) • y) (Complex.arg u))
def toBranchedFrameVariation (y : Fin 4 → ℝ) (v : ℂ → FieldSpace) (u : ℂ) : FieldSpace := fieldSymmetryAction (branchedFrameChange y u) (v (threeHalvesPow u))
def toBranchedFrame (y : Fin 4 → ℝ) (c : ℂ → FieldSpace) (u : ℂ) : FieldSpace := toBranchedFrameVariation y c u + WithLp.toLp 2 (WithLp.toLp 2
  ![(-(Real.exp (-branchedCoverMetric.logConformalFactor u) * u.im / ‖u‖ ^ 2)) • torusVector ((3 / 2 : ℝ) • y), 0,
    (Real.exp (-branchedCoverMetric.logConformalFactor u) * u.re / ‖u‖ ^ 2) • torusVector ((3 / 2 : ℝ) • y), 0], 0)
def polynomialToBranchedFrame (e : ℂ → BoundedPolynomialMap) (u : ℂ) : BoundedPolynomialMap := (e (threeHalvesPow u)).conjugate (rotationLift (Complex.arg u / 2) 1)
def IsBranchedExtension (y : Fin 4 → ℝ) (c cU : ℂ → FieldSpace) : Prop := ContDiff ℝ ∞ cU ∧ ∀ u, u ≠ 0 → cU u = toBranchedFrame y c u
def reflectConfiguration (c : ℂ → FieldSpace) : ℂ → FieldSpace := fieldPullback negConj (fun _ => reflectionLift) c
def reflectPolynomialMap (e : ℂ → BoundedPolynomialMap) (z : ℂ) : BoundedPolynomialMap := (e (negConj z)).conjugate reflectionLift
end PlanarFieldEquations
open PlanarFieldEquations

def FreeActionNearOrbit : Prop := ∃ δ > 0, ∀ v, NearBasePointOrbit δ v → (∀ g ∈ unitary (GaugeAmbientAlgebra 2 2), bifundamentalDoubletFirstRep.groupAction g v = v → bifundamentalDoubletFirstRep.groupAction g = 1) ∧
  ∀ ξ : GaugeAlgebra, δ * ‖ξ‖ ≤ ‖infinitesimalRepresentation ξ v‖
def WeightedGaugeGroupAction : Prop := ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ y, WeightedGauge y 1 ∧
  (∀ g h, WeightedGauge y g → WeightedGauge y h → WeightedGauge y (g * h)) ∧ (∀ g, WeightedGauge y g → WeightedGauge y (star g)) ∧
  (∀ g c, WeightedGauge y g → WeightedConfiguration τ y c → WeightedConfiguration τ y (planarGaugeAction (warpedMetric τ) g c)) ∧
  (∀ g v, WeightedGauge y g → WeightedVariation τ v → WeightedVariation τ fun z => fieldSymmetryAction (1, 1, g z) (v z)) ∧
  (∀ c ξ, WeightedConfiguration τ y c → WeightedInfinitesimalGauge y ξ → WeightedVariation τ (planarInfinitesimalGaugeAction (warpedMetric τ) c ξ)) ∧
  (∀ c c', (∀ z ∈ puncturedPlane, c z = c' z) → WeightedConfiguration τ y c → WeightedConfiguration τ y c') ∧
  (∀ c, WeightedConfiguration τ y c → ContDiffOn ℝ ∞ c puncturedPlane ∧ (∀ z ∈ puncturedPlane, c z = fieldSymmetryAction negationLift (c (-z))) ∧ WeightedGaugeEquivalent τ y c c ∧
    Tendsto (fun z => c z - hyperbolicProductSeed z) (cocompact ℂ) (𝓝 0) ∧ ∀ c', WeightedGaugeEquivalent τ y c c' → WeightedConfiguration τ y c' ∧ WeightedGaugeEquivalent τ y c' c ∧
      ∀ c'', WeightedGaugeEquivalent τ y c' c'' → WeightedGaugeEquivalent τ y c c'') ∧
  ∀ t₀ t' R₁ (e : ℂ → BoundedPolynomialMap) c c', (∀ z, (e z).IsEquivariant) → 0 < R₁ → WeightedGaugeEquivalent τ y c c' → BoundedWeightedSolution t₀ t' τ y R₁ e c →
    BoundedWeightedSolution t₀ t' τ y R₁ e c' ∧ (HasTrivialWeightedKernel t₀ t' τ e c → HasTrivialWeightedKernel t₀ t' τ e c')
def AdmissiblePerturbationOperations : Prop := (∀ R₁ R₂ α N (e : Fin N → ℂ → BoundedPolynomialMap) (l : RealCoordinateSpace N), (∀ j, AdmissiblePerturbation R₁ R₂ α (e j)) →
    AdmissiblePerturbation R₁ R₂ α (linearCombination l e)) ∧
  (∀ (R₁ R₂ : ℝ) (e : ℂ → BoundedPolynomialMap), 2 ≤ R₁ → AdmissiblePerturbation R₁ R₂ (-Real.pi) e →
    AdmissiblePerturbation (R₁ ^ (2 / 3 : ℝ)) (R₂ ^ (2 / 3 : ℝ)) (2 * Real.pi / 3) (polynomialToBranchedFrame e) ∧ AdmissiblePerturbation R₁ R₂ (-Real.pi) (reflectPolynomialMap e)) ∧
  ∀ N (e : Fin N → ℂ → BoundedPolynomialMap) (l : RealCoordinateSpace N), polynomialToBranchedFrame (linearCombination l e) = linearCombination l (fun j => polynomialToBranchedFrame (e j)) ∧
    reflectPolynomialMap (linearCombination l e) = linearCombination l fun j => reflectPolynomialMap (e j)
def WeightedSolutionExtendsToUPlane : Prop := ∀ t₀ t' : ℝ, 1 ≤ t₀ → 2 < t' →
  ∀ (R₁ R₂ : ℝ) (e : ℂ → BoundedPolynomialMap), 2 ≤ R₁ → AdmissiblePerturbation R₁ R₂ (-Real.pi) e →
  ∀ y ∈ positiveClassTypes, ∀ c, BoundedWeightedSolution t₀ t' 0 y R₁ e c →
  ∃ c' cU, WeightedGaugeEquivalent 0 y c c' ∧ IsBranchedExtension y c' cU ∧ IsEquivariantFiniteDefectSolution t₀ t' (R₁ ^ (2 / 3 : ℝ)) (polynomialToBranchedFrame e) (typeIsotropy y) cU
def RegularityTransfersToUPlane : Prop := ∀ t₀ t' : ℝ, 1 ≤ t₀ → 2 < t' →
  ∀ (R₁ R₂ : ℝ) (e : ℂ → BoundedPolynomialMap), 2 ≤ R₁ → AdmissiblePerturbation R₁ R₂ (-Real.pi) e →
  ∀ y ∈ positiveClassTypes, ∀ c cU, BoundedWeightedSolution t₀ t' 0 y R₁ e c → IsBranchedExtension y c cU →
  HasTrivialWeightedKernel t₀ t' 0 e c → HasTrivialEquivariantKernel t₀ t' (polynomialToBranchedFrame e) (typeIsotropy y) cU
def ExponentTypeGaugeInvariant : Prop := ∀ y ∈ positiveClassTypes, ∀ y' ∈ positiveClassTypes, ∀ c c' cU cU', WeightedConfiguration 0 y c → WeightedConfiguration 0 y' c' → IsBranchedExtension y c cU →
  IsBranchedExtension y' c' cU' → (GaugeEquivalent cU cU' ↔ y = y' ∧ WeightedGaugeEquivalent 0 y c c')
def UPlaneSolutionNormalForm : Prop := ∀ t₀ t' : ℝ, 1 ≤ t₀ → 2 < t' →
  ∃ δ₀ > 0, ∃ R₀ ≥ (2 : ℝ), ∀ R₁ ≥ R₀, ∀ (R₂ : ℝ) (N : ℕ) (e : Fin N → ℂ → BoundedPolynomialMap),
  (∀ j, AdmissiblePerturbation R₁ R₂ (-Real.pi) (e j)) → ∃ ε > 0, ∀ l : RealCoordinateSpace N, ‖l‖ < ε → ∀ δ ≤ δ₀, ∀ h cU,
  IsEquivariantFiniteDefectSolution t₀ t' (R₁ ^ (2 / 3 : ℝ)) (polynomialToBranchedFrame (linearCombination l e)) h cU → HasWindingClass 1 (R₁ ^ (2 / 3 : ℝ)) δ (fun u => (cU u).snd) →
  ∃ y ∈ positiveClassTypes, ∃ c cU', BoundedWeightedSolution t₀ t' 0 y R₁ (linearCombination l e) c ∧ IsBranchedExtension y c cU' ∧ GaugeEquivalent cU' cU
def SolutionExponentsBounded : Prop := ∀ t₀ t' : ℝ, 1 ≤ t₀ → 2 < t' →
  ∃ C : ℝ, ∃ R₀ ≥ (2 : ℝ), ∀ R₁ ≥ R₀, ∀ (R₂ : ℝ) (N : ℕ) (e : Fin N → ℂ → BoundedPolynomialMap),
  (∀ j, AdmissiblePerturbation R₁ R₂ (-Real.pi) (e j)) → ∃ ε > 0, ∀ τ y (l : RealCoordinateSpace N) c, AdmissibleExponentsAt τ y → ‖l‖ < ε →
    BoundedWeightedSolution t₀ t' τ y R₁ (linearCombination l e) c → |y 2| ≤ C ∧ |y 3| ≤ C
def RegularSolutionListReflectionInvariant : Prop := ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ t₀ t' y R₁ (e : ℂ → BoundedPolynomialMap) m c, 0 < R₁ →
  FiniteRegularSolutionList t₀ t' τ y R₁ e m c → FiniteRegularSolutionList t₀ t' τ (negLastTwoCoords y) R₁ (reflectPolynomialMap e) m fun i => reflectConfiguration (c i)
def ExponentTypesAndPathsAdmissible : Prop := (∀ y ∈ positiveClassTypes, AdmissibleExponentsAt 0 y ∧ negLastTwoCoords y ∈ positiveClassTypes ∧ negLastTwoCoords (negLastTwoCoords y) = y) ∧ baseType ∈ positiveClassTypes ∧ negLastTwoCoords baseType = baseType ∧
  (∀ C : ℝ, {y ∈ positiveClassTypes | |y 2| ≤ C ∧ |y 3| ≤ C}.Finite) ∧
  (∃ p : PlanarFieldEquations.ParameterPath, p.IsAdmissible ∧ p.tauAt 0 = 0 ∧ p.exponentsAt 0 = baseType ∧ p.tauAt 1 = 1 ∧ p.exponentsAt 1 = 0) ∧
  ∀ y ∈ positiveClassTypes, negLastTwoCoords y = y → y ≠ baseType → ∃ p : PlanarFieldEquations.ParameterPath, p.IsAdmissible ∧ p.tauAt 0 = 0 ∧ p.exponentsAt 0 = y ∧ p.tauAt 1 = 1 ∧
    (p.exponentsAt 1 0 = -1 / 2 ∨ p.exponentsAt 1 1 = -1 / 2)
def DefectVanishesAtEndpoint : Prop := ∀ t₀ t' : ℝ, 1 ≤ t₀ → 2 < t' →
  ∀ y c, AdmissibleExponentsAt 1 y → WeightedSolution t₀ t' 1 y 0 c → ∀ z ∈ puncturedPlane, planarDefectDensity t₀ t' hyperbolicPlaneProductMetric c z = 0
def ZeroDefectIsGaugeSeed : Prop := ∀ t₀ t' : ℝ, 1 ≤ t₀ → 2 < t' →
  ∀ y c, WeightedConfiguration 1 y c → (∀ z ∈ puncturedPlane, fieldEquations (doubletCouplings t₀ t') hyperbolicPlaneProductMetric c z = 0 ∧ planarDefectDensity t₀ t' hyperbolicPlaneProductMetric c z = 0) →
  ∃ g, IsSmoothUnitaryGauge puncturedPlane g ∧ (∀ z ∈ puncturedPlane, c z = planarGaugeAction hyperbolicPlaneProductMetric g hyperbolicProductSeed z) ∧ Tendsto g (cocompact ℂ) (𝓝 1)
def SeedOrbitExponentsNeHalf : Prop := ∀ y c g, WeightedConfiguration 1 y c → IsSmoothUnitaryGauge puncturedPlane g → (∀ z ∈ puncturedPlane, c z = planarGaugeAction hyperbolicPlaneProductMetric g hyperbolicProductSeed z) →
  y 0 ≠ -1 / 2 ∧ y 1 ≠ -1 / 2
def SeedStabilizerIsWeightedGauge : Prop := WeightedConfiguration 1 0 hyperbolicProductSeed ∧ ∀ c g, WeightedConfiguration 1 0 c → IsSmoothUnitaryGauge puncturedPlane g → (∀ z ∈ puncturedPlane, c z = planarGaugeAction hyperbolicPlaneProductMetric g hyperbolicProductSeed z) →
  Tendsto g (cocompact ℂ) (𝓝 1) → WeightedGauge 0 g
def SeedHasTrivialWeightedKernel : Prop := ∀ t₀ t' : ℝ, 1 ≤ t₀ → 2 < t' → HasTrivialWeightedKernel t₀ t' 1 0 hyperbolicProductSeed

def ExistsPerturbationWithSolutionParity : Prop := ∀ t₀ t' : ℝ, 1 ≤ t₀ → 2 < t' →
  ∃ R₀ ≥ (2 : ℝ), ∀ R₁ ≥ R₀, ∃ (R₂ : ℝ) (N : ℕ) (e : Fin N → ℂ → BoundedPolynomialMap),
  (∀ j, AdmissiblePerturbation R₁ R₂ (-Real.pi) (e j)) ∧ ∀ ε > 0, ∃ l : RealCoordinateSpace N, ‖l‖ < ε ∧
    ∃ (m : (Fin 4 → ℝ) → ℕ) (c : ∀ y, Fin (m y) → ℂ → FieldSpace),
      (∀ y ∈ positiveClassTypes, FiniteRegularSolutionList t₀ t' 0 y R₁ (linearCombination l e) (m y) (c y)) ∧ Odd (m baseType) ∧
      (∀ y ∈ positiveClassTypes, negLastTwoCoords y = y → y ≠ baseType → Even (m y)) ∧ (∀ y ∈ positiveClassTypes, m (negLastTwoCoords y) % 2 = m y % 2) ∧
      {y ∈ positiveClassTypes | m y ≠ 0}.Finite
end MonopoleEquations
