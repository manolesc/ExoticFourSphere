import MonopoleEquations.RadialAndCylinderGauges.PlanarFieldEquations
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter
noncomputable section
namespace MonopoleEquations
namespace PlanarFieldEquations

def BoundedWeightedSolution (t₀ t' τ : ℝ) (y : Fin 4 → ℝ) (R₁ : ℝ) (e : ℂ → BoundedPolynomialMap) (c : ℂ → FieldSpace) : Prop :=
  WeightedSolution t₀ t' τ y e c ∧ ∀ z, R₁ ≤ ‖z‖ → ‖(c z).snd‖ ≤ 2
def WeightedGaugeEquivalent (τ : ℝ) (y : Fin 4 → ℝ) (c c' : ℂ → FieldSpace) : Prop :=
  ∃ g, WeightedGauge y g ∧ ∀ z ∈ puncturedPlane, c' z = planarGaugeAction (warpedMetric τ) g c z
structure FiniteRegularSolutionList (t₀ t' τ : ℝ) (y : Fin 4 → ℝ) (R₁ : ℝ) (e : ℂ → BoundedPolynomialMap) (m : ℕ) (c : Fin m → ℂ → FieldSpace) : Prop where
  boundedWeightedSolution : ∀ i, BoundedWeightedSolution t₀ t' τ y R₁ e (c i)
  regular : ∀ i, HasTrivialWeightedKernel t₀ t' τ e (c i)
  eq_of_weightedGaugeEquivalent : ∀ i j, WeightedGaugeEquivalent τ y (c i) (c j) → i = j
  exists_weightedGaugeEquivalent : ∀ c', BoundedWeightedSolution t₀ t' τ y R₁ e c' → ∃ i, WeightedGaugeEquivalent τ y (c i) c'
def NearBasePointOrbit (δ : ℝ) (v : MatterSpace) : Prop := ∃ g ∈ unitary (GaugeAmbientAlgebra 2 2), ‖v - bifundamentalDoubletFirstRep.groupAction g basePointSpinor‖ < δ
end PlanarFieldEquations
open PlanarFieldEquations

def SolutionsNearOrbitAtInfinity : Prop := ∀ t₀ t' : ℝ, 1 ≤ t₀ → 2 < t' → ∀ δ > 0, ∃ R₀ ≥ 2,
  (∀ τ y c, AdmissibleExponentsAt τ y → WeightedSolution t₀ t' τ y 0 c → ∀ z : ℂ, R₀ ≤ ‖z‖ → NearBasePointOrbit δ (c z).snd) ∧
  ∀ R₁ ≥ R₀, ∀ (R₂ : ℝ) (N : ℕ) (e : Fin N → ℂ → BoundedPolynomialMap), (∀ j, AdmissiblePerturbation R₁ R₂ (-Real.pi) (e j)) → ∃ ε > 0,
    ∀ τ y (l : RealCoordinateSpace N) c, AdmissibleExponentsAt τ y → ‖l‖ < ε → BoundedWeightedSolution t₀ t' τ y R₁ (linearCombination l e) c →
      ∀ z : ℂ, R₀ ≤ ‖z‖ → NearBasePointOrbit δ (c z).snd
def CompactnessAlongPaths : Prop := ∀ t₀ t' : ℝ, 1 ≤ t₀ → 2 < t' → ∃ R₀ ≥ 2, ∀ R₁ ≥ R₀, ∀ (R₂ : ℝ) (N : ℕ) (e : Fin N → ℂ → BoundedPolynomialMap),
  (∀ j, AdmissiblePerturbation R₁ R₂ (-Real.pi) (e j)) → ∃ ε > 0, ∀ p : PlanarFieldEquations.ParameterPath, p.IsAdmissible →
  ∀ (s : ℕ → ℝ) (l : ℕ → RealCoordinateSpace N) (c : ℕ → ℂ → FieldSpace), (∀ n, ‖l n‖ < ε) →
    (∀ n, BoundedWeightedSolution t₀ t' (p.tauAt (s n)) (p.exponentsAt (s n)) R₁ (linearCombination (l n) e) (c n)) →
    ∃ (φ : ℕ → ℕ) (g : ℕ → ℂ → GaugeAmbientAlgebra 2 2) (d : ℝ) (C : ℕ → ℝ), StrictMono φ ∧ 0 < d ∧ ∀ n,
      WeightedGauge (p.exponentsAt (s (φ n))) (g n) ∧ ∀ j, WeightedBounds (p.tauAt (s (φ n))) d j (C j)
        (planarGaugeAction (warpedMetric (p.tauAt (s (φ n)))) (g n) (c (φ n)) - referenceConfiguration (p.tauAt (s (φ n))) (p.exponentsAt (s (φ n))))
def CokernelUniqueContinuation : Prop := ∀ t₀ t' : ℝ, 1 ≤ t₀ → 2 < t' → ∀ (τ : ℝ) (c : ℂ → FieldSpace) (χ : ℂ → EquationSpace) (O : Set ℂ), τ ∈ Set.Icc (0 : ℝ) 1 →
  ContDiffOn ℝ ∞ c puncturedPlane → ContDiffOn ℝ ∞ χ puncturedPlane → (∀ z ∈ puncturedPlane, c z = fieldSymmetryAction negationLift (c (-z))) →
  (∀ z ∈ puncturedPlane, χ z = equationSymmetryAction negationLift (χ (-z))) →
  (∀ v : ℂ → FieldSpace, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ puncturedPlane →
    (∀ z, v z = fieldSymmetryAction negationLift (v (-z))) →
    ∫ z, ⟪linearizedEquations (doubletCouplings t₀ t') (warpedMetric τ) c v z, χ z⟫ * (warpedMetric τ).volumeDensity z = 0) →
  IsOpen O → O.Nonempty → O ⊆ puncturedPlane → (∀ z ∈ O, χ z = 0) → ∀ z ∈ puncturedPlane, χ z = 0
def EquivariantPolynomialsSpan : Prop := ∃ δ > 0, ∀ v, NearBasePointOrbit δ v → ∀ w : EquationSpace, ∃ e : BoundedPolynomialMap, e.IsEquivariant ∧ e.eval v = w
def BasePointOrbitFree : Prop := ∃ C : ℝ, ∀ g ∈ unitary (GaugeAmbientAlgebra 2 2), ∃ γ ∈ unitary (GaugeAmbientAlgebra 2 2), bifundamentalDoubletFirstRep.groupAction γ = 1 ∧
  ‖g - γ‖ ≤ C * ‖bifundamentalDoubletFirstRep.groupAction g basePointSpinor - basePointSpinor‖

def ModTwoSolutionCountInvariant : Prop := ∀ t₀ t' : ℝ, 1 ≤ t₀ → 2 < t' → ∃ (par : ℝ → (Fin 4 → ℝ) → ZMod 2) (R₀ : ℝ),
  (∀ p : PlanarFieldEquations.ParameterPath, p.IsAdmissible → par (p.tauAt 0) (p.exponentsAt 0) = par (p.tauAt 1) (p.exponentsAt 1)) ∧
  (∀ τ y, AdmissibleExponentsAt τ y → ∀ R₁ ≥ R₀, ∀ (R₂ : ℝ) (N : ℕ) (e : Fin N → ℂ → BoundedPolynomialMap),
    (∀ j, AdmissiblePerturbation R₁ R₂ (-Real.pi) (e j)) → ∃ ε > 0, ∀ l : RealCoordinateSpace N, ‖l‖ < ε →
      ∀ m c, FiniteRegularSolutionList t₀ t' τ y R₁ (linearCombination l e) m c → par τ y = m) ∧
  ∀ (τ : ℝ) (T : Finset (Fin 4 → ℝ)), (∀ y ∈ T, AdmissibleExponentsAt τ y) → ∀ R₁ ≥ R₀,
    ∃ (R₂ : ℝ) (N : ℕ) (e : Fin N → ℂ → BoundedPolynomialMap), (∀ j, AdmissiblePerturbation R₁ R₂ (-Real.pi) (e j)) ∧ ∀ ε > 0,
      ∃ l : RealCoordinateSpace N, ‖l‖ < ε ∧ ∀ y ∈ T, ∃ m c, FiniteRegularSolutionList t₀ t' τ y R₁ (linearCombination l e) m c

def SignClassWellDefined : Prop := ∃ δ₀ > 0, ∃ K ≥ (1 : ℝ), ∀ δ ≤ δ₀, ∀ (R : ℝ) (Φ : ℂ → MatterSpace),
  (∀ w w', IsSign w → IsSign w' → HasWindingClass w R δ Φ → HasWindingClass w' R δ Φ → w = w') ∧
  (∀ w (g : ℂ → GaugeAmbientAlgebra 2 2), Continuous g → (∀ u, g u ∈ unitary (GaugeAmbientAlgebra 2 2)) → HasWindingClass w R δ Φ →
    HasWindingClass w R δ fun u => bifundamentalDoubletFirstRep.groupAction (g u) (Φ u)) ∧
  (ContinuousOn Φ {u | ‖u‖ = R} → 0 < R →
    (∀ θ : ℝ, ∃ g ∈ unitary (GaugeAmbientAlgebra 2 2), ‖Φ (R * Complex.exp (θ * Complex.I)) -
      bifundamentalDoubletFirstRep.quaternionMul (quaternionExpJ (-θ / 4)) (bifundamentalDoubletFirstRep.groupAction g basePointSpinor)‖ < δ / K) → HasWindingClass 1 R δ Φ ∨ HasWindingClass (-1) R δ Φ)

end MonopoleEquations
