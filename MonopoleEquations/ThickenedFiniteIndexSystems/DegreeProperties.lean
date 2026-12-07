import MonopoleEquations.ThickenedFiniteIndexSystems.EquivariantPerturbation
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
open ParametrizedGaugeSystem

def SmoothBumpFunctionProperties : Prop := (∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X], HasSmoothBumpFunction X) ∧
  ∀ (X X' : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup X'] [NormedSpace ℝ X'],
    (HasSmoothBumpFunction X → HasSmoothBumpFunction X' → HasSmoothBumpFunction (X × X')) ∧ ((X ≃L[ℝ] X') → HasSmoothBumpFunction X → HasSmoothBumpFunction X')

def OperationsPreserveAdmissibility : Prop := ∀ (X Y L L' G : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]
  (𝒢 : ParametrizedGaugeSystem X Y L L' G), 𝒢.IsAdmissible → 𝒢.IsWeaklyAdmissible ∧
  (∀ O, 𝒢.IsOpenInvariant O → (𝒢.restrictDomain O).IsAdmissible ∧ (𝒢.AdmitsCutoffPerturbation → (𝒢.restrictDomain O).AdmitsCutoffPerturbation) ∧
    ∀ (r : ℕ) R, 𝒢.InvariantOrientation r R → (𝒢.restrictDomain O).InvariantOrientation r R) ∧
  (∀ O σ, 𝒢.IsOpenInvariant O → O ⊆ 𝒢.domain → 𝒢.IsEquivariantPerturbation O σ →
    (𝒢.withFieldEquation (fun t x => 𝒢.fieldEquation t x + σ t x) O).IsAdmissible ∧ (𝒢.AdmitsCutoffPerturbation → (𝒢.withFieldEquation (fun t x => 𝒢.fieldEquation t x + σ t x) O).AdmitsCutoffPerturbation) ∧
    ∀ (r : ℕ) R, 𝒢.InvariantOrientation r R → (𝒢.withFieldEquation (fun t x => 𝒢.fieldEquation t x + σ t x) O).InvariantOrientation r R) ∧
  (∀ β : ℝ → ℝ, ContDiff ℝ ∞ β → (𝒢.reparametrize β).IsAdmissible ∧ (𝒢.AdmitsCutoffPerturbation → (𝒢.reparametrize β).AdmitsCutoffPerturbation) ∧
    (∀ (r : ℕ) R, 𝒢.InvariantOrientation r R → (𝒢.reparametrize β).InvariantOrientation r fun s => R (β s)) ∧
    (Function.Surjective β → ∀ g, (𝒢.reparametrize β).ActsTrivially g ↔ 𝒢.ActsTrivially g)) ∧
  (∀ (t : ℝ) (σ : X → Y) (O : Set X), IsOpen O → (∀ x g, x ∈ O → 𝒢.action t g x ∈ O) →
    (∀ x ∈ O, (t, x) ∈ 𝒢.domain) → ContDiffOn ℝ ∞ σ O → (∀ x g, x ∈ O → σ (𝒢.action t g x) = 𝒢.equationAction g (σ x)) →
    (∀ x ∈ O, IsFiniteRankLimit (fderiv ℝ σ x)) → (𝒢.linearPerturbationAt t σ O).IsAdmissible ∧ (𝒢.AdmitsCutoffPerturbation → (𝒢.linearPerturbationAt t σ O).AdmitsCutoffPerturbation) ∧
    (∀ (r : ℕ) R, 𝒢.InvariantOrientation r R → (𝒢.linearPerturbationAt t σ O).InvariantOrientation r fun _ => R t) ∧
    (O.Nonempty → ∀ g, (𝒢.linearPerturbationAt t σ O).ActsTrivially g ↔ 𝒢.ActsTrivially g))

def TrivialThickeningPreservesAdmissibility : Prop := ∀ (X Y L L' G : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]
  (𝒢 : ParametrizedGaugeSystem X Y L L' G), ∀ (N : ℕ) (σ : Fin N → ℝ → X → Y) (O : Set (ℝ × X)) (ε : ℝ),
  𝒢.IsOpenInvariant O → O ⊆ 𝒢.domain → (∀ i, 𝒢.IsEquivariantPerturbation O (σ i)) → (𝒢.IsWeaklyAdmissible → (𝒢.trivialThickening σ O ε).IsWeaklyAdmissible) ∧ (𝒢.IsAdmissible →
  (𝒢.trivialThickening σ O ε).IsAdmissible ∧
  (∀ t x l, (t, x, l) ∈ (𝒢.trivialThickening σ O ε).domain → index ((𝒢.trivialThickening σ O ε).deformationOperator t (x, l)) = index (𝒢.deformationOperator t x) + N) ∧
  ∀ R, 𝒢.InvariantOrientation 0 R → (𝒢.trivialThickening σ O ε).InvariantOrientation N (trivialThickeningOrientation R N) ∧
    ∀ t x (v : RealCoordinateSpace N →L[ℝ] X × RealCoordinateSpace N), (t, x, (0 : RealCoordinateSpace N)) ∈ (𝒢.trivialThickening σ O ε).zeroSet → Function.Surjective (𝒢.linearizedEquation t x) →
      (𝒢.trivialThickening σ O ε).IsKernelBasisModOrbit t (x, 0) v → (ContinuousLinearMap.snd ℝ X (RealCoordinateSpace N) ∘L v).det ≠ 0 ∧
      (𝒢.trivialThickening σ O ε).orientationSign (trivialThickeningOrientation R N) t (x, 0) v *
        (if 0 < (ContinuousLinearMap.snd ℝ X (RealCoordinateSpace N) ∘L v).det then 1 else -1) =
        relativeSign (R t) ((𝒢.deformationOperator t x).prod 0))

def LocallyProperModGauge : Prop := ∀ (X Y L L' G : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]
  (𝒢 : ParametrizedGaugeSystem X Y L L' G), 𝒢.IsWeaklyAdmissible → ∀ z₀ ∈ 𝒢.domain, ∀ N₀ ∈ 𝓝 z₀, ∃ (N C : Set (ℝ × X)) (K : ℝ), IsOpen N ∧
  z₀ ∈ N ∧ N ⊆ N₀ ∩ 𝒢.domain ∧ IsClosed C ∧ C ⊆ N₀ ∩ 𝒢.domain ∧
  (∀ z ∈ N, ∃ g, (z.1, 𝒢.action z.1 g z.2) ∈ C ∧ ‖(𝒢.equationAction g : Y →L[ℝ] Y)‖ ≤ K) ∧
  (∃ ρ > 0, ∀ z ∈ Metric.closedBall z₀ ρ, 𝒢.gaugeFixing z₀.1 z₀.2 (z.2 - z₀.2) = 0 → z ∈ C) ∧
  ∀ (z : ℕ → ℝ × X) (y : Y), (∀ n, z n ∈ C) → Tendsto (fun n => 𝒢.fieldEquation (z n).1 (z n).2) atTop (𝓝 y) →
    ∃ (φ : ℕ → ℕ) (z' : ℝ × X), StrictMono φ ∧ Tendsto (z ∘ φ) atTop (𝓝 z')

def OrbitZeroSetCompactIffCompactLift : Prop := ∀ (X Y L L' G : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]
  (𝒢 : ParametrizedGaugeSystem X Y L L' G), 𝒢.IsWeaklyAdmissible → ∀ S : Set ℝ, IsCompact S → (IsCompact (𝒢.orbitZeroSetOn S) ↔
  ∃ K : Set (ℝ × X), IsCompact K ∧ K ⊆ 𝒢.zeroSetOn S ∧ ∀ z ∈ 𝒢.zeroSetOn S, ∃ g, (z.1, 𝒢.action z.1 g z.2) ∈ K) ∧
  (SecondCountableTopology X → ((∀ z : ℕ → ℝ × X, (∀ n, z n ∈ 𝒢.zeroSetOn S) → ∃ (φ : ℕ → ℕ) (g : ℕ → G), ∃ z' ∈ 𝒢.zeroSetOn S, StrictMono φ ∧
    Tendsto (fun n => ((z (φ n)).1, 𝒢.action (z (φ n)).1 (g n) (z (φ n)).2)) atTop (𝓝 z')) ↔
    IsCompact (𝒢.orbitZeroSetOn S)))

def ExistsEquivariantCutoffPerturbation : Prop := ∀ (X Y L L' G : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]
  (𝒢 : ParametrizedGaugeSystem X Y L L' G), 𝒢.IsAdmissible → 𝒢.AdmitsCutoffPerturbation → ∀ z₀ ∈ 𝒢.zeroSet, ∀ N₀ ∈ 𝓝 z₀, ∀ y : Y,
  ∃ (σ : ℝ → X → Y) (O : Set (ℝ × X)), 𝒢.IsOpenInvariant O ∧ O ⊆ 𝒢.domain ∧ 𝒢.zeroSet ⊆ O ∧ 𝒢.IsEquivariantPerturbation O σ ∧ σ z₀.1 z₀.2 = y ∧
    ∀ z ∈ O, σ z.1 z.2 ≠ 0 → ∃ g, (z.1, 𝒢.action z.1 g z.2) ∈ N₀

def TrivialThickeningZeroSetCompactModGauge : Prop := ∀ (X Y L L' G : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]
  (𝒢 : ParametrizedGaugeSystem X Y L L' G), 𝒢.IsWeaklyAdmissible → ∀ (S : Set ℝ) (N : ℕ) (σ : Fin N → ℝ → X → Y) (O₀ : Set (ℝ × X)),
  IsCompact S → IsCompact (𝒢.orbitZeroSetOn S) → 𝒢.IsOpenInvariant O₀ → O₀ ⊆ 𝒢.domain → 𝒢.zeroSetOn S ⊆ O₀ → (∀ i, 𝒢.IsEquivariantPerturbation O₀ (σ i)) →
  ∃ (O : Set (ℝ × X)) (ε : ℝ), 0 < ε ∧ 𝒢.IsOpenInvariant O ∧ O ⊆ O₀ ∧ 𝒢.zeroSetOn S ⊆ O ∧ ∀ ε' < ε,
    ∃ K : Set (ℝ × X × RealCoordinateSpace N), IsCompact K ∧ K ⊆ {z ∈ (𝒢.trivialThickening σ O ε).zeroSetOn S | ‖z.2.2‖ ≤ ε'} ∧
      ∀ z ∈ (𝒢.trivialThickening σ O ε).zeroSetOn S, ‖z.2.2‖ ≤ ε' → ∃ g, (z.1, 𝒢.action z.1 g z.2.1, z.2.2) ∈ K

def ExistsTransverseTrivialThickening : Prop := ∀ (X Y L L' G : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]
  (𝒢 : ParametrizedGaugeSystem X Y L L' G), 𝒢.IsAdmissible → 𝒢.AdmitsCutoffPerturbation → ∀ (S : Set ℝ) (W : ℝ × X → Set (ℝ × X)), IsCompact S →
  IsCompact (𝒢.orbitZeroSetOn S) → (∀ z, W z ∈ 𝓝 z) →
  ∃ (N : ℕ) (σ : Fin N → ℝ → X → Y) (O : Set (ℝ × X)) (ε : ℝ), 0 < N ∧ 0 < ε ∧ 𝒢.IsOpenInvariant O ∧ O ⊆ 𝒢.domain ∧
    𝒢.zeroSetOn S ⊆ O ∧ (∀ i, 𝒢.IsEquivariantPerturbation O (σ i)) ∧
    (∀ i, ∀ z ∈ O, σ i z.1 z.2 ≠ 0 → ∃ z₀ ∈ 𝒢.zeroSetOn S, ∃ g, (z.1, 𝒢.action z.1 g z.2) ∈ W z₀) ∧
    (∀ z ∈ (𝒢.trivialThickening σ O ε).domain, Function.Surjective ((𝒢.trivialThickening σ O ε).linearizedEquation z.1 z.2)) ∧ ∀ ε' < ε,
    ∃ K : Set (ℝ × X × RealCoordinateSpace N), IsCompact K ∧ K ⊆ {z ∈ (𝒢.trivialThickening σ O ε).zeroSetOn S | ‖z.2.2‖ ≤ ε'} ∧
      ∀ z ∈ (𝒢.trivialThickening σ O ε).zeroSetOn S, ‖z.2.2‖ ≤ ε' → ∃ g, (z.1, 𝒢.action z.1 g z.2.1, z.2.2) ∈ K

def OrbitZeroSetIsFibredBundleSection : Prop := ∀ (X Y L L' G : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]
  (𝒢 : ParametrizedGaugeSystem X Y L L' G), 𝒢.IsAdmissible → ∀ (r : ℕ) (R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace r) (s : ℝ × X → StandardInnerSpace r),
  0 < r → 𝒢.InvariantOrientation r R → (∀ z ∈ 𝒢.zeroSet, Function.Surjective (𝒢.linearizedEquation z.1 z.2)) → ContDiffOn ℝ ∞ s 𝒢.domain →
  (∀ t x g, (t, x) ∈ 𝒢.domain → s (t, 𝒢.action t g x) = s (t, x)) →
  T2Space 𝒢.orbitZeroSet ∧ ∃ K : FibredBundleSection r 𝒢.orbitZeroSet, (∀ i j y, K.transition i j y = 1) ∧ ∀ (z : ℝ × X) (hz : z ∈ 𝒢.zeroSet),
    K.time ⟨𝒢.toOrbitSpace z, z, hz, rfl⟩ = z.1 ∧ (∀ i, K.localSection i ⟨𝒢.toOrbitSpace z, z, hz, rfl⟩ = s z) ∧
    ∃ v : RealCoordinateSpace r →L[ℝ] X, 𝒢.IsKernelBasisModOrbit z.1 z.2 v ∧ 𝒢.orientationSign R z.1 z.2 v = 1 ∧
      K.sliceDetFDeriv (K.chartIndexAt ⟨𝒢.toOrbitSpace z, z, hz, rfl⟩) ⟨𝒢.toOrbitSpace z, z, hz, rfl⟩ =
        (fderiv ℝ (fun x => s (z.1, x)) z.2 ∘L v).det

def SignedZeroCountCobordismInvariant : Prop := ∀ (X Y L L' G : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]
  (𝒢 : ParametrizedGaugeSystem X Y L L' G), ∀ (R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0), ParametrizedGaugeSystem.IsOrientedIndexZero 𝒢 R →
  IsCompact (𝒢.orbitZeroSetOn (Icc 0 1)) → 𝒢.IsRegularAt 0 → 𝒢.IsRegularAt 1 → 𝒢.signedZeroCount R 0 = 𝒢.signedZeroCount R 1

def SignedZeroCountEqSumSigns : Prop := ∀ (X Y L L' G : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]
  (𝒢 : ParametrizedGaugeSystem X Y L L' G), ∀ (R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0), ParametrizedGaugeSystem.IsOrientedIndexZero 𝒢 R → ∀ t,
  (∀ x g, (t, x) ∈ 𝒢.zeroSet → Function.Surjective (𝒢.linearizedEquation t x) → ((𝒢.deformationOperator t x).prod (0 : X →L[ℝ] RealCoordinateSpace 0)).IsInvertible ∧
    relativeSign (R t) ((𝒢.deformationOperator t (𝒢.action t g x)).prod 0) = relativeSign (R t) ((𝒢.deformationOperator t x).prod 0)) ∧
  ∀ (n : ℕ) (x : Fin n → X), (∀ i, (t, x i) ∈ 𝒢.zeroSet ∧ Function.Surjective (𝒢.linearizedEquation t (x i))) →
    (∀ i j g, x j = 𝒢.action t g (x i) → i = j) → (∀ y, (t, y) ∈ 𝒢.zeroSet → ∃ i g, y = 𝒢.action t g (x i)) →
    𝒢.IsRegularAt t ∧ 𝒢.signedZeroCount R t = ∑ i, relativeSign (R t) ((𝒢.deformationOperator t (x i)).prod 0)

def SameGermAlongZerosInvariance : Prop := ∀ (X Y L L' G : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]
  (𝒢 : ParametrizedGaugeSystem X Y L L' G), 𝒢.IsAdmissible → ∀ (R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0) (t : ℝ), 𝒢.HasSameGermAlongZeros R t 𝒢 R t ∧
  (∀ O, 𝒢.IsOpenInvariant O → 𝒢.zeroSetOn {t} ⊆ O → 𝒢.HasSameGermAlongZeros R t (𝒢.restrictDomain O) R t) ∧
  ∀ (𝒢' : ParametrizedGaugeSystem X Y L L' G) (R' : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0) (t' : ℝ), 𝒢'.IsAdmissible → 𝒢.HasSameGermAlongZeros R t 𝒢' R' t' →
    𝒢'.HasSameGermAlongZeros R' t' 𝒢 R t ∧ (∀ x, (t, x) ∈ 𝒢.zeroSet ↔ (t', x) ∈ 𝒢'.zeroSet) ∧
    (∀ (𝒢'' : ParametrizedGaugeSystem X Y L L' G) R'' t'', 𝒢'.HasSameGermAlongZeros R' t' 𝒢'' R'' t'' → 𝒢.HasSameGermAlongZeros R t 𝒢'' R'' t'') ∧
    (𝒢.IsRegularAt t → 𝒢'.IsRegularAt t' ∧ 𝒢'.signedZeroCount R' t' = 𝒢.signedZeroCount R t) ∧
    (IsCompact (𝒢.orbitZeroSetOn {t}) → IsCompact (𝒢'.orbitZeroSetOn {t'})) ∧ ∀ n, 𝒢.HasDegree R t n → 𝒢'.HasDegree R' t' n

def CobordismConcatenation : Prop := ∀ (X Y L L' G : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]
  (𝒢 : ParametrizedGaugeSystem X Y L L' G), ∀ (R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0), ParametrizedGaugeSystem.IsOrientedIndexZero 𝒢 R →
  ∀ (𝒢₂ : ParametrizedGaugeSystem X Y L L' G) (R₂ : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0), 𝒢₂.IsOrientedIndexZero R₂ →
  𝒢.HasSameGermAlongZeros R 1 𝒢₂ R₂ 0 → IsCompact (𝒢.orbitZeroSetOn (Icc 0 1)) → IsCompact (𝒢₂.orbitZeroSetOn (Icc 0 1)) →
  ∃ (𝒢₃ : ParametrizedGaugeSystem X Y L L' G) (R₃ : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0), 𝒢₃.IsOrientedIndexZero R₃ ∧ 𝒢.HasSameGermAlongZeros R 0 𝒢₃ R₃ 0 ∧
    𝒢₂.HasSameGermAlongZeros R₂ 1 𝒢₃ R₃ 1 ∧ IsCompact (𝒢₃.orbitZeroSetOn (Icc 0 1))

def AffineReparametrizationCompact : Prop := ∀ (X Y L L' G : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]
  (𝒢 : ParametrizedGaugeSystem X Y L L' G), ∀ (R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0), ParametrizedGaugeSystem.IsOrientedIndexZero 𝒢 R →
  ∀ a b : ℝ, a ≠ b → IsCompact (𝒢.orbitZeroSetOn (uIcc a b)) →
  (𝒢.reparametrize fun s => a + s * (b - a)).IsOrientedIndexZero (fun s => R (a + s * (b - a))) ∧
  IsCompact ((𝒢.reparametrize fun s => a + s * (b - a)).orbitZeroSetOn (Icc 0 1)) ∧
  ∀ s, 𝒢.HasSameGermAlongZeros R (a + s * (b - a)) (𝒢.reparametrize fun s => a + s * (b - a)) (fun s => R (a + s * (b - a))) s

def ExistsRegularLinearPerturbation : Prop := ∀ (X Y L L' G : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]
  (𝒢 : ParametrizedGaugeSystem X Y L L' G), ∀ (R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0), ParametrizedGaugeSystem.IsOrientedIndexZero 𝒢 R →
  ∀ t, IsCompact (𝒢.orbitZeroSetOn {t}) → ∃ (σ : X → Y) (O : Set X), IsOpen O ∧
  (∀ x g, x ∈ O → 𝒢.action t g x ∈ O) ∧ (∀ x ∈ O, (t, x) ∈ 𝒢.domain) ∧ (∀ x, (t, x) ∈ 𝒢.zeroSet → x ∈ O) ∧
  ContDiffOn ℝ ∞ σ O ∧ (∀ x g, x ∈ O → σ (𝒢.action t g x) = 𝒢.equationAction g (σ x)) ∧ (∀ x ∈ O, IsFiniteRankLimit (fderiv ℝ σ x)) ∧
  IsCompact ((𝒢.linearPerturbationAt t σ O).orbitZeroSetOn (Icc 0 1)) ∧ (𝒢.linearPerturbationAt t σ O).IsRegularAt 1

def DegreeWellDefined : Prop := ∀ (X Y L L' G : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]
  (𝒢 : ParametrizedGaugeSystem X Y L L' G), ∀ (R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0), ParametrizedGaugeSystem.IsOrientedIndexZero 𝒢 R → ∀ t,
  (𝒢.IsRegularAt t → 𝒢.HasDegree R t (𝒢.signedZeroCount R t)) ∧ (𝒢.zeroSetOn {t} = ∅ → 𝒢.HasDegree R t 0) ∧
  (∀ m n, 𝒢.HasDegree R t m → 𝒢.HasDegree R t n → m = n) ∧
  (IsCompact (𝒢.orbitZeroSetOn {t}) ↔ ∃ n, 𝒢.HasDegree R t n) ∧
  (∀ t' n, IsCompact (𝒢.orbitZeroSetOn (uIcc t t')) → 𝒢.HasDegree R t n → 𝒢.HasDegree R t' n) ∧
  ∀ (σ : X → Y) (O : Set X), IsOpen O → (∀ x g, x ∈ O → 𝒢.action t g x ∈ O) → (∀ x ∈ O, (t, x) ∈ 𝒢.domain) →
    (∀ x, (t, x) ∈ 𝒢.zeroSet → x ∈ O) → ContDiffOn ℝ ∞ σ O →
    (∀ x g, x ∈ O → σ (𝒢.action t g x) = 𝒢.equationAction g (σ x)) → (∀ x ∈ O, IsFiniteRankLimit (fderiv ℝ σ x)) →
    IsCompact ((𝒢.linearPerturbationAt t σ O).orbitZeroSetOn (Icc 0 1)) → (𝒢.linearPerturbationAt t σ O).IsRegularAt 1 →
    𝒢.HasDegree R t ((𝒢.linearPerturbationAt t σ O).signedZeroCount (fun _ => R t) 1)

def DegreeExcisionAdditivity : Prop := ∀ (X Y L L' G : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]
  (𝒢 : ParametrizedGaugeSystem X Y L L' G), ∀ (R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0), ParametrizedGaugeSystem.IsOrientedIndexZero 𝒢 R →
  ∀ t (O₁ O₂ : Set (ℝ × X)) (n₁ n₂ : ℤ), 𝒢.IsOpenInvariant O₁ → 𝒢.IsOpenInvariant O₂ →
  (𝒢.zeroSetOn {t} ⊆ O₁ → (𝒢.HasDegree R t n₁ ↔ (𝒢.restrictDomain O₁).HasDegree R t n₁)) ∧
  (Disjoint O₁ O₂ → 𝒢.zeroSetOn {t} ⊆ O₁ ∪ O₂ → (𝒢.restrictDomain O₁).HasDegree R t n₁ →
    (𝒢.restrictDomain O₂).HasDegree R t n₂ → 𝒢.HasDegree R t (n₁ + n₂))

def DegreeNaturalityUnderIso : Prop := ∀ (X Y L L' G : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]
  (𝒢 : ParametrizedGaugeSystem X Y L L' G), ∀ (R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0), ParametrizedGaugeSystem.IsOrientedIndexZero 𝒢 R →
  ∀ (X₂ : Type) [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂],
  ∀ (Y₂ : Type) [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] [CompleteSpace Y₂],
  ∀ (L₂ : Type) [NormedAddCommGroup L₂] [NormedSpace ℝ L₂] [CompleteSpace L₂],
  ∀ (L₂' : Type) [NormedAddCommGroup L₂'] [NormedSpace ℝ L₂'] [CompleteSpace L₂'],
  ∀ (G₂ : Type) [Group G₂]
  (𝒢₂ : ParametrizedGaugeSystem X₂ Y₂ L₂ L₂' G₂) (R₂ : ℝ → X₂ →L[ℝ] (Y₂ × L₂') × RealCoordinateSpace 0), 𝒢₂.IsOrientedIndexZero R₂ →
  ∀ (t t₂ : ℝ) (a : X ≃L[ℝ] X₂) (x₀ : X₂) (b : Y ≃L[ℝ] Y₂) (c : L' ≃L[ℝ] L₂') (n : ℤ),
  𝒢.IsAffineIsoAt t 𝒢₂ t₂ a x₀ b c → 𝒢.HasDegree R t n → 𝒢₂.HasDegree R₂ t₂
    (relativeSign (R₂ t₂) (conjugate a ((b.prodCongr c).prodCongr (.refl ℝ (RealCoordinateSpace 0))) (R t)) * n)

end MonopoleEquations
