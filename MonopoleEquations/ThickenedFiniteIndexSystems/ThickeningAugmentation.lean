import MonopoleEquations.ThickenedFiniteIndexSystems.ThickeningCompletionProperties
import MonopoleEquations.ThickenedFiniteIndexSystems.DegreeProperties
open scoped Topology ContDiff RealInnerProductSpace
open Filter Set
noncomputable section
namespace MonopoleEquations
section
variable {X Y L L' G Λ H : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup L'] [NormedSpace ℝ L']
  [Group G] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup H] [NormedSpace ℝ H] {q : ℕ}
def ParametrizedGaugeSystem.perturbAndAugment (𝒢 : ParametrizedGaugeSystem X Y L L' G) (σ : ℝ → X → Y) (κ : ℝ → X → RealCoordinateSpace q) (O : Set (ℝ × X)) :
    ParametrizedGaugeSystem X (Y × RealCoordinateSpace q) L L' G where
  action := 𝒢.action
  configurationAction := 𝒢.configurationAction
  equationAction := prodRepresentation 𝒢.equationAction 1
  gaugeFixingAction := 𝒢.gaugeFixingAction
  expMap := 𝒢.expMap
  fieldEquation t x := (𝒢.fieldEquation t x + σ t x, κ t x)
  gaugeFixing := 𝒢.gaugeFixing
  domain := 𝒢.domain ∩ O
def augmentedLinearMap (R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace q) (t : ℝ) : X →L[ℝ] ((Y × RealCoordinateSpace q) × L') × RealCoordinateSpace 0 :=
  (((ContinuousLinearMap.fst ℝ Y L' ∘L ContinuousLinearMap.fst ℝ _ _ ∘L R t).prod
    (ContinuousLinearMap.snd ℝ _ _ ∘L R t)).prod
    (ContinuousLinearMap.snd ℝ Y L' ∘L ContinuousLinearMap.fst ℝ _ _ ∘L R t)).prod 0
def EquivariantKernelBundle.augment (T : EquivariantKernelBundle X Y G Λ H) (E : Λ →L[ℝ] RealCoordinateSpace q) : EquivariantKernelBundle X (Y × RealCoordinateSpace q) G Λ H :=
  ⟨T.extensionAction, T.targetAction, T.kernelOperator, fun t x => (T.perturbation t x).prod E, T.innerProduct, T.domain, T.radius⟩
end
namespace InnerProductScale
variable {S A : Type} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup A] [NormedSpace ℝ A]
def IsSmoothExtensionInto (σ : InnerProductScale S) (m : ℕ) (κ : ℝ → S → A) (f : ℝ → σ.CompletedLevel m → A) : Prop :=
  (ContDiff ℝ ∞ fun z : ℝ × σ.CompletedLevel m => f z.1 z.2) ∧ ∀ t u, f t (σ.toCompletedLevel m u) = κ t u
def HasSmoothExtensionsInto (σ : InnerProductScale S) (κ : ℝ → S → A) : Prop := ∀ m, 8 ≤ m → ∃ f, IsSmoothExtensionInto σ m κ f
open Classical in
def smoothExtensionInto (σ : InnerProductScale S) (m : ℕ) (κ : ℝ → S → A) : ℝ → σ.CompletedLevel m → A :=
  if h : ∃ f, IsSmoothExtensionInto σ m κ f then h.choose else 0
end InnerProductScale
namespace ThickeningData
variable {SX SY SL SA ST SSect SP : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST]
  [AddCommGroup SSect] [Module ℝ SSect] [AddCommGroup SP] [Module ℝ SP] {N q : ℕ}
  (Θ : ThickeningData SX SY SA SSect SP N) (𝒮 : ScaledGaugeSystem SX SY SL SA ST)
structure IsAdmissibleAugmentation (𝒮 : ScaledGaugeSystem SX SY SL SA ST) (σ : ℝ → SX → SY) (κ : ℝ → SX → RealCoordinateSpace q) : Prop where
  perturbation_extendsSmoothly : 𝒮.configScale.ExtendsSmoothly 𝒮.equationScale σ
  constraint_extendsSmoothly : 𝒮.configScale.HasSmoothExtensionsInto κ
  perturbation_equivariant_constraint_invariant : ∀ t, ∀ g ∈ 𝒮.gaugeGroup, ∀ u, σ t (𝒮.gaugeAction t g u) = 𝒮.equationRep g (σ t u) ∧ κ t (𝒮.gaugeAction t g u) = κ t u
def completedPerturbation (𝒮 : ScaledGaugeSystem SX SY SL SA ST) (k : ℕ) (σ : ℝ → SX → SY) (t : ℝ) (x : 𝒮.configScale.CompletedLevel (k + 1)) : 𝒮.equationScale.CompletedLevel k :=
  𝒮.equationScale.inclusion (k + 1) k (𝒮.configScale.smoothExtension 𝒮.equationScale (k + 1) σ t x)
def constraintProjection (k : ℕ) (ix : Fin q → Fin N) : Θ.ExtendedLevel k →L[ℝ] RealCoordinateSpace q :=
  coordinateProjection ix ∘L ContinuousLinearMap.snd ℝ _ _ ∘L ContinuousLinearMap.snd ℝ _ _
where coordinateProjection (ix : Fin q → Fin N) : RealCoordinateSpace N →L[ℝ] RealCoordinateSpace q :=
  (EuclideanSpace.equiv (Fin q) ℝ).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun j => EuclideanSpace.proj (ix j)
def IsExtendedZero (σ : ℝ → SX → SY) (κ : ℝ → SX → RealCoordinateSpace q) (ix : Fin q → Fin N) (t : ℝ) (u : SX)
    (ξ : SSect × RealCoordinateSpace N × RealCoordinateSpace N) : Prop :=
  𝒮.equation t u + σ t u = Θ.perturbation t u ξ ∧ Θ.kernelOperator t u ξ = 0 ∧ ∀ j, κ t u j = ξ.2.2 (ix j)
def IsExtendedTransverse (σ : ℝ → SX → SY) (κ : ℝ → SX → RealCoordinateSpace q) (ix : Fin q → Fin N) (t : ℝ) (u : SX)
    (ξ : SSect × RealCoordinateSpace N × RealCoordinateSpace N) : Prop := ∀ (y : SY) (h : SP) (c : RealCoordinateSpace q),
  ∃ (v : SX) (η : SSect × RealCoordinateSpace N × RealCoordinateSpace N) (y' : SY) (h' : SP) (c' : RealCoordinateSpace q),
    𝒮.equationScale.HasDirectionalDerivAtLevelZero (fun w => Θ.perturbation t w ξ - σ t w) u v y' ∧ Θ.targetScale.HasDirectionalDerivAtLevelZero (fun w => Θ.kernelOperator t w ξ) u v h' ∧
    HasDerivAt (fun s : ℝ => κ t (u + s • v)) c' 0 ∧
    𝒮.linearizedEquation t u v - y' - Θ.perturbation t u η = y ∧ h' + Θ.kernelOperator t u η = h ∧ ∀ j, c' j - η.2.2 (ix j) = c j
end ThickeningData
open ThickeningData

def ConstraintExtensionIsAdmissible : Prop := ∀ (X Y L L' G : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]
  (𝒢 : ParametrizedGaugeSystem X Y L L' G), 𝒢.IsAdmissible → ∀ (q : ℕ) (σ : ℝ → X → Y) (κ : ℝ → X → RealCoordinateSpace q) (O : Set (ℝ × X)),
  𝒢.IsOpenInvariant O → 𝒢.IsEquivariantPerturbation (𝒢.domain ∩ O) σ → ContDiffOn ℝ ∞ (fun z : ℝ × X => κ z.1 z.2) (𝒢.domain ∩ O) →
  (∀ t x g, (t, x) ∈ 𝒢.domain ∩ O → κ t (𝒢.action t g x) = κ t x) →
  (𝒢.perturbAndAugment σ κ O).IsAdmissible ∧ (𝒢.AdmitsCutoffPerturbation → (𝒢.perturbAndAugment σ κ O).AdmitsCutoffPerturbation) ∧ (∀ R, 𝒢.InvariantOrientation q R → (𝒢.perturbAndAugment σ κ O).InvariantOrientation 0 (augmentedLinearMap R)) ∧
  (∀ z ∈ 𝒢.domain ∩ O, index ((𝒢.perturbAndAugment σ κ O).deformationOperator z.1 z.2) = index (𝒢.deformationOperator z.1 z.2) - q) ∧
  ∀ (Λ H : Type) [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ] [NormedAddCommGroup H]
    [NormedSpace ℝ H] [CompleteSpace H] (T : EquivariantKernelBundle X Y G Λ H) (r : ℕ) (E : Λ →L[ℝ] RealCoordinateSpace q), T.IsSmoothEquivariantSurjectiveFiniteKernel 𝒢 r →
    T.domain ⊆ O → (∀ g ξ, E (T.extensionAction g ξ) = E ξ) → (T.augment E).IsSmoothEquivariantSurjectiveFiniteKernel (𝒢.perturbAndAugment σ κ O) r
def SmoothExtensionClosedUnderOperations : Prop := ∀ (SX : Type) [AddCommGroup SX] [Module ℝ SX] (σX : InnerProductScale SX),
  ∀ (S : Type) [AddCommGroup S] [Module ℝ S] (σ : InnerProductScale S), ∀ (A A' : Type) [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup A'] [NormedSpace ℝ A'],
  (∀ κ : ℝ → SX → A, σX.HasSmoothExtensionsInto κ → (∀ m, 8 ≤ m → σX.IsSmoothExtensionInto m κ (σX.smoothExtensionInto m κ) ∧
      ∀ t y, σX.smoothExtensionInto (m + 1) κ t y = σX.smoothExtensionInto m κ t (σX.inclusion (m + 1) m y)) ∧
    ∀ φ : A → A', ContDiff ℝ ∞ φ → σX.HasSmoothExtensionsInto fun t u => φ (κ t u)) ∧
  (∀ (n : ℕ) (κ : Fin n → ℝ → SX → ℝ), (∀ i, σX.HasSmoothExtensionsInto (κ i)) → σX.HasSmoothExtensionsInto fun t u i => κ i t u) ∧
  (∀ (a : ℝ → SX → ℝ) (F : ℝ → SX → S), σX.HasSmoothExtensionsInto a → σX.ExtendsSmoothly σ F → σX.ExtendsSmoothly σ fun t u => a t u • F t u) ∧
  ∀ F F' : ℝ → SX → S, σX.ExtendsSmoothly σ F → σX.ExtendsSmoothly σ F' → σX.HasSmoothExtensionsInto fun t u => σ.innerForm 0 (F t u) (F' t u)
def CompletedPerturbationIsAdmissible : Prop := ∀ (SX SY SL SA ST : Type) [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY]
  [Module ℝ SY] [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST]
  [Module ℝ ST] (𝒮 : ScaledGaugeSystem SX SY SL SA ST), ScaledGaugeSystem.IsAdmissible 𝒮 → ∀ k : ℕ, 7 ≤ k → ∀ (J : Set ℝ) (G : Type)
  [Group G] (𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) (𝒮.infinitesimalScale.CompletedLevel (k + 2)) (𝒮.infinitesimalScale.CompletedLevel k) G)
  (val : G → 𝒮.algebraScale.CompletedLevel (k + 2)), ScaledGaugeSystem.IsLevelCompletion 𝒮 k J 𝒢 val → ∀ (q : ℕ) (σ : ℝ → SX → SY)
  (κ : ℝ → SX → RealCoordinateSpace q), ThickeningData.IsAdmissibleAugmentation 𝒮 σ κ →
  𝒢.IsEquivariantPerturbation univ (completedPerturbation 𝒮 k σ) ∧
  (ContDiff ℝ ∞ fun z : ℝ × 𝒮.configScale.CompletedLevel (k + 1) => 𝒮.configScale.smoothExtensionInto (k + 1) κ z.1 z.2) ∧
  (∀ t x g, 𝒮.configScale.smoothExtensionInto (k + 1) κ t (𝒢.action t g x) = 𝒮.configScale.smoothExtensionInto (k + 1) κ t x) ∧
  (∀ t u, 𝒢.fieldEquation t (𝒮.configScale.toCompletedLevel (k + 1) u) + completedPerturbation 𝒮 k σ t (𝒮.configScale.toCompletedLevel (k + 1) u) = 𝒮.equationScale.toCompletedLevel k (𝒮.equation t u + σ t u)) ∧
  ∀ t x, (t, x) ∈ 𝒢.domain → 𝒢.fieldEquation t x + completedPerturbation 𝒮 k σ t x = 0 → ∃ γ u, 𝒢.action t γ x = 𝒮.configScale.toCompletedLevel (k + 1) u
def ExtendedThickeningZerosTransverse : Prop := ∀ (SX SY SL SA ST : Type) [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY]
  [Module ℝ SY] [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST]
  [Module ℝ ST] (𝒮 : ScaledGaugeSystem SX SY SL SA ST), ScaledGaugeSystem.IsAdmissible 𝒮 → ∀ k : ℕ, 7 ≤ k → ∀ (J : Set ℝ) (G : Type)
  [Group G] (𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) (𝒮.infinitesimalScale.CompletedLevel (k + 2)) (𝒮.infinitesimalScale.CompletedLevel k) G)
  (val : G → 𝒮.algebraScale.CompletedLevel (k + 2)), ScaledGaugeSystem.IsLevelCompletion 𝒮 k J 𝒢 val → ∀ (q : ℕ) (σ : ℝ → SX → SY)
  (κ : ℝ → SX → RealCoordinateSpace q), ThickeningData.IsAdmissibleAugmentation 𝒮 σ κ →
  ∀ (SSect SP : Type) [AddCommGroup SSect] [Module ℝ SSect] [AddCommGroup SP] [Module ℝ SP] (N : ℕ)
  (Θ : ThickeningData SX SY SA SSect SP N), ThickeningData.IsAdmissible Θ 𝒮 → ∀ (O₀ O₁ : Set (ℝ × 𝒮.configScale.CompletedLevel (k + 1))) (ε : ℝ) (r : ℕ)
  (T : EquivariantKernelBundle (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) G (Θ.ExtendedLevel k) (Θ.targetScale.CompletedLevel k)), ThickeningData.IsCompletion Θ 𝒮 k 𝒢 val O₀ ε r T →
  ∀ ix : Fin q → Fin N, ∀ t (u : SX) ξ,
  ((T.augment (Θ.constraintProjection k ix)).fieldEquation (𝒢.perturbAndAugment (completedPerturbation 𝒮 k σ) (𝒮.configScale.smoothExtensionInto (k + 1) κ) O₁) t (𝒮.configScale.toCompletedLevel (k + 1) u, Θ.toExtendedLevel k ξ) = 0 ↔
    Θ.IsExtendedZero 𝒮 σ κ ix t u ξ) ∧
  ((t, 𝒮.configScale.toCompletedLevel (k + 1) u) ∈ 𝒢.domain → Θ.IsExtendedTransverse 𝒮 σ κ ix t u ξ → Function.Surjective
    (fderiv ℝ ((T.augment (Θ.constraintProjection k ix)).fieldEquation (𝒢.perturbAndAugment (completedPerturbation 𝒮 k σ) (𝒮.configScale.smoothExtensionInto (k + 1) κ) O₁) t)
      (𝒮.configScale.toCompletedLevel (k + 1) u, Θ.toExtendedLevel k ξ)))
def ExtendedThickeningZerosSmooth : Prop := ∀ (SX SY SL SA ST : Type) [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY]
  [Module ℝ SY] [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST]
  [Module ℝ ST] (𝒮 : ScaledGaugeSystem SX SY SL SA ST), ScaledGaugeSystem.IsAdmissible 𝒮 → ∀ k : ℕ, 7 ≤ k → ∀ (J : Set ℝ) (G : Type)
  [Group G] (𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) (𝒮.infinitesimalScale.CompletedLevel (k + 2)) (𝒮.infinitesimalScale.CompletedLevel k) G)
  (val : G → 𝒮.algebraScale.CompletedLevel (k + 2)), ScaledGaugeSystem.IsLevelCompletion 𝒮 k J 𝒢 val → ∀ (q : ℕ) (σ : ℝ → SX → SY)
  (κ : ℝ → SX → RealCoordinateSpace q), ThickeningData.IsAdmissibleAugmentation 𝒮 σ κ →
  ∀ (SSect SP : Type) [AddCommGroup SSect] [Module ℝ SSect] [AddCommGroup SP] [Module ℝ SP] (N : ℕ)
  (Θ : ThickeningData SX SY SA SSect SP N), ThickeningData.IsAdmissible Θ 𝒮 → ∀ (O₀ O₁ : Set (ℝ × 𝒮.configScale.CompletedLevel (k + 1))) (ε : ℝ) (r : ℕ)
  (T : EquivariantKernelBundle (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) G (Θ.ExtendedLevel k) (Θ.targetScale.CompletedLevel k)), ThickeningData.IsCompletion Θ 𝒮 k 𝒢 val O₀ ε r T →
  ∀ ix : Fin q → Fin N, ∀ t x ζ,
  (T.augment (Θ.constraintProjection k ix)).fieldEquation (𝒢.perturbAndAugment (completedPerturbation 𝒮 k σ) (𝒮.configScale.smoothExtensionInto (k + 1) κ) O₁) t (x, ζ) = 0 →
  (∀ c : SX, 𝒢.gaugeFixing t (𝒮.configScale.toCompletedLevel (k + 1) c) (x - 𝒮.configScale.toCompletedLevel (k + 1) c) = 0 →
    ∃ u ξ, 𝒮.configScale.toCompletedLevel (k + 1) u = x ∧ Θ.toExtendedLevel k ξ = ζ) ∧
  ((t, x) ∈ 𝒢.domain → ∃ γ u ξ, 𝒢.action t γ x = 𝒮.configScale.toCompletedLevel (k + 1) u ∧ T.extensionAction γ ζ = Θ.toExtendedLevel k ξ)
def ExtendedZerosConvergeSmoothly : Prop := ∀ (SX SY SL SA ST : Type) [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY]
  [Module ℝ SY] [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST]
  [Module ℝ ST] (𝒮 : ScaledGaugeSystem SX SY SL SA ST), ScaledGaugeSystem.IsAdmissible 𝒮 → ∀ k : ℕ, 7 ≤ k → ∀ (J : Set ℝ) (G : Type)
  [Group G] (𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) (𝒮.infinitesimalScale.CompletedLevel (k + 2)) (𝒮.infinitesimalScale.CompletedLevel k) G)
  (val : G → 𝒮.algebraScale.CompletedLevel (k + 2)), ScaledGaugeSystem.IsLevelCompletion 𝒮 k J 𝒢 val → ∀ (q : ℕ) (σ : ℝ → SX → SY)
  (κ : ℝ → SX → RealCoordinateSpace q), ThickeningData.IsAdmissibleAugmentation 𝒮 σ κ →
  ∀ (SSect SP : Type) [AddCommGroup SSect] [Module ℝ SSect] [AddCommGroup SP] [Module ℝ SP] (N : ℕ)
  (Θ : ThickeningData SX SY SA SSect SP N), ThickeningData.IsAdmissible Θ 𝒮 → ∀ (O₀ O₁ : Set (ℝ × 𝒮.configScale.CompletedLevel (k + 1))) (ε : ℝ) (r : ℕ)
  (T : EquivariantKernelBundle (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) G (Θ.ExtendedLevel k) (Θ.targetScale.CompletedLevel k)), ThickeningData.IsCompletion Θ 𝒮 k 𝒢 val O₀ ε r T →
  ∀ ix : Fin q → Fin N, ∀ (c : SX) (ι : Type) (l : Filter ι) (t : ι → ℝ) (u : ι → SX)
    (ξ χ : ι → SSect × RealCoordinateSpace N × RealCoordinateSpace N) (t₁ : ℝ) (u₁ : SX) (ξ₁ χ₁ : SSect × RealCoordinateSpace N × RealCoordinateSpace N), Tendsto t l (𝓝 t₁) →
    (∀ᶠ n in l, Θ.IsExtendedZero 𝒮 σ κ ix (t n) (u n) (ξ n) ∧ Θ.kernelOperator (t n) (u n) (χ n) = 0 ∧ 𝒮.sliceOperator (t n) c (u n - c) = 0) →
    Θ.IsExtendedZero 𝒮 σ κ ix t₁ u₁ ξ₁ → Θ.kernelOperator t₁ u₁ χ₁ = 0 → 𝒮.sliceOperator t₁ c (u₁ - c) = 0 →
    Tendsto (fun n => 𝒮.configScale.toCompletedLevel (k + 1) (u n)) l (𝓝 (𝒮.configScale.toCompletedLevel (k + 1) u₁)) →
    Tendsto (fun n => Θ.toExtendedLevel k (ξ n)) l (𝓝 (Θ.toExtendedLevel k ξ₁)) → Tendsto (fun n => Θ.toExtendedLevel k (χ n)) l (𝓝 (Θ.toExtendedLevel k χ₁)) →
    𝒮.configScale.TendstoInAllNorms l u u₁ ∧ Θ.sectionScale.TendstoInAllNorms l (fun n => (ξ n).1) ξ₁.1 ∧ Θ.sectionScale.TendstoInAllNorms l (fun n => (χ n).1) χ₁.1
end MonopoleEquations
