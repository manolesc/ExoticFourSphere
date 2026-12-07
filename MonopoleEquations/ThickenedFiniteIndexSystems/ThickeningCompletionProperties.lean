import MonopoleEquations.ThickenedFiniteIndexSystems.ThickeningData
import MonopoleEquations.ThickenedFiniteIndexSystems.EquivariantPerturbation
open scoped Topology ContDiff RealInnerProductSpace
open Filter Set
noncomputable section
namespace MonopoleEquations

def InnerProductScale.TendstoInAllNorms {S ι : Type} [AddCommGroup S] [Module ℝ S] (σ : InnerProductScale S) (l : Filter ι) (u : ι → S) (v : S) : Prop :=
  ∀ m, Tendsto (fun n => σ.levelNorm m (u n - v)) l (𝓝 0)

def InnerProductScale.HasDirectionalDerivAtLevelZero {S S' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S'] (σ' : InnerProductScale S')
    (F : S → S') (u v : S) (F' : S') : Prop :=
  HasDerivAt (fun s : ℝ => σ'.toCompletedLevel 0 (F (u + s • v))) (σ'.toCompletedLevel 0 F') 0

namespace ThickeningData
variable {SX SY SL SA ST SSect SP : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST]
  [AddCommGroup SSect] [Module ℝ SSect] [AddCommGroup SP] [Module ℝ SP] {N : ℕ}
  (Θ : ThickeningData SX SY SA SSect SP N) (𝒮 : ScaledGaugeSystem SX SY SL SA ST)

def LinearizationSurjective (t : ℝ) (u : SX) (ξ : SSect × RealCoordinateSpace N × RealCoordinateSpace N) : Prop := ∀ (y : SY) (h : SP),
  ∃ (v : SX) (η : SSect × RealCoordinateSpace N × RealCoordinateSpace N) (y' : SY) (h' : SP),
    𝒮.equationScale.HasDirectionalDerivAtLevelZero (fun w => Θ.perturbation t w ξ) u v y' ∧ Θ.targetScale.HasDirectionalDerivAtLevelZero (fun w => Θ.kernelOperator t w ξ) u v h' ∧
    𝒮.linearizedEquation t u v - y' - Θ.perturbation t u η = y ∧ h' + Θ.kernelOperator t u η = h
end ThickeningData

def ThickeningCompletionExists : Prop := ∀ (SX SY SL SA ST : Type) [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY] [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST] (𝒮 : ScaledGaugeSystem SX SY SL SA ST), ScaledGaugeSystem.IsAdmissible 𝒮 → ∀ k : ℕ, 7 ≤ k → ∀ (J : Set ℝ) (G : Type) [Group G] (𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) (𝒮.infinitesimalScale.CompletedLevel (k + 2)) (𝒮.infinitesimalScale.CompletedLevel k) G) (val : G → 𝒮.algebraScale.CompletedLevel (k + 2)), ScaledGaugeSystem.IsLevelCompletion 𝒮 k J 𝒢 val → ∀ (SSect SP : Type) [AddCommGroup SSect] [Module ℝ SSect] [AddCommGroup SP] [Module ℝ SP] (N : ℕ) (Θ : ThickeningData SX SY SA SSect SP N), ThickeningData.IsAdmissible Θ 𝒮 → ∀ (O₀ : Set (ℝ × 𝒮.configScale.CompletedLevel (k + 1))) (ε : ℝ) (r : ℕ),
  ∃ T, Θ.IsCompletion 𝒮 k 𝒢 val O₀ ε r T

def ThickeningCompletionFiniteIndexProperties : Prop := ∀ (SX SY SL SA ST : Type) [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY] [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST] (𝒮 : ScaledGaugeSystem SX SY SL SA ST), ScaledGaugeSystem.IsAdmissible 𝒮 → ∀ k : ℕ, 7 ≤ k → ∀ (J : Set ℝ) (G : Type) [Group G] (𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) (𝒮.infinitesimalScale.CompletedLevel (k + 2)) (𝒮.infinitesimalScale.CompletedLevel k) G) (val : G → 𝒮.algebraScale.CompletedLevel (k + 2)), ScaledGaugeSystem.IsLevelCompletion 𝒮 k J 𝒢 val → ∀ (SSect SP : Type) [AddCommGroup SSect] [Module ℝ SSect] [AddCommGroup SP] [Module ℝ SP] (N : ℕ) (Θ : ThickeningData SX SY SA SSect SP N), ThickeningData.IsAdmissible Θ 𝒮 → ∀ (O₀ : Set (ℝ × 𝒮.configScale.CompletedLevel (k + 1))) (ε : ℝ) (r : ℕ),
  ∀ T : EquivariantKernelBundle (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) G (Θ.ExtendedLevel k) (Θ.targetScale.CompletedLevel k), ThickeningData.IsCompletion Θ 𝒮 k 𝒢 val O₀ ε r T →
  (ContDiff ℝ ∞ fun z : ℝ × 𝒮.configScale.CompletedLevel (k + 1) => T.kernelOperator z.1 z.2) ∧
  (ContDiff ℝ ∞ fun z : ℝ × 𝒮.configScale.CompletedLevel (k + 1) => T.perturbation z.1 z.2) ∧ ContDiff ℝ ∞ T.innerProduct ∧
  (∀ t x, IsFiniteIndex (T.kernelOperator t x) ∧ index (T.kernelOperator t x) = InnerProductScale.algebraicIndex (Θ.operator.baseOperator t) + 2 * N) ∧
  (∀ t x ξ, IsFiniteRankLimit (T.perturbation t x) ∧ IsFiniteRankLimit (fderiv ℝ (fun y => T.perturbation t y ξ) x) ∧ IsFiniteRankLimit (fderiv ℝ (fun y => T.kernelOperator t y ξ) x)) ∧
  ∀ t x g ξ, T.kernelOperator t (𝒢.action t g x) (T.extensionAction g ξ) = T.targetAction g (T.kernelOperator t x ξ) ∧
    T.perturbation t (𝒢.action t g x) (T.extensionAction g ξ) = 𝒢.equationAction g (T.perturbation t x ξ) ∧ ∀ η, T.innerProduct t (T.extensionAction g ξ) (T.extensionAction g η) = T.innerProduct t ξ η

def ThickeningCompletionIsAdmissible : Prop := ∀ (SX SY SL SA ST : Type) [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY] [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST] (𝒮 : ScaledGaugeSystem SX SY SL SA ST), ScaledGaugeSystem.IsAdmissible 𝒮 → ∀ k : ℕ, 7 ≤ k → ∀ (J : Set ℝ) (G : Type) [Group G] (𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) (𝒮.infinitesimalScale.CompletedLevel (k + 2)) (𝒮.infinitesimalScale.CompletedLevel k) G) (val : G → 𝒮.algebraScale.CompletedLevel (k + 2)), ScaledGaugeSystem.IsLevelCompletion 𝒮 k J 𝒢 val → ∀ (SSect SP : Type) [AddCommGroup SSect] [Module ℝ SSect] [AddCommGroup SP] [Module ℝ SP] (N : ℕ) (Θ : ThickeningData SX SY SA SSect SP N), ThickeningData.IsAdmissible Θ 𝒮 → ∀ (O₀ : Set (ℝ × 𝒮.configScale.CompletedLevel (k + 1))) (ε : ℝ) (r : ℕ),
  ∀ T : EquivariantKernelBundle (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) G (Θ.ExtendedLevel k) (Θ.targetScale.CompletedLevel k), ThickeningData.IsCompletion Θ 𝒮 k 𝒢 val O₀ ε r T →
  IsOpen J → 𝒢.IsOpenInvariant O₀ → 0 < ε → T.IsSmoothEquivariantSurjectiveFiniteKernel 𝒢 r

def ThickeningCompletionSmoothValues : Prop := ∀ (SX SY SL SA ST : Type) [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY] [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST] (𝒮 : ScaledGaugeSystem SX SY SL SA ST), ScaledGaugeSystem.IsAdmissible 𝒮 → ∀ k : ℕ, 7 ≤ k → ∀ (J : Set ℝ) (G : Type) [Group G] (𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) (𝒮.infinitesimalScale.CompletedLevel (k + 2)) (𝒮.infinitesimalScale.CompletedLevel k) G) (val : G → 𝒮.algebraScale.CompletedLevel (k + 2)), ScaledGaugeSystem.IsLevelCompletion 𝒮 k J 𝒢 val → ∀ (SSect SP : Type) [AddCommGroup SSect] [Module ℝ SSect] [AddCommGroup SP] [Module ℝ SP] (N : ℕ) (Θ : ThickeningData SX SY SA SSect SP N), ThickeningData.IsAdmissible Θ 𝒮 → ∀ (O₀ : Set (ℝ × 𝒮.configScale.CompletedLevel (k + 1))) (ε : ℝ) (r : ℕ),
  ∀ T : EquivariantKernelBundle (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) G (Θ.ExtendedLevel k) (Θ.targetScale.CompletedLevel k), ThickeningData.IsCompletion Θ 𝒮 k 𝒢 val O₀ ε r T →
  ∀ t (u : SX),
  (∀ ξ, T.kernelOperator t (𝒮.configScale.toCompletedLevel (k + 1) u) (Θ.toExtendedLevel k ξ) = Θ.targetScale.toCompletedLevel k (Θ.kernelOperator t u ξ) ∧
    T.perturbation t (𝒮.configScale.toCompletedLevel (k + 1) u) (Θ.toExtendedLevel k ξ) = 𝒮.equationScale.toCompletedLevel k (Θ.perturbation t u ξ) ∧
    ∀ ξ', T.innerProduct t (Θ.toExtendedLevel k ξ) (Θ.toExtendedLevel k ξ') = Θ.innerProduct t ξ ξ') ∧
  (∀ ζ h, T.kernelOperator t (𝒮.configScale.toCompletedLevel (k + 1) u) ζ = Θ.targetScale.toCompletedLevel k h → ∃ ξ, Θ.toExtendedLevel k ξ = ζ) ∧
  (Function.Surjective (T.kernelOperator t (𝒮.configScale.toCompletedLevel (k + 1) u)) ↔ Function.Surjective (Θ.kernelOperator t u)) ∧
  (∀ g γ ξ, val γ = 𝒮.algebraScale.toCompletedLevel (k + 2) g → T.extensionAction γ (Θ.toExtendedLevel k ξ) = Θ.toExtendedLevel k (Θ.sectionRep g ξ.1, ξ.2)) ∧
  ∀ ξ, (∀ v, ∃ y' h', 𝒮.equationScale.HasDirectionalDerivAtLevelZero (fun w => Θ.perturbation t w ξ) u v y' ∧ Θ.targetScale.HasDirectionalDerivAtLevelZero (fun w => Θ.kernelOperator t w ξ) u v h') ∧
    ((t, 𝒮.configScale.toCompletedLevel (k + 1) u) ∈ 𝒢.domain → Θ.LinearizationSurjective 𝒮 t u ξ →
      Function.Surjective (fderiv ℝ (T.fieldEquation 𝒢 t) (𝒮.configScale.toCompletedLevel (k + 1) u, Θ.toExtendedLevel k ξ)))

def HasSmoothLocalGaugeFixing : Prop := ∀ (X Y L L' G : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]
  (𝒢 : ParametrizedGaugeSystem X Y L L' G), 𝒢.SatisfiesGlobalAxioms → ∀ z₀ : ℝ × X, (𝒢.gaugeFixing z₀.1 z₀.2 ∘L 𝒢.infinitesimalAction z₀.1 z₀.2).IsInvertible →
  ∃ (N : Set (ℝ × X)) (ξ : ℝ × X → L), IsOpen N ∧ z₀ ∈ N ∧ ContDiffOn ℝ ∞ ξ N ∧ ξ z₀ = 0 ∧
    ∀ z ∈ N, 𝒢.gaugeFixing z.1 z₀.2 (𝒢.action z.1 (𝒢.expMap (ξ z)) z.2 - z₀.2) = 0
end MonopoleEquations
