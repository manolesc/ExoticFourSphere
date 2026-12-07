import MonopoleEquations.WeightedAnalysis.ScaledGaugeSliceSystem
import MonopoleEquations.ThickenedFiniteIndexSystems.DegreeProperties
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations

def ExistsSliceCompletion : Prop := ∀ (SX SY SL SV SA ST : Type) [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY]
  [Module ℝ SY] [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SV] [Module ℝ SV] [AddCommGroup SA]
  [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST] (𝒮 : ScaledGaugeSliceSystem SX SY SL SV SA ST), ScaledGaugeSliceSystem.IsWellPosed 𝒮 →
  ∀ k : ℕ, 7 ≤ k → ∀ J : Set ℝ, ∃ (G : Type) (_ : Group G)
  (𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) (𝒮.infinitesimalScale.CompletedLevel (k + 2)) (𝒮.sliceScale.CompletedLevel k) G) (val : G → 𝒮.algebraScale.CompletedLevel (k + 2)),
  𝒮.IsLevelCompletion k J 𝒢 val

def SliceCompletionValues : Prop := ∀ (SX SY SL SV SA ST : Type) [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY]
  [Module ℝ SY] [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SV] [Module ℝ SV] [AddCommGroup SA]
  [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST] (𝒮 : ScaledGaugeSliceSystem SX SY SL SV SA ST), ScaledGaugeSliceSystem.IsWellPosed 𝒮 →
  ∀ k : ℕ, 7 ≤ k → ∀ J : Set ℝ, ∀ (G : Type) [Group G]
  (𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) (𝒮.infinitesimalScale.CompletedLevel (k + 2)) (𝒮.sliceScale.CompletedLevel k) G) (val : G → 𝒮.algebraScale.CompletedLevel (k + 2)),
  ScaledGaugeSliceSystem.IsLevelCompletion 𝒮 k J 𝒢 val →
  (∀ g ∈ 𝒮.gaugeGroup, ∃ γ, val γ = 𝒮.algebraScale.toCompletedLevel (k + 2) g) ∧
  (∀ g γ, val γ = 𝒮.algebraScale.toCompletedLevel (k + 2) g → g ∈ 𝒮.gaugeGroup ∧
    (∀ t u, 𝒢.action t γ (𝒮.configScale.toCompletedLevel (k + 1) u) = 𝒮.configScale.toCompletedLevel (k + 1) (𝒮.gaugeAct t g u)) ∧
    (𝒢.configurationAction γ : _ →L[ℝ] _) = 𝒮.configScale.continuousExtension 𝒮.configScale (k + 1) (k + 1) (𝒮.configAction g) ∧
    (𝒢.equationAction γ : _ →L[ℝ] _) = 𝒮.equationScale.continuousExtension 𝒮.equationScale k k (𝒮.equationAction g) ∧
    (𝒢.gaugeFixingAction γ : _ →L[ℝ] _) = 𝒮.sliceScale.continuousExtension 𝒮.sliceScale k k (𝒮.gaugeFixingAction g) ∧ (𝒢.ActsTrivially γ ↔ 𝒮.ActsTrivially g)) ∧
  (∀ t x ξ, 𝒢.infinitesimalAction t x ξ = 𝒮.algebraScale.bilinearExtension 𝒮.configScale 𝒮.configScale (k + 2) (k + 1) (k + 1) 𝒮.configAction
      (𝒮.infinitesimalScale.continuousExtension 𝒮.algebraScale (k + 2) (k + 2) 𝒮.ofInfinitesimalGauge ξ) x + 𝒮.infinitesimalScale.continuousExtension 𝒮.configScale (k + 2) (k + 1) (𝒮.infinitesimalAction t 0) ξ) ∧
  (∀ t x v, 𝒢.linearizedEquation t x v = 𝒮.configScale.continuousExtension 𝒮.equationScale (k + 1) k (𝒮.equationLinear t) v +
    𝒮.configScale.bilinearExtension 𝒮.configScale 𝒮.equationScale (k + 1) (k + 1) k (𝒮.equationQuadratic t) x v + 𝒮.configScale.bilinearExtension 𝒮.configScale 𝒮.equationScale (k + 1) (k + 1) k (𝒮.equationQuadratic t) v x) ∧
  ∀ t u, 𝒢.fieldEquation t (𝒮.configScale.toCompletedLevel (k + 1) u) = 𝒮.equationScale.toCompletedLevel k (𝒮.equation t u) ∧
    𝒮.infinitesimalScale.IsBoundedLinear 𝒮.configScale (k + 2) (k + 1) (𝒮.infinitesimalAction t u) ∧ 𝒮.configScale.IsBoundedLinear 𝒮.equationScale (k + 1) k (𝒮.equationDeriv t u) ∧
    𝒮.configScale.IsBoundedLinear 𝒮.sliceScale (k + 1) k (𝒮.gaugeFixing t u) ∧
    𝒢.infinitesimalAction t (𝒮.configScale.toCompletedLevel (k + 1) u) = 𝒮.infinitesimalScale.continuousExtension 𝒮.configScale (k + 2) (k + 1) (𝒮.infinitesimalAction t u) ∧
    𝒢.linearizedEquation t (𝒮.configScale.toCompletedLevel (k + 1) u) = 𝒮.configScale.continuousExtension 𝒮.equationScale (k + 1) k (𝒮.equationDeriv t u) ∧
    𝒢.gaugeFixing t (𝒮.configScale.toCompletedLevel (k + 1) u) = 𝒮.configScale.continuousExtension 𝒮.sliceScale (k + 1) k (𝒮.gaugeFixing t u)

def SliceCompletionGlobalAxioms : Prop := ∀ (SX SY SL SV SA ST : Type) [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY]
  [Module ℝ SY] [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SV] [Module ℝ SV] [AddCommGroup SA]
  [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST] (𝒮 : ScaledGaugeSliceSystem SX SY SL SV SA ST), ScaledGaugeSliceSystem.IsWellPosed 𝒮 →
  ∀ k : ℕ, 7 ≤ k → ∀ J : Set ℝ, ∀ (G : Type) [Group G]
  (𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) (𝒮.infinitesimalScale.CompletedLevel (k + 2)) (𝒮.sliceScale.CompletedLevel k) G) (val : G → 𝒮.algebraScale.CompletedLevel (k + 2)),
  ScaledGaugeSliceSystem.IsLevelCompletion 𝒮 k J 𝒢 val → 𝒢.SatisfiesGlobalAxioms

def SliceCompletionProperAction : Prop := ∀ (SX SY SL SV SA ST : Type) [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY]
  [Module ℝ SY] [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SV] [Module ℝ SV] [AddCommGroup SA]
  [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST] (𝒮 : ScaledGaugeSliceSystem SX SY SL SV SA ST), ScaledGaugeSliceSystem.IsWellPosed 𝒮 →
  ∀ k : ℕ, 7 ≤ k → ∀ J : Set ℝ, ∀ (G : Type) [Group G]
  (𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) (𝒮.infinitesimalScale.CompletedLevel (k + 2)) (𝒮.sliceScale.CompletedLevel k) G) (val : G → 𝒮.algebraScale.CompletedLevel (k + 2)),
  ScaledGaugeSliceSystem.IsLevelCompletion 𝒮 k J 𝒢 val → 𝒢.IsProperAction

def SliceCompletionFiniteIndex : Prop := ∀ (SX SY SL SV SA ST : Type) [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY]
  [Module ℝ SY] [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SV] [Module ℝ SV] [AddCommGroup SA]
  [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST] (𝒮 : ScaledGaugeSliceSystem SX SY SL SV SA ST), ScaledGaugeSliceSystem.IsWellPosed 𝒮 →
  ∀ k : ℕ, 7 ≤ k → ∀ J : Set ℝ, ∀ (G : Type) [Group G]
  (𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) (𝒮.infinitesimalScale.CompletedLevel (k + 2)) (𝒮.sliceScale.CompletedLevel k) G) (val : G → 𝒮.algebraScale.CompletedLevel (k + 2)),
  ScaledGaugeSliceSystem.IsLevelCompletion 𝒮 k J 𝒢 val →
  (∀ t x, IsFiniteIndex (𝒢.deformationOperator t x) ∧ ∀ x', IsFiniteRankLimit (𝒢.deformationOperator t x - 𝒢.deformationOperator t x')) ∧
  (∀ t t' x x', index (𝒢.deformationOperator t x) = index (𝒢.deformationOperator t' x')) ∧
  (∀ t x, (𝒢.gaugeFixing t x ∘L 𝒢.infinitesimalAction t x).IsInvertible ↔ Function.Injective (𝒢.gaugeFixing t x ∘L 𝒢.infinitesimalAction t x)) ∧
  (∀ y, IsFiniteRankLimit (fderiv ℝ (fun ξ => 𝒢.equationAction (𝒢.expMap ξ) y) 0)) ∧ ∀ y ξ₀, IsFiniteRankLimit (fderiv ℝ (fun ξ => 𝒢.equationAction (𝒢.expMap ξ) y) ξ₀)

def SliceCompletionSmoothGauge : Prop := ∀ (SX SY SL SV SA ST : Type) [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY]
  [Module ℝ SY] [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SV] [Module ℝ SV] [AddCommGroup SA]
  [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST] (𝒮 : ScaledGaugeSliceSystem SX SY SL SV SA ST), ScaledGaugeSliceSystem.IsWellPosed 𝒮 →
  ∀ k : ℕ, 7 ≤ k → ∀ J : Set ℝ, ∀ (G : Type) [Group G]
  (𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) (𝒮.infinitesimalScale.CompletedLevel (k + 2)) (𝒮.sliceScale.CompletedLevel k) G) (val : G → 𝒮.algebraScale.CompletedLevel (k + 2)),
  ScaledGaugeSliceSystem.IsLevelCompletion 𝒮 k J 𝒢 val →
  (∀ t γ u u', 𝒢.action t γ (𝒮.configScale.toCompletedLevel (k + 1) u) = 𝒮.configScale.toCompletedLevel (k + 1) u' →
    ∃ g ∈ 𝒮.gaugeGroup, val γ = 𝒮.algebraScale.toCompletedLevel (k + 2) g ∧ 𝒮.gaugeAct t g u = u') ∧
  ∀ t u, (t, 𝒮.configScale.toCompletedLevel (k + 1) u) ∈ 𝒢.domain ↔ t ∈ J ∧ 𝒮.IsIrreducible t u

def SliceSystemBootstrap : Prop := ∀ (SX SY SL SV SA ST : Type) [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY]
  [Module ℝ SY] [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SV] [Module ℝ SV] [AddCommGroup SA]
  [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST] (𝒮 : ScaledGaugeSliceSystem SX SY SL SV SA ST), ScaledGaugeSliceSystem.IsWellPosed 𝒮 →
  ∀ k : ℕ, 7 ≤ k → ∀ J : Set ℝ,
  (∀ t (w : SX) (x : 𝒮.configScale.CompletedLevel (k + 1)) (y : 𝒮.equationScale.CompletedLevel (k + 1)) (z : 𝒮.sliceScale.CompletedLevel (k + 1)),
    𝒮.configScale.continuousExtension 𝒮.equationScale (k + 1) k (𝒮.equationLinear t) x + 𝒮.configScale.bilinearExtension 𝒮.configScale 𝒮.equationScale (k + 1) (k + 1) k (𝒮.equationQuadratic t) x x =
      𝒮.equationScale.inclusion (k + 1) k y →
    𝒮.configScale.continuousExtension 𝒮.sliceScale (k + 1) k (𝒮.gaugeFixing t w) x = 𝒮.sliceScale.inclusion (k + 1) k z →
    ∃ x' : 𝒮.configScale.CompletedLevel (k + 2), 𝒮.configScale.inclusion (k + 2) (k + 1) x' = x) ∧
  (∀ t (w : SX) (x : 𝒮.configScale.CompletedLevel (k + 1)) (y : SY) (z : SV),
    𝒮.configScale.continuousExtension 𝒮.equationScale (k + 1) k (𝒮.equationLinear t) x + 𝒮.configScale.bilinearExtension 𝒮.configScale 𝒮.equationScale (k + 1) (k + 1) k (𝒮.equationQuadratic t) x x = 𝒮.equationScale.toCompletedLevel k y →
    𝒮.configScale.continuousExtension 𝒮.sliceScale (k + 1) k (𝒮.gaugeFixing t w) x = 𝒮.sliceScale.toCompletedLevel k z → ∃ u, 𝒮.configScale.toCompletedLevel (k + 1) u = x) ∧
  ∀ t (u : SX), (∀ (x : 𝒮.configScale.CompletedLevel (k + 1)) (y : SY) (z : SV), 𝒮.configScale.continuousExtension 𝒮.equationScale (k + 1) k (𝒮.equationDeriv t u) x = 𝒮.equationScale.toCompletedLevel k y →
      𝒮.configScale.continuousExtension 𝒮.sliceScale (k + 1) k (𝒮.gaugeFixing t u) x = 𝒮.sliceScale.toCompletedLevel k z → ∃ v, 𝒮.configScale.toCompletedLevel (k + 1) v = x) ∧
    (((𝒮.configScale.continuousExtension 𝒮.equationScale (k + 1) k (𝒮.equationDeriv t u)).prod (𝒮.configScale.continuousExtension 𝒮.sliceScale (k + 1) k (𝒮.gaugeFixing t u))).IsInvertible ↔
      Function.Bijective ((𝒮.equationDeriv t u).prod (𝒮.gaugeFixing t u))) ∧
    (Function.Surjective ((𝒮.configScale.continuousExtension 𝒮.equationScale (k + 1) k (𝒮.equationDeriv t u)).prod (𝒮.configScale.continuousExtension 𝒮.sliceScale (k + 1) k (𝒮.gaugeFixing t u))) ↔
      Function.Surjective ((𝒮.equationDeriv t u).prod (𝒮.gaugeFixing t u))) ∧
    index ((𝒮.configScale.continuousExtension 𝒮.equationScale (k + 1) k (𝒮.equationDeriv t u)).prod (𝒮.configScale.continuousExtension 𝒮.sliceScale (k + 1) k (𝒮.gaugeFixing t u))) =
      InnerProductScale.algebraicIndex ((𝒮.equationDeriv t u).prod (𝒮.gaugeFixing t u))

def SliceCompletionGaugeFixing : Prop := ∀ (SX SY SL SV SA ST : Type) [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY]
  [Module ℝ SY] [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SV] [Module ℝ SV] [AddCommGroup SA]
  [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST] (𝒮 : ScaledGaugeSliceSystem SX SY SL SV SA ST), ScaledGaugeSliceSystem.IsWellPosed 𝒮 →
  ∀ k : ℕ, 7 ≤ k → ∀ J : Set ℝ, ∀ (G : Type) [Group G]
  (𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) (𝒮.infinitesimalScale.CompletedLevel (k + 2)) (𝒮.sliceScale.CompletedLevel k) G) (val : G → 𝒮.algebraScale.CompletedLevel (k + 2)),
  ScaledGaugeSliceSystem.IsLevelCompletion 𝒮 k J 𝒢 val →
  (∀ t x, (𝒢.gaugeFixing t x ∘L 𝒢.infinitesimalAction t x).IsInvertible → ∀ ε > 0, ∃ (w : SX) (ξ : 𝒮.infinitesimalScale.CompletedLevel (k + 2)), ‖ξ‖ < ε ∧
    ‖𝒮.configScale.toCompletedLevel (k + 1) w - x‖ < ε ∧
    𝒢.gaugeFixing t (𝒮.configScale.toCompletedLevel (k + 1) w) (𝒢.action t (𝒢.expMap ξ) x - 𝒮.configScale.toCompletedLevel (k + 1) w) = 0) ∧
  ∀ z ∈ 𝒢.zeroSet, ∃ γ u, 𝒢.action z.1 γ z.2 = 𝒮.configScale.toCompletedLevel (k + 1) u ∧ 𝒮.equation z.1 u = 0 ∧ 𝒮.IsIrreducible z.1 u

def SliceCompletionAdmissible : Prop := ∀ (SX SY SL SV SA ST : Type) [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY]
  [Module ℝ SY] [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SV] [Module ℝ SV] [AddCommGroup SA]
  [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST] (𝒮 : ScaledGaugeSliceSystem SX SY SL SV SA ST), ScaledGaugeSliceSystem.IsWellPosed 𝒮 →
  ∀ k : ℕ, 7 ≤ k → ∀ J : Set ℝ, ∀ (G : Type) [Group G]
  (𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) (𝒮.infinitesimalScale.CompletedLevel (k + 2)) (𝒮.sliceScale.CompletedLevel k) G) (val : G → 𝒮.algebraScale.CompletedLevel (k + 2)),
  ScaledGaugeSliceSystem.IsLevelCompletion 𝒮 k J 𝒢 val → 𝒢.AdmitsCutoffPerturbation ∧ (IsOpen J → 𝒢.IsAdmissible)

def SliceCompletionOrientable : Prop := ∀ (SX SY SL SV SA ST : Type) [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY]
  [Module ℝ SY] [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SV] [Module ℝ SV] [AddCommGroup SA]
  [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST] (𝒮 : ScaledGaugeSliceSystem SX SY SL SV SA ST), ScaledGaugeSliceSystem.IsWellPosed 𝒮 →
  ∀ k : ℕ, 7 ≤ k → ∀ J : Set ℝ, ∀ (G : Type) [Group G]
  (𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) (𝒮.infinitesimalScale.CompletedLevel (k + 2)) (𝒮.sliceScale.CompletedLevel k) G) (val : G → 𝒮.algebraScale.CompletedLevel (k + 2)),
  ScaledGaugeSliceSystem.IsLevelCompletion 𝒮 k J 𝒢 val →
  ∀ (a b : ℝ) (r : ℕ), J ⊆ Icc a b → (∀ t x, index (𝒢.deformationOperator t x) = r) →
  (∀ t, ∀ g ∈ 𝒮.gaugeGroup, ∀ γ, val γ = 𝒮.algebraScale.toCompletedLevel (k + 2) g →
    orientationActionSign (𝒢.deformationOperator t 0) (𝒢.configurationAction γ) ((𝒢.equationAction γ).prodCongr (𝒢.gaugeFixingAction γ)) = 1) → ∃ R, 𝒢.InvariantOrientation r R

end MonopoleEquations
