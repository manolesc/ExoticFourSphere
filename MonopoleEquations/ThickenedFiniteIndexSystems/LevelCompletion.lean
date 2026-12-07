import MonopoleEquations.ThickenedFiniteIndexSystems.ScaledGaugeSystem
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations

structure ParametrizedGaugeSystem.SatisfiesGlobalAxioms {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup L'] [NormedSpace ℝ L']
    [Group G] (𝒢 : ParametrizedGaugeSystem X Y L L' G) : Prop where
  action_one : ∀ t x, 𝒢.action t 1 x = x
  action_mul : ∀ t g h x, 𝒢.action t (g * h) x = 𝒢.action t g (𝒢.action t h x)
  action_sub : ∀ t g x y, 𝒢.action t g x - 𝒢.action t g y = 𝒢.configurationAction g (x - y)
  contDiff_action_zero : ∀ g, ContDiff ℝ ∞ fun t => 𝒢.action t g 0
  expMap_zero : 𝒢.expMap 0 = 1
  contDiff_action_expMap : ContDiff ℝ ∞ fun z : L × ℝ × X => 𝒢.action z.2.1 (𝒢.expMap z.1) z.2.2
  contDiff_equationAction_expMap : ContDiff ℝ ∞ fun ξ => (𝒢.equationAction (𝒢.expMap ξ) : Y →L[ℝ] Y)
  contDiff_deformationTargetAction_exp : ContDiff ℝ ∞ fun ξ => (𝒢.gaugeFixingAction (𝒢.expMap ξ) : L' →L[ℝ] L')
  contDiff_fieldEquation : ContDiff ℝ ∞ fun z : ℝ × X => 𝒢.fieldEquation z.1 z.2
  fieldEquation_action : ∀ t x g, 𝒢.fieldEquation t (𝒢.action t g x) = 𝒢.equationAction g (𝒢.fieldEquation t x)
  contDiff_gaugeFixing : ContDiff ℝ ∞ fun z : ℝ × X => 𝒢.gaugeFixing z.1 z.2
  gaugeFixing_equivariant : ∀ t x g v, 𝒢.gaugeFixing t (𝒢.action t g x) (𝒢.configurationAction g v) = 𝒢.gaugeFixingAction g (𝒢.gaugeFixing t x v)
  infinitesimalAction_equivariant : ∀ g, ∃ a : L ≃L[ℝ] L, ∀ t x ξ, 𝒢.infinitesimalAction t (𝒢.action t g x) (a ξ) = 𝒢.configurationAction g (𝒢.infinitesimalAction t x ξ)

def ParametrizedGaugeSystem.IsProperAction {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup L'] [NormedSpace ℝ L']
    [Group G] (𝒢 : ParametrizedGaugeSystem X Y L L' G) : Prop :=
  ∀ (z : ℕ → ℝ × X) (g : ℕ → G) (z₀ : ℝ × X) (y : X), Tendsto z atTop (𝓝 z₀) →
    Tendsto (fun n => 𝒢.action (z n).1 (g n) (z n).2) atTop (𝓝 y) →
    ∃ (φ : ℕ → ℕ) (g₀ : G) (ξ : ℕ → L), StrictMono φ ∧ Tendsto ξ atTop (𝓝 0) ∧
      ∀ n, g (φ n) = g₀ * 𝒢.expMap (ξ n)

def AdmissibleOfProperFiniteIndex : Prop := ∀ (X Y L L' G : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]
  (𝒢 : ParametrizedGaugeSystem X Y L L' G) (J : Set ℝ), 𝒢.SatisfiesGlobalAxioms → 𝒢.IsProperAction → (∀ t x, IsFiniteIndex (𝒢.deformationOperator t x)) → IsOpen J →
  𝒢.domain = {z | z.1 ∈ J ∧ (𝒢.gaugeFixing z.1 z.2 ∘L 𝒢.infinitesimalAction z.1 z.2).IsInvertible ∧
    ∀ g, 𝒢.action z.1 g z.2 = z.2 → 𝒢.ActsTrivially g} → 𝒢.IsAdmissible

def SecondCountableCompletedLevel : Prop := ∀ (S : Type) [AddCommGroup S] [Module ℝ S] (σ : InnerProductScale S), σ.HasCompactEmbedding →
  ∀ k, SecondCountableTopology (σ.CompletedLevel k)

def ExistsLevelCompletion : Prop := ∀ (SX SY SL SA ST : Type) [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY]
  [Module ℝ SY] [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST]
  [Module ℝ ST] (𝒮 : ScaledGaugeSystem SX SY SL SA ST), ScaledGaugeSystem.IsAdmissible 𝒮 → ∀ k : ℕ, 7 ≤ k → ∀ J : Set ℝ,
  ∃ (G : Type) (_ : Group G)
  (𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) (𝒮.infinitesimalScale.CompletedLevel (k + 2)) (𝒮.infinitesimalScale.CompletedLevel k) G) (val : G → 𝒮.algebraScale.CompletedLevel (k + 2)),
  𝒮.IsLevelCompletion k J 𝒢 val

def LevelCompletionExtendsSmoothData : Prop := ∀ (SX SY SL SA ST : Type) [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY]
  [Module ℝ SY] [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST]
  [Module ℝ ST] (𝒮 : ScaledGaugeSystem SX SY SL SA ST), ScaledGaugeSystem.IsAdmissible 𝒮 → ∀ k : ℕ, 7 ≤ k → ∀ J : Set ℝ,
  ∀ (G : Type) [Group G] (𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) (𝒮.infinitesimalScale.CompletedLevel (k + 2)) (𝒮.infinitesimalScale.CompletedLevel k) G)
  (val : G → 𝒮.algebraScale.CompletedLevel (k + 2)), ScaledGaugeSystem.IsLevelCompletion 𝒮 k J 𝒢 val →
  (∀ g ∈ 𝒮.gaugeGroup, ∃ γ, val γ = 𝒮.algebraScale.toCompletedLevel (k + 2) g) ∧
  (∀ g γ, val γ = 𝒮.algebraScale.toCompletedLevel (k + 2) g → g ∈ 𝒮.gaugeGroup ∧
    (∀ t u, 𝒢.action t γ (𝒮.configScale.toCompletedLevel (k + 1) u) = 𝒮.configScale.toCompletedLevel (k + 1) (𝒮.gaugeAction t g u)) ∧
    (𝒢.configurationAction γ : _ →L[ℝ] _) = 𝒮.configScale.continuousExtension 𝒮.configScale (k + 1) (k + 1) (𝒮.configRep g) ∧
    (𝒢.equationAction γ : _ →L[ℝ] _) = 𝒮.equationScale.continuousExtension 𝒮.equationScale k k (𝒮.equationRep g) ∧
    (𝒢.gaugeFixingAction γ : _ →L[ℝ] _) = 𝒮.infinitesimalScale.continuousExtension 𝒮.infinitesimalScale k k (𝒮.infinitesimalGaugeRep g) ∧ (𝒢.ActsTrivially γ ↔ 𝒮.ActsTrivially g)) ∧
  (∀ t x ξ, 𝒢.infinitesimalAction t x ξ = 𝒮.algebraScale.bilinearExtension 𝒮.configScale 𝒮.configScale (k + 2) (k + 1) (k + 1) 𝒮.configRep
      (𝒮.infinitesimalScale.continuousExtension 𝒮.algebraScale (k + 2) (k + 2) 𝒮.infinitesimalEmbedding ξ) x + 𝒮.infinitesimalScale.continuousExtension 𝒮.configScale (k + 2) (k + 1) (𝒮.infinitesimalAction t 0) ξ) ∧
  (∀ t x v, 𝒢.linearizedEquation t x v = 𝒮.configScale.continuousExtension 𝒮.equationScale (k + 1) k (𝒮.linearTerm t) v +
    𝒮.configScale.bilinearExtension 𝒮.configScale 𝒮.equationScale (k + 1) (k + 1) k (𝒮.quadraticTerm t) x v + 𝒮.configScale.bilinearExtension 𝒮.configScale 𝒮.equationScale (k + 1) (k + 1) k (𝒮.quadraticTerm t) v x) ∧
  ∀ t u, 𝒢.fieldEquation t (𝒮.configScale.toCompletedLevel (k + 1) u) = 𝒮.equationScale.toCompletedLevel k (𝒮.equation t u) ∧
    𝒮.infinitesimalScale.IsBoundedLinear 𝒮.configScale (k + 2) (k + 1) (𝒮.infinitesimalAction t u) ∧ 𝒮.configScale.IsBoundedLinear 𝒮.equationScale (k + 1) k (𝒮.linearizedEquation t u) ∧
    𝒮.configScale.IsBoundedLinear 𝒮.infinitesimalScale (k + 1) k (𝒮.sliceOperator t u) ∧
    𝒢.infinitesimalAction t (𝒮.configScale.toCompletedLevel (k + 1) u) = 𝒮.infinitesimalScale.continuousExtension 𝒮.configScale (k + 2) (k + 1) (𝒮.infinitesimalAction t u) ∧
    𝒢.linearizedEquation t (𝒮.configScale.toCompletedLevel (k + 1) u) = 𝒮.configScale.continuousExtension 𝒮.equationScale (k + 1) k (𝒮.linearizedEquation t u) ∧
    𝒢.gaugeFixing t (𝒮.configScale.toCompletedLevel (k + 1) u) = 𝒮.configScale.continuousExtension 𝒮.infinitesimalScale (k + 1) k (𝒮.sliceOperator t u)

def LevelCompletionGlobalAxioms : Prop := ∀ (SX SY SL SA ST : Type) [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY]
  [Module ℝ SY] [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST]
  [Module ℝ ST] (𝒮 : ScaledGaugeSystem SX SY SL SA ST), ScaledGaugeSystem.IsAdmissible 𝒮 → ∀ k : ℕ, 7 ≤ k → ∀ J : Set ℝ,
  ∀ (G : Type) [Group G] (𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) (𝒮.infinitesimalScale.CompletedLevel (k + 2)) (𝒮.infinitesimalScale.CompletedLevel k) G)
  (val : G → 𝒮.algebraScale.CompletedLevel (k + 2)), ScaledGaugeSystem.IsLevelCompletion 𝒮 k J 𝒢 val → 𝒢.SatisfiesGlobalAxioms

def LevelCompletionIsProperAction : Prop := ∀ (SX SY SL SA ST : Type) [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY]
  [Module ℝ SY] [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST]
  [Module ℝ ST] (𝒮 : ScaledGaugeSystem SX SY SL SA ST), ScaledGaugeSystem.IsAdmissible 𝒮 → ∀ k : ℕ, 7 ≤ k → ∀ J : Set ℝ,
  ∀ (G : Type) [Group G] (𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) (𝒮.infinitesimalScale.CompletedLevel (k + 2)) (𝒮.infinitesimalScale.CompletedLevel k) G)
  (val : G → 𝒮.algebraScale.CompletedLevel (k + 2)), ScaledGaugeSystem.IsLevelCompletion 𝒮 k J 𝒢 val → 𝒢.IsProperAction

def LevelCompletionFiniteIndex : Prop := ∀ (SX SY SL SA ST : Type) [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY]
  [Module ℝ SY] [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST]
  [Module ℝ ST] (𝒮 : ScaledGaugeSystem SX SY SL SA ST), ScaledGaugeSystem.IsAdmissible 𝒮 → ∀ k : ℕ, 7 ≤ k → ∀ J : Set ℝ,
  ∀ (G : Type) [Group G] (𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) (𝒮.infinitesimalScale.CompletedLevel (k + 2)) (𝒮.infinitesimalScale.CompletedLevel k) G)
  (val : G → 𝒮.algebraScale.CompletedLevel (k + 2)), ScaledGaugeSystem.IsLevelCompletion 𝒮 k J 𝒢 val →
  (∀ t x, IsFiniteIndex (𝒢.deformationOperator t x) ∧ ∀ x', IsFiniteRankLimit (𝒢.deformationOperator t x - 𝒢.deformationOperator t x')) ∧
  (∀ t t' x x', index (𝒢.deformationOperator t x) = index (𝒢.deformationOperator t' x')) ∧
  (∀ t x, (𝒢.gaugeFixing t x ∘L 𝒢.infinitesimalAction t x).IsInvertible ↔ Function.Injective (𝒢.gaugeFixing t x ∘L 𝒢.infinitesimalAction t x)) ∧
  (∀ y, IsFiniteRankLimit (fderiv ℝ (fun ξ => 𝒢.equationAction (𝒢.expMap ξ) y) 0)) ∧ ∀ y ξ₀, IsFiniteRankLimit (fderiv ℝ (fun ξ => 𝒢.equationAction (𝒢.expMap ξ) y) ξ₀)

def LevelCompletionGaugeRegularity : Prop := ∀ (SX SY SL SA ST : Type) [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY]
  [Module ℝ SY] [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST]
  [Module ℝ ST] (𝒮 : ScaledGaugeSystem SX SY SL SA ST), ScaledGaugeSystem.IsAdmissible 𝒮 → ∀ k : ℕ, 7 ≤ k → ∀ J : Set ℝ,
  ∀ (G : Type) [Group G] (𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) (𝒮.infinitesimalScale.CompletedLevel (k + 2)) (𝒮.infinitesimalScale.CompletedLevel k) G)
  (val : G → 𝒮.algebraScale.CompletedLevel (k + 2)), ScaledGaugeSystem.IsLevelCompletion 𝒮 k J 𝒢 val →
  (∀ t γ u u', 𝒢.action t γ (𝒮.configScale.toCompletedLevel (k + 1) u) = 𝒮.configScale.toCompletedLevel (k + 1) u' →
    ∃ g ∈ 𝒮.gaugeGroup, val γ = 𝒮.algebraScale.toCompletedLevel (k + 2) g ∧ 𝒮.gaugeAction t g u = u') ∧
  ∀ t u, (t, 𝒮.configScale.toCompletedLevel (k + 1) u) ∈ 𝒢.domain ↔ t ∈ J ∧ 𝒮.IsIrreducible t u

def EllipticRegularityBootstrap : Prop := ∀ (SX SY SL SA ST : Type) [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY]
  [Module ℝ SY] [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST]
  [Module ℝ ST] (𝒮 : ScaledGaugeSystem SX SY SL SA ST), ScaledGaugeSystem.IsAdmissible 𝒮 → ∀ k : ℕ, 7 ≤ k → ∀ J : Set ℝ,
  (∀ t (w : SX) (x : 𝒮.configScale.CompletedLevel (k + 1)) (y : 𝒮.equationScale.CompletedLevel (k + 1)) (z : 𝒮.infinitesimalScale.CompletedLevel (k + 1)),
    𝒮.configScale.continuousExtension 𝒮.equationScale (k + 1) k (𝒮.linearTerm t) x + 𝒮.configScale.bilinearExtension 𝒮.configScale 𝒮.equationScale (k + 1) (k + 1) k (𝒮.quadraticTerm t) x x =
      𝒮.equationScale.inclusion (k + 1) k y →
    𝒮.configScale.continuousExtension 𝒮.infinitesimalScale (k + 1) k (𝒮.sliceOperator t w) x = 𝒮.infinitesimalScale.inclusion (k + 1) k z →
    ∃ x' : 𝒮.configScale.CompletedLevel (k + 2), 𝒮.configScale.inclusion (k + 2) (k + 1) x' = x) ∧
  (∀ t (w : SX) (x : 𝒮.configScale.CompletedLevel (k + 1)) (y : SY) (z : SL),
    𝒮.configScale.continuousExtension 𝒮.equationScale (k + 1) k (𝒮.linearTerm t) x + 𝒮.configScale.bilinearExtension 𝒮.configScale 𝒮.equationScale (k + 1) (k + 1) k (𝒮.quadraticTerm t) x x = 𝒮.equationScale.toCompletedLevel k y →
    𝒮.configScale.continuousExtension 𝒮.infinitesimalScale (k + 1) k (𝒮.sliceOperator t w) x = 𝒮.infinitesimalScale.toCompletedLevel k z → ∃ u, 𝒮.configScale.toCompletedLevel (k + 1) u = x) ∧
  ∀ t (u : SX), (∀ (x : 𝒮.configScale.CompletedLevel (k + 1)) (y : SY) (z : SL), 𝒮.configScale.continuousExtension 𝒮.equationScale (k + 1) k (𝒮.linearizedEquation t u) x = 𝒮.equationScale.toCompletedLevel k y →
      𝒮.configScale.continuousExtension 𝒮.infinitesimalScale (k + 1) k (𝒮.sliceOperator t u) x = 𝒮.infinitesimalScale.toCompletedLevel k z → ∃ v, 𝒮.configScale.toCompletedLevel (k + 1) v = x) ∧
    (((𝒮.configScale.continuousExtension 𝒮.equationScale (k + 1) k (𝒮.linearizedEquation t u)).prod (𝒮.configScale.continuousExtension 𝒮.infinitesimalScale (k + 1) k (𝒮.sliceOperator t u))).IsInvertible ↔
      Function.Bijective ((𝒮.linearizedEquation t u).prod (𝒮.sliceOperator t u))) ∧
    (Function.Surjective ((𝒮.configScale.continuousExtension 𝒮.equationScale (k + 1) k (𝒮.linearizedEquation t u)).prod (𝒮.configScale.continuousExtension 𝒮.infinitesimalScale (k + 1) k (𝒮.sliceOperator t u))) ↔
      Function.Surjective ((𝒮.linearizedEquation t u).prod (𝒮.sliceOperator t u))) ∧
    index ((𝒮.configScale.continuousExtension 𝒮.equationScale (k + 1) k (𝒮.linearizedEquation t u)).prod (𝒮.configScale.continuousExtension 𝒮.infinitesimalScale (k + 1) k (𝒮.sliceOperator t u))) =
      InnerProductScale.algebraicIndex ((𝒮.linearizedEquation t u).prod (𝒮.sliceOperator t u))

def LevelCompletionLocalSlice : Prop := ∀ (SX SY SL SA ST : Type) [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY]
  [Module ℝ SY] [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST]
  [Module ℝ ST] (𝒮 : ScaledGaugeSystem SX SY SL SA ST), ScaledGaugeSystem.IsAdmissible 𝒮 → ∀ k : ℕ, 7 ≤ k → ∀ J : Set ℝ,
  ∀ (G : Type) [Group G] (𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) (𝒮.infinitesimalScale.CompletedLevel (k + 2)) (𝒮.infinitesimalScale.CompletedLevel k) G)
  (val : G → 𝒮.algebraScale.CompletedLevel (k + 2)), ScaledGaugeSystem.IsLevelCompletion 𝒮 k J 𝒢 val →
  (∀ t x, (𝒢.gaugeFixing t x ∘L 𝒢.infinitesimalAction t x).IsInvertible → ∀ ε > 0, ∃ (w : SX) (ξ : 𝒮.infinitesimalScale.CompletedLevel (k + 2)), ‖ξ‖ < ε ∧
    ‖𝒮.configScale.toCompletedLevel (k + 1) w - x‖ < ε ∧
    𝒢.gaugeFixing t (𝒮.configScale.toCompletedLevel (k + 1) w) (𝒢.action t (𝒢.expMap ξ) x - 𝒮.configScale.toCompletedLevel (k + 1) w) = 0) ∧
  ∀ z ∈ 𝒢.zeroSet, ∃ γ u, 𝒢.action z.1 γ z.2 = 𝒮.configScale.toCompletedLevel (k + 1) u ∧ 𝒮.equation z.1 u = 0 ∧ 𝒮.IsIrreducible z.1 u

end MonopoleEquations
