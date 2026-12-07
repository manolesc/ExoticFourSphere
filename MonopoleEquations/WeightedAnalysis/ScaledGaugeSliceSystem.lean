import MonopoleEquations.ThickenedFiniteIndexSystems.LevelCompletion
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations

structure ScaledGaugeSliceSystem (SX SY SL SV SA ST : Type) [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
    [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SV] [Module ℝ SV] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST] where
  configScale : InnerProductScale SX
  equationScale : InnerProductScale SY
  infinitesimalScale : InnerProductScale SL
  sliceScale : InnerProductScale SV
  algebraScale : InnerProductScale SA
  formScale : InnerProductScale ST
  one : SA
  mul : SA →ₗ[ℝ] SA →ₗ[ℝ] SA
  star : SA →ₗ[ℝ] SA
  gaugeGroup : Set SA
  ofInfinitesimalGauge : SL →ₗ[ℝ] SA
  toInfinitesimalGauge : SA →ₗ[ℝ] SL
  configAction : SA →ₗ[ℝ] SX →ₗ[ℝ] SX
  equationAction : SA →ₗ[ℝ] SY →ₗ[ℝ] SY
  infinitesimalGaugeAction : SA →ₗ[ℝ] SL →ₗ[ℝ] SL
  gaugeFixingAction : SA →ₗ[ℝ] SV →ₗ[ℝ] SV
  covariantDeriv : ℝ → SA →ₗ[ℝ] ST
  inhomogeneousTerm : ST →ₗ[ℝ] SA →ₗ[ℝ] SX
  configRightMul : SA →ₗ[ℝ] SX →ₗ[ℝ] ST
  configLeftMul : SX →ₗ[ℝ] SA →ₗ[ℝ] ST
  equationConst : ℝ → SY
  equationLinear : ℝ → SX →ₗ[ℝ] SY
  equationQuadratic : ℝ → SX →ₗ[ℝ] SX →ₗ[ℝ] SY
  gaugeFixingLinear : ℝ → SX →ₗ[ℝ] SV
  gaugeFixingQuadratic : ℝ → SX →ₗ[ℝ] SX →ₗ[ℝ] SV

namespace ScaledGaugeSliceSystem
variable {SX SY SL SV SA ST : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SV] [Module ℝ SV] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST]
  (𝒮 : ScaledGaugeSliceSystem SX SY SL SV SA ST)
def gaugeAct (t : ℝ) (g : SA) (u : SX) : SX := 𝒮.configAction g u + 𝒮.inhomogeneousTerm (𝒮.covariantDeriv t g) g
def equation (t : ℝ) (u : SX) : SY := 𝒮.equationConst t + 𝒮.equationLinear t u + 𝒮.equationQuadratic t u u
def equationDeriv (t : ℝ) (u : SX) : SX →ₗ[ℝ] SY := 𝒮.equationLinear t + 𝒮.equationQuadratic t u + (𝒮.equationQuadratic t).flip u
def gaugeFixing (t : ℝ) (u : SX) : SX →ₗ[ℝ] SV := 𝒮.gaugeFixingLinear t + 𝒮.gaugeFixingQuadratic t u
def infinitesimalAction (t : ℝ) (u : SX) : SL →ₗ[ℝ] SX := 𝒮.configAction.flip u ∘ₗ 𝒮.ofInfinitesimalGauge + 𝒮.inhomogeneousTerm.flip 𝒮.one ∘ₗ 𝒮.covariantDeriv t ∘ₗ 𝒮.ofInfinitesimalGauge
def ActsTrivially (g : SA) : Prop := (∀ t u, 𝒮.gaugeAct t g u = u) ∧ (∀ y, 𝒮.equationAction g y = y) ∧ ∀ ξ, 𝒮.gaugeFixingAction g ξ = ξ
def IsIrreducible (t : ℝ) (u : SX) : Prop :=
  Function.Injective (𝒮.infinitesimalAction t u) ∧ ∀ g ∈ 𝒮.gaugeGroup, 𝒮.gaugeAct t g u = u → 𝒮.ActsTrivially g
def expCompletedLevel (m : ℕ) (η : 𝒮.algebraScale.CompletedLevel m) : 𝒮.algebraScale.CompletedLevel m :=
  NormedSpace.exp (𝒮.algebraScale.bilinearExtension 𝒮.algebraScale 𝒮.algebraScale m m m 𝒮.mul η) (𝒮.algebraScale.toCompletedLevel m 𝒮.one)
structure IsWellPosed : Prop where
  isAdmissible_config : 𝒮.configScale.IsAdmissible
  isAdmissible_equation : 𝒮.equationScale.IsAdmissible
  isAdmissible_infinitesimalGauge : 𝒮.infinitesimalScale.IsAdmissible
  isAdmissible_gaugeFixing : 𝒮.sliceScale.IsAdmissible
  isAdmissible_algebra : 𝒮.algebraScale.IsAdmissible
  isAdmissible_oneForm : 𝒮.formScale.IsAdmissible
  isTameBilinear_mul : 𝒮.algebraScale.IsTameBilinear 𝒮.algebraScale 𝒮.algebraScale 𝒮.mul
  isTameBilinear_configAction : 𝒮.algebraScale.IsTameBilinear 𝒮.configScale 𝒮.configScale 𝒮.configAction
  isTameBilinear_equationAction : 𝒮.algebraScale.IsTameBilinear 𝒮.equationScale 𝒮.equationScale 𝒮.equationAction
  isTameBilinear_infinitesimalGaugeAction : 𝒮.algebraScale.IsTameBilinear 𝒮.infinitesimalScale 𝒮.infinitesimalScale 𝒮.infinitesimalGaugeAction
  isTameBilinear_gaugeFixingAction : 𝒮.algebraScale.IsTameBilinear 𝒮.sliceScale 𝒮.sliceScale 𝒮.gaugeFixingAction
  isTameBilinear_inhomogeneousTerm : 𝒮.formScale.IsTameBilinear 𝒮.algebraScale 𝒮.configScale 𝒮.inhomogeneousTerm
  isTameBilinear_configRightMul : 𝒮.algebraScale.IsTameBilinear 𝒮.configScale 𝒮.formScale 𝒮.configRightMul
  isTameBilinear_configLeftMul : 𝒮.configScale.IsTameBilinear 𝒮.algebraScale 𝒮.formScale 𝒮.configLeftMul
  isTameBilinear_quadraticTerm : ∀ t, 𝒮.configScale.IsTameBilinear 𝒮.configScale 𝒮.equationScale (𝒮.equationQuadratic t)
  contDiff_bilinearExtension_quadraticTerm : ∀ m j, 7 ≤ m → j ≤ m → ContDiff ℝ ∞ fun t => 𝒮.configScale.bilinearExtension 𝒮.configScale 𝒮.equationScale m j j (𝒮.equationQuadratic t)
  isTameBilinear_gaugeFixingQuadraticTerm : ∀ t, 𝒮.configScale.IsTameBilinear 𝒮.configScale 𝒮.sliceScale (𝒮.gaugeFixingQuadratic t)
  contDiff_bilinearExtension_gaugeFixingQuadraticTerm : ∀ m j, 7 ≤ m → j ≤ m → ContDiff ℝ ∞ fun t => 𝒮.configScale.bilinearExtension 𝒮.configScale 𝒮.sliceScale m j j (𝒮.gaugeFixingQuadratic t)
  isBoundedLinear_star : ∀ k, 𝒮.algebraScale.IsBoundedLinear 𝒮.algebraScale k k 𝒮.star
  isBoundedLinear_generatorEmbedding : ∀ k, 𝒮.infinitesimalScale.IsBoundedLinear 𝒮.algebraScale k k 𝒮.ofInfinitesimalGauge
  isBoundedLinear_generatorProjection : ∀ k, 𝒮.algebraScale.IsBoundedLinear 𝒮.infinitesimalScale k k 𝒮.toInfinitesimalGauge
  isSmoothFirstOrderPath_covariantDeriv : 𝒮.algebraScale.IsSmoothFirstOrderPath 𝒮.formScale 𝒮.covariantDeriv
  isSmoothFirstOrderPath_linearTerm : 𝒮.configScale.IsSmoothFirstOrderPath 𝒮.equationScale 𝒮.equationLinear
  isSmoothFirstOrderPath_gaugeFixing : 𝒮.configScale.IsSmoothFirstOrderPath 𝒮.sliceScale 𝒮.gaugeFixingLinear
  contDiff_constantTerm : ∀ k, ContDiff ℝ ∞ fun t => 𝒮.equationScale.toCompletedLevel k (𝒮.equationConst t)
  generatorProjection_generatorEmbedding_apply : ∀ ξ, 𝒮.toInfinitesimalGauge (𝒮.ofInfinitesimalGauge ξ) = ξ
  mul_assoc : ∀ g h k, 𝒮.mul (𝒮.mul g h) k = 𝒮.mul g (𝒮.mul h k)
  one_mul_and_mul_one : ∀ g, 𝒮.mul 𝒮.one g = g ∧ 𝒮.mul g 𝒮.one = g
  representation_one : (∀ u, 𝒮.configAction 𝒮.one u = u) ∧ (∀ y, 𝒮.equationAction 𝒮.one y = y) ∧ ∀ ξ, 𝒮.infinitesimalGaugeAction 𝒮.one ξ = ξ
  representation_mul : ∀ g h, (∀ u, 𝒮.configAction (𝒮.mul g h) u = 𝒮.configAction g (𝒮.configAction h u)) ∧
    (∀ y, 𝒮.equationAction (𝒮.mul g h) y = 𝒮.equationAction g (𝒮.equationAction h y)) ∧ ∀ ξ, 𝒮.infinitesimalGaugeAction (𝒮.mul g h) ξ = 𝒮.infinitesimalGaugeAction g (𝒮.infinitesimalGaugeAction h ξ)
  gaugeFixingRepresentation_one : ∀ ξ, 𝒮.gaugeFixingAction 𝒮.one ξ = ξ
  gaugeFixingRepresentation_mul : ∀ g h ξ, 𝒮.gaugeFixingAction (𝒮.mul g h) ξ = 𝒮.gaugeFixingAction g (𝒮.gaugeFixingAction h ξ)
  covariantDeriv_one : ∀ t, 𝒮.covariantDeriv t 𝒮.one = 0
  one_mem : 𝒮.one ∈ 𝒮.gaugeGroup
  mul_mem : ∀ g ∈ 𝒮.gaugeGroup, ∀ h ∈ 𝒮.gaugeGroup, 𝒮.mul g h ∈ 𝒮.gaugeGroup
  star_mem_and_mul_star_eq_one : ∀ g ∈ 𝒮.gaugeGroup, 𝒮.star g ∈ 𝒮.gaugeGroup ∧ 𝒮.mul g (𝒮.star g) = 𝒮.one ∧ 𝒮.mul (𝒮.star g) g = 𝒮.one
  act_mul : ∀ t, ∀ g ∈ 𝒮.gaugeGroup, ∀ h ∈ 𝒮.gaugeGroup, ∀ u, 𝒮.gaugeAct t (𝒮.mul g h) u = 𝒮.gaugeAct t g (𝒮.gaugeAct t h u)
  equation_act : ∀ t, ∀ g ∈ 𝒮.gaugeGroup, ∀ u, 𝒮.equation t (𝒮.gaugeAct t g u) = 𝒮.equationAction g (𝒮.equation t u)
  gaugeFixing_act : ∀ t, ∀ g ∈ 𝒮.gaugeGroup, ∀ u v, 𝒮.gaugeFixing t (𝒮.gaugeAct t g u) (𝒮.configAction g v) = 𝒮.gaugeFixingAction g (𝒮.gaugeFixing t u v)
  infinitesimalAction_act : ∀ t, ∀ g ∈ 𝒮.gaugeGroup, ∀ u ξ, 𝒮.infinitesimalAction t (𝒮.gaugeAct t g u) (𝒮.infinitesimalGaugeAction g ξ) = 𝒮.configAction g (𝒮.infinitesimalAction t u ξ)
  covariantDeriv_eq_sub : ∀ t, ∀ g ∈ 𝒮.gaugeGroup, ∀ u, 𝒮.covariantDeriv t g = 𝒮.configRightMul g u - 𝒮.configLeftMul (𝒮.gaugeAct t g u) g
  exists_levelNorm_succ_le_covariantDeriv : ∀ t k, ∃ C, ∀ g, 𝒮.algebraScale.levelNorm (k + 1) g ≤ C * (𝒮.formScale.levelNorm k (𝒮.covariantDeriv t g) + 𝒮.algebraScale.levelNorm k g)
  regularity_covariantDeriv : ∀ t k (x : 𝒮.algebraScale.CompletedLevel (k + 1)) (y : 𝒮.formScale.CompletedLevel (k + 1)),
    𝒮.algebraScale.continuousExtension 𝒮.formScale (k + 1) k (𝒮.covariantDeriv t) x = 𝒮.formScale.inclusion (k + 1) k y →
    ∃ z : 𝒮.algebraScale.CompletedLevel (k + 2), 𝒮.algebraScale.inclusion (k + 2) (k + 1) z = x
  exists_uniform_bound_act : ∀ T : ℝ, ∃ C, ∀ t, |t| ≤ T → ∀ g ∈ 𝒮.gaugeGroup, ∀ u,
    𝒮.algebraScale.levelNorm 0 g ≤ C * (1 + 𝒮.configScale.levelNorm 0 u + 𝒮.configScale.levelNorm 0 (𝒮.gaugeAct t g u))
  mem_of_mem_closure : ∀ m, 9 ≤ m → ∀ g, 𝒮.algebraScale.toCompletedLevel m g ∈ closure (𝒮.algebraScale.toCompletedLevel m '' 𝒮.gaugeGroup) → g ∈ 𝒮.gaugeGroup
  exp_mem : ∀ m, 9 ≤ m → ∀ ξ, 𝒮.expCompletedLevel m (𝒮.algebraScale.toCompletedLevel m (𝒮.ofInfinitesimalGauge ξ)) ∈ 𝒮.algebraScale.toCompletedLevel m '' 𝒮.gaugeGroup
  exists_log_mem : ∀ m, 9 ≤ m → ∃ ε > 0, ∀ η : 𝒮.algebraScale.CompletedLevel m, ‖η‖ < ε → 𝒮.expCompletedLevel m η ∈ 𝒮.algebraScale.toCompletedLevel m '' 𝒮.gaugeGroup →
    η ∈ range (𝒮.infinitesimalScale.continuousExtension 𝒮.algebraScale m m 𝒮.ofInfinitesimalGauge)
  isFiniteIndex_linearization : ∀ t k, IsFiniteIndex ((𝒮.configScale.continuousExtension 𝒮.equationScale (k + 1) k (𝒮.equationLinear t)).prod (𝒮.configScale.continuousExtension 𝒮.sliceScale (k + 1) k (𝒮.gaugeFixingLinear t)))
  regularity_linearization : ∀ t k (x : 𝒮.configScale.CompletedLevel (k + 1)) (y : 𝒮.equationScale.CompletedLevel (k + 1)) (z : 𝒮.sliceScale.CompletedLevel (k + 1)),
    𝒮.configScale.continuousExtension 𝒮.equationScale (k + 1) k (𝒮.equationLinear t) x = 𝒮.equationScale.inclusion (k + 1) k y →
    𝒮.configScale.continuousExtension 𝒮.sliceScale (k + 1) k (𝒮.gaugeFixingLinear t) x = 𝒮.sliceScale.inclusion (k + 1) k z →
    ∃ w : 𝒮.configScale.CompletedLevel (k + 2), 𝒮.configScale.inclusion (k + 2) (k + 1) w = x
  hasEllipticRegularity_gaugeFixing_comp_infinitesimalAction : ∀ t u, InnerProductScale.HasEllipticRegularity 𝒮.infinitesimalScale 𝒮.sliceScale 2 (𝒮.gaugeFixing t u ∘ₗ 𝒮.infinitesimalAction t u) ∧ InnerProductScale.algebraicIndex (𝒮.gaugeFixing t u ∘ₗ 𝒮.infinitesimalAction t u) = 0 ∧
    LinearMap.ker (𝒮.gaugeFixing t u ∘ₗ 𝒮.infinitesimalAction t u) = LinearMap.ker (𝒮.infinitesimalAction t u)
structure IsLevelCompletion (k : ℕ) (J : Set ℝ) {G : Type} [Group G]
    (𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) (𝒮.infinitesimalScale.CompletedLevel (k + 2)) (𝒮.sliceScale.CompletedLevel k) G) (val : G → 𝒮.algebraScale.CompletedLevel (k + 2)) : Prop where
  injective : Function.Injective val
  range_eq_closure : range val = closure (𝒮.algebraScale.toCompletedLevel (k + 2) '' 𝒮.gaugeGroup)
  map_one : val 1 = 𝒮.algebraScale.toCompletedLevel (k + 2) 𝒮.one
  map_mul : ∀ g h, val (g * h) = 𝒮.algebraScale.bilinearExtension 𝒮.algebraScale 𝒮.algebraScale (k + 2) (k + 2) (k + 2) 𝒮.mul (val g) (val h)
  val_inv : ∀ g, val g⁻¹ = 𝒮.algebraScale.continuousExtension 𝒮.algebraScale (k + 2) (k + 2) 𝒮.star (val g)
  configurationAction_eq : ∀ g x, 𝒢.configurationAction g x = 𝒮.algebraScale.bilinearExtension 𝒮.configScale 𝒮.configScale (k + 2) (k + 1) (k + 1) 𝒮.configAction (val g) x
  equationAction_eq : ∀ g y, 𝒢.equationAction g y = 𝒮.algebraScale.bilinearExtension 𝒮.equationScale 𝒮.equationScale (k + 2) k k 𝒮.equationAction (val g) y
  gaugeFixingAction_eq : ∀ g ξ, 𝒢.gaugeFixingAction g ξ = 𝒮.algebraScale.bilinearExtension 𝒮.sliceScale 𝒮.sliceScale (k + 2) k k 𝒮.gaugeFixingAction (val g) ξ
  action_eq : ∀ t g x, 𝒢.action t g x = 𝒢.configurationAction g x + 𝒮.formScale.bilinearExtension 𝒮.algebraScale 𝒮.configScale (k + 1) (k + 2) (k + 1) 𝒮.inhomogeneousTerm
    (𝒮.algebraScale.continuousExtension 𝒮.formScale (k + 2) (k + 1) (𝒮.covariantDeriv t) (val g)) (val g)
  val_expMap : ∀ ξ, val (𝒢.expMap ξ) = 𝒮.expCompletedLevel (k + 2) (𝒮.infinitesimalScale.continuousExtension 𝒮.algebraScale (k + 2) (k + 2) 𝒮.ofInfinitesimalGauge ξ)
  fieldEquation_eq : ∀ t x, 𝒢.fieldEquation t x = 𝒮.equationScale.toCompletedLevel k (𝒮.equationConst t) + 𝒮.configScale.continuousExtension 𝒮.equationScale (k + 1) k (𝒮.equationLinear t) x +
    𝒮.configScale.bilinearExtension 𝒮.configScale 𝒮.equationScale (k + 1) (k + 1) k (𝒮.equationQuadratic t) x x
  gaugeFixing_eq : ∀ t x, 𝒢.gaugeFixing t x = 𝒮.configScale.continuousExtension 𝒮.sliceScale (k + 1) k (𝒮.gaugeFixingLinear t) + 𝒮.configScale.bilinearExtension 𝒮.configScale 𝒮.sliceScale (k + 1) (k + 1) k (𝒮.gaugeFixingQuadratic t) x
  domain_eq : 𝒢.domain = {z | z.1 ∈ J ∧ (𝒢.gaugeFixing z.1 z.2 ∘L 𝒢.infinitesimalAction z.1 z.2).IsInvertible ∧
    ∀ g, 𝒢.action z.1 g z.2 = z.2 → 𝒢.ActsTrivially g}
end ScaledGaugeSliceSystem
end MonopoleEquations
