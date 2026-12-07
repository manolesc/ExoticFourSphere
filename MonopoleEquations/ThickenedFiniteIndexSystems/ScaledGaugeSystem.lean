import MonopoleEquations.ThickenedFiniteIndexSystems.EllipticRegularity
import MonopoleEquations.ThickenedFiniteIndexSystems.ParametrizedGaugeSystem
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations

structure ScaledGaugeSystem (SX SY SL SA ST : Type) [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
    [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST] where
  configScale : InnerProductScale SX
  equationScale : InnerProductScale SY
  infinitesimalScale : InnerProductScale SL
  algebraScale : InnerProductScale SA
  formScale : InnerProductScale ST
  one : SA
  mul : SA →ₗ[ℝ] SA →ₗ[ℝ] SA
  star : SA →ₗ[ℝ] SA
  gaugeGroup : Set SA
  infinitesimalEmbedding : SL →ₗ[ℝ] SA
  infinitesimalGaugeProjection : SA →ₗ[ℝ] SL
  configRep : SA →ₗ[ℝ] SX →ₗ[ℝ] SX
  equationRep : SA →ₗ[ℝ] SY →ₗ[ℝ] SY
  infinitesimalGaugeRep : SA →ₗ[ℝ] SL →ₗ[ℝ] SL
  covDeriv : ℝ → SA →ₗ[ℝ] ST
  derivCoupling : ST →ₗ[ℝ] SA →ₗ[ℝ] SX
  gaugeMulConfig : SA →ₗ[ℝ] SX →ₗ[ℝ] ST
  configMulGauge : SX →ₗ[ℝ] SA →ₗ[ℝ] ST
  constantTerm : ℝ → SY
  linearTerm : ℝ → SX →ₗ[ℝ] SY
  quadraticTerm : ℝ → SX →ₗ[ℝ] SX →ₗ[ℝ] SY
  sliceBaseOperator : ℝ → SX →ₗ[ℝ] SL
  sliceCorrection : SX →ₗ[ℝ] SX →ₗ[ℝ] SL

def InnerProductScale.IsTameBilinear {S S' S'' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
    [AddCommGroup S''] [Module ℝ S''] (σ : InnerProductScale S) (σ' : InnerProductScale S') (σ'' : InnerProductScale S'')
    (Q : S →ₗ[ℝ] S' →ₗ[ℝ] S'') : Prop :=
  ∀ m j, 7 ≤ m → j ≤ m → σ.IsBoundedBilinear σ' σ'' m j j Q ∧ σ.IsBoundedBilinear σ' σ'' j m j Q

def InnerProductScale.IsSmoothFirstOrderPath {S S' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
    (σ : InnerProductScale S) (σ' : InnerProductScale S') (P : ℝ → S →ₗ[ℝ] S') : Prop :=
  ∀ k, (∀ t, σ.IsBoundedLinear σ' (k + 1) k (P t)) ∧ ContDiff ℝ ∞ fun t => σ.continuousExtension σ' (k + 1) k (P t)

namespace ScaledGaugeSystem
variable {SX SY SL SA ST : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST]
  (𝒮 : ScaledGaugeSystem SX SY SL SA ST)
def gaugeAction (t : ℝ) (g : SA) (u : SX) : SX := 𝒮.configRep g u + 𝒮.derivCoupling (𝒮.covDeriv t g) g
def equation (t : ℝ) (u : SX) : SY := 𝒮.constantTerm t + 𝒮.linearTerm t u + 𝒮.quadraticTerm t u u
def linearizedEquation (t : ℝ) (u : SX) : SX →ₗ[ℝ] SY := 𝒮.linearTerm t + 𝒮.quadraticTerm t u + (𝒮.quadraticTerm t).flip u
def sliceOperator (t : ℝ) (u : SX) : SX →ₗ[ℝ] SL := 𝒮.sliceBaseOperator t + 𝒮.sliceCorrection u
def infinitesimalAction (t : ℝ) (u : SX) : SL →ₗ[ℝ] SX := 𝒮.configRep.flip u ∘ₗ 𝒮.infinitesimalEmbedding + 𝒮.derivCoupling.flip 𝒮.one ∘ₗ 𝒮.covDeriv t ∘ₗ 𝒮.infinitesimalEmbedding
def ActsTrivially (g : SA) : Prop := (∀ t u, 𝒮.gaugeAction t g u = u) ∧ (∀ y, 𝒮.equationRep g y = y) ∧ ∀ ξ, 𝒮.infinitesimalGaugeRep g ξ = ξ
def IsIrreducible (t : ℝ) (u : SX) : Prop :=
  Function.Injective (𝒮.infinitesimalAction t u) ∧ ∀ g ∈ 𝒮.gaugeGroup, 𝒮.gaugeAction t g u = u → 𝒮.ActsTrivially g
def expLevel (m : ℕ) (η : 𝒮.algebraScale.CompletedLevel m) : 𝒮.algebraScale.CompletedLevel m :=
  NormedSpace.exp (𝒮.algebraScale.bilinearExtension 𝒮.algebraScale 𝒮.algebraScale m m m 𝒮.mul η) (𝒮.algebraScale.toCompletedLevel m 𝒮.one)
structure IsAdmissible : Prop where
  config_isAdmissible : 𝒮.configScale.IsAdmissible
  equation_isAdmissible : 𝒮.equationScale.IsAdmissible
  infinitesimalGauge_isAdmissible : 𝒮.infinitesimalScale.IsAdmissible
  algebra_isAdmissible : 𝒮.algebraScale.IsAdmissible
  oneForm_isAdmissible : 𝒮.formScale.IsAdmissible
  mul_isTameBilinear : 𝒮.algebraScale.IsTameBilinear 𝒮.algebraScale 𝒮.algebraScale 𝒮.mul
  configRep_isTameBilinear : 𝒮.algebraScale.IsTameBilinear 𝒮.configScale 𝒮.configScale 𝒮.configRep
  equationRep_isTameBilinear : 𝒮.algebraScale.IsTameBilinear 𝒮.equationScale 𝒮.equationScale 𝒮.equationRep
  infinitesimalGaugeRep_isTameBilinear : 𝒮.algebraScale.IsTameBilinear 𝒮.infinitesimalScale 𝒮.infinitesimalScale 𝒮.infinitesimalGaugeRep
  derivCoupling_isTameBilinear : 𝒮.formScale.IsTameBilinear 𝒮.algebraScale 𝒮.configScale 𝒮.derivCoupling
  gaugeMulConfig_isTameBilinear : 𝒮.algebraScale.IsTameBilinear 𝒮.configScale 𝒮.formScale 𝒮.gaugeMulConfig
  configMulGauge_isTameBilinear : 𝒮.configScale.IsTameBilinear 𝒮.algebraScale 𝒮.formScale 𝒮.configMulGauge
  quadraticTerm_isTameBilinear : ∀ t, 𝒮.configScale.IsTameBilinear 𝒮.configScale 𝒮.equationScale (𝒮.quadraticTerm t)
  contDiff_quadraticTerm : ∀ m j, 7 ≤ m → j ≤ m → ContDiff ℝ ∞ fun t => 𝒮.configScale.bilinearExtension 𝒮.configScale 𝒮.equationScale m j j (𝒮.quadraticTerm t)
  sliceCorrection_isTameBilinear : 𝒮.configScale.IsTameBilinear 𝒮.configScale 𝒮.infinitesimalScale 𝒮.sliceCorrection
  star_isBoundedLinear : ∀ k, 𝒮.algebraScale.IsBoundedLinear 𝒮.algebraScale k k 𝒮.star
  isBoundedLinear_generatorInclusion : ∀ k, 𝒮.infinitesimalScale.IsBoundedLinear 𝒮.algebraScale k k 𝒮.infinitesimalEmbedding
  isBoundedLinear_generatorProjection : ∀ k, 𝒮.algebraScale.IsBoundedLinear 𝒮.infinitesimalScale k k 𝒮.infinitesimalGaugeProjection
  smoothFirstOrder_covariantDeriv : 𝒮.algebraScale.IsSmoothFirstOrderPath 𝒮.formScale 𝒮.covDeriv
  smoothFirstOrder_linearEquationTerm : 𝒮.configScale.IsSmoothFirstOrderPath 𝒮.equationScale 𝒮.linearTerm
  smoothFirstOrder_linearGaugeFixingTerm : 𝒮.configScale.IsSmoothFirstOrderPath 𝒮.infinitesimalScale 𝒮.sliceBaseOperator
  contDiff_constantEquationTerm : ∀ k, ContDiff ℝ ∞ fun t => 𝒮.equationScale.toCompletedLevel k (𝒮.constantTerm t)
  generatorProjection_generatorInclusion : ∀ ξ, 𝒮.infinitesimalGaugeProjection (𝒮.infinitesimalEmbedding ξ) = ξ
  mul_assoc : ∀ g h k, 𝒮.mul (𝒮.mul g h) k = 𝒮.mul g (𝒮.mul h k)
  one_mul_and_mul_one : ∀ g, 𝒮.mul 𝒮.one g = g ∧ 𝒮.mul g 𝒮.one = g
  representation_one : (∀ u, 𝒮.configRep 𝒮.one u = u) ∧ (∀ y, 𝒮.equationRep 𝒮.one y = y) ∧ ∀ ξ, 𝒮.infinitesimalGaugeRep 𝒮.one ξ = ξ
  representation_mul : ∀ g h, (∀ u, 𝒮.configRep (𝒮.mul g h) u = 𝒮.configRep g (𝒮.configRep h u)) ∧
    (∀ y, 𝒮.equationRep (𝒮.mul g h) y = 𝒮.equationRep g (𝒮.equationRep h y)) ∧ ∀ ξ, 𝒮.infinitesimalGaugeRep (𝒮.mul g h) ξ = 𝒮.infinitesimalGaugeRep g (𝒮.infinitesimalGaugeRep h ξ)
  covariantDeriv_one : ∀ t, 𝒮.covDeriv t 𝒮.one = 0
  one_mem : 𝒮.one ∈ 𝒮.gaugeGroup
  mul_mem : ∀ g ∈ 𝒮.gaugeGroup, ∀ h ∈ 𝒮.gaugeGroup, 𝒮.mul g h ∈ 𝒮.gaugeGroup
  star_mem_and_mul_star_eq_one : ∀ g ∈ 𝒮.gaugeGroup, 𝒮.star g ∈ 𝒮.gaugeGroup ∧ 𝒮.mul g (𝒮.star g) = 𝒮.one ∧ 𝒮.mul (𝒮.star g) g = 𝒮.one
  action_mul : ∀ t, ∀ g ∈ 𝒮.gaugeGroup, ∀ h ∈ 𝒮.gaugeGroup, ∀ u, 𝒮.gaugeAction t (𝒮.mul g h) u = 𝒮.gaugeAction t g (𝒮.gaugeAction t h u)
  equation_equivariant : ∀ t, ∀ g ∈ 𝒮.gaugeGroup, ∀ u, 𝒮.equation t (𝒮.gaugeAction t g u) = 𝒮.equationRep g (𝒮.equation t u)
  gaugeFixing_equivariant : ∀ t, ∀ g ∈ 𝒮.gaugeGroup, ∀ u v, 𝒮.sliceOperator t (𝒮.gaugeAction t g u) (𝒮.configRep g v) = 𝒮.infinitesimalGaugeRep g (𝒮.sliceOperator t u v)
  infinitesimalAction_equivariant : ∀ t, ∀ g ∈ 𝒮.gaugeGroup, ∀ u ξ, 𝒮.infinitesimalAction t (𝒮.gaugeAction t g u) (𝒮.infinitesimalGaugeRep g ξ) = 𝒮.configRep g (𝒮.infinitesimalAction t u ξ)
  covariantDeriv_eq_sub : ∀ t, ∀ g ∈ 𝒮.gaugeGroup, ∀ u, 𝒮.covDeriv t g = 𝒮.gaugeMulConfig g u - 𝒮.configMulGauge (𝒮.gaugeAction t g u) g
  levelNorm_succ_le_covariantDeriv : ∀ t k, ∃ C, ∀ g, 𝒮.algebraScale.levelNorm (k + 1) g ≤ C * (𝒮.formScale.levelNorm k (𝒮.covDeriv t g) + 𝒮.algebraScale.levelNorm k g)
  regularity_of_covariantDeriv : ∀ t k (x : 𝒮.algebraScale.CompletedLevel (k + 1)) (y : 𝒮.formScale.CompletedLevel (k + 1)),
    𝒮.algebraScale.continuousExtension 𝒮.formScale (k + 1) k (𝒮.covDeriv t) x = 𝒮.formScale.inclusion (k + 1) k y →
    ∃ z : 𝒮.algebraScale.CompletedLevel (k + 2), 𝒮.algebraScale.inclusion (k + 2) (k + 1) z = x
  exists_levelNorm_zero_le : ∃ C, ∀ g ∈ 𝒮.gaugeGroup, 𝒮.algebraScale.levelNorm 0 g ≤ C
  mem_of_mem_closure : ∀ m, 9 ≤ m → ∀ g, 𝒮.algebraScale.toCompletedLevel m g ∈ closure (𝒮.algebraScale.toCompletedLevel m '' 𝒮.gaugeGroup) → g ∈ 𝒮.gaugeGroup
  exp_generatorInclusion_mem_image : ∀ m, 9 ≤ m → ∀ ξ, 𝒮.expLevel m (𝒮.algebraScale.toCompletedLevel m (𝒮.infinitesimalEmbedding ξ)) ∈ 𝒮.algebraScale.toCompletedLevel m '' 𝒮.gaugeGroup
  mem_generators_of_exp_mem : ∀ m, 9 ≤ m → ∃ ε > 0, ∀ η : 𝒮.algebraScale.CompletedLevel m, ‖η‖ < ε → 𝒮.expLevel m η ∈ 𝒮.algebraScale.toCompletedLevel m '' 𝒮.gaugeGroup →
    η ∈ range (𝒮.infinitesimalScale.continuousExtension 𝒮.algebraScale m m 𝒮.infinitesimalEmbedding)
  isFiniteIndex_linearization : ∀ t k, IsFiniteIndex ((𝒮.configScale.continuousExtension 𝒮.equationScale (k + 1) k (𝒮.linearTerm t)).prod (𝒮.configScale.continuousExtension 𝒮.infinitesimalScale (k + 1) k (𝒮.sliceBaseOperator t)))
  regularity_of_linearization : ∀ t k (x : 𝒮.configScale.CompletedLevel (k + 1)) (y : 𝒮.equationScale.CompletedLevel (k + 1)) (z : 𝒮.infinitesimalScale.CompletedLevel (k + 1)),
    𝒮.configScale.continuousExtension 𝒮.equationScale (k + 1) k (𝒮.linearTerm t) x = 𝒮.equationScale.inclusion (k + 1) k y →
    𝒮.configScale.continuousExtension 𝒮.infinitesimalScale (k + 1) k (𝒮.sliceBaseOperator t) x = 𝒮.infinitesimalScale.inclusion (k + 1) k z →
    ∃ w : 𝒮.configScale.CompletedLevel (k + 2), 𝒮.configScale.inclusion (k + 2) (k + 1) w = x
  hasEllipticRegularity_gaugeFixing_comp_orbit : ∀ t u, InnerProductScale.HasEllipticRegularity 𝒮.infinitesimalScale 𝒮.infinitesimalScale 2 (𝒮.sliceOperator t u ∘ₗ 𝒮.infinitesimalAction t u) ∧ InnerProductScale.algebraicIndex (𝒮.sliceOperator t u ∘ₗ 𝒮.infinitesimalAction t u) = 0 ∧
    LinearMap.ker (𝒮.sliceOperator t u ∘ₗ 𝒮.infinitesimalAction t u) = LinearMap.ker (𝒮.infinitesimalAction t u)
structure IsLevelCompletion (k : ℕ) (J : Set ℝ) {G : Type} [Group G]
    (𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) (𝒮.infinitesimalScale.CompletedLevel (k + 2)) (𝒮.infinitesimalScale.CompletedLevel k) G) (val : G → 𝒮.algebraScale.CompletedLevel (k + 2)) : Prop where
  val_injective : Function.Injective val
  range_eq_closure : range val = closure (𝒮.algebraScale.toCompletedLevel (k + 2) '' 𝒮.gaugeGroup)
  map_one : val 1 = 𝒮.algebraScale.toCompletedLevel (k + 2) 𝒮.one
  map_mul : ∀ g h, val (g * h) = 𝒮.algebraScale.bilinearExtension 𝒮.algebraScale 𝒮.algebraScale (k + 2) (k + 2) (k + 2) 𝒮.mul (val g) (val h)
  map_inv : ∀ g, val g⁻¹ = 𝒮.algebraScale.continuousExtension 𝒮.algebraScale (k + 2) (k + 2) 𝒮.star (val g)
  configurationAction_eq : ∀ g x, 𝒢.configurationAction g x = 𝒮.algebraScale.bilinearExtension 𝒮.configScale 𝒮.configScale (k + 2) (k + 1) (k + 1) 𝒮.configRep (val g) x
  equationAction_eq : ∀ g y, 𝒢.equationAction g y = 𝒮.algebraScale.bilinearExtension 𝒮.equationScale 𝒮.equationScale (k + 2) k k 𝒮.equationRep (val g) y
  gaugeFixingAction_eq : ∀ g ξ, 𝒢.gaugeFixingAction g ξ = 𝒮.algebraScale.bilinearExtension 𝒮.infinitesimalScale 𝒮.infinitesimalScale (k + 2) k k 𝒮.infinitesimalGaugeRep (val g) ξ
  action_eq : ∀ t g x, 𝒢.action t g x = 𝒢.configurationAction g x + 𝒮.formScale.bilinearExtension 𝒮.algebraScale 𝒮.configScale (k + 1) (k + 2) (k + 1) 𝒮.derivCoupling
    (𝒮.algebraScale.continuousExtension 𝒮.formScale (k + 2) (k + 1) (𝒮.covDeriv t) (val g)) (val g)
  expMap_eq_exp : ∀ ξ, val (𝒢.expMap ξ) = 𝒮.expLevel (k + 2) (𝒮.infinitesimalScale.continuousExtension 𝒮.algebraScale (k + 2) (k + 2) 𝒮.infinitesimalEmbedding ξ)
  fieldEquation_eq : ∀ t x, 𝒢.fieldEquation t x = 𝒮.equationScale.toCompletedLevel k (𝒮.constantTerm t) + 𝒮.configScale.continuousExtension 𝒮.equationScale (k + 1) k (𝒮.linearTerm t) x +
    𝒮.configScale.bilinearExtension 𝒮.configScale 𝒮.equationScale (k + 1) (k + 1) k (𝒮.quadraticTerm t) x x
  gaugeFixing_eq : ∀ t x, 𝒢.gaugeFixing t x = 𝒮.configScale.continuousExtension 𝒮.infinitesimalScale (k + 1) k (𝒮.sliceBaseOperator t) + 𝒮.configScale.bilinearExtension 𝒮.configScale 𝒮.infinitesimalScale (k + 1) (k + 1) k 𝒮.sliceCorrection x
  domain_eq : 𝒢.domain = {z | z.1 ∈ J ∧ (𝒢.gaugeFixing z.1 z.2 ∘L 𝒢.infinitesimalAction z.1 z.2).IsInvertible ∧
    ∀ g, 𝒢.action z.1 g z.2 = z.2 → 𝒢.ActsTrivially g}
end ScaledGaugeSystem
end MonopoleEquations
