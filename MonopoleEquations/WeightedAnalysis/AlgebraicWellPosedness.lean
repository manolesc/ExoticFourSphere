import MonopoleEquations.WeightedAnalysis.SliceCompletion
import MonopoleEquations.WeightedAnalysis.InnerProductScaleProperties
open scoped Topology ContDiff RealInnerProductSpace
open Filter Set MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace ScaledGaugeSliceSystem
variable {SX SY SL SQ SA ST : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SQ] [Module ℝ SQ] [AddCommGroup SA] [Module ℝ SA]
  [AddCommGroup ST] [Module ℝ ST] (𝒮 : ScaledGaugeSliceSystem SX SY SL SQ SA ST)
structure IsAlgebraicallyWellPosed : Prop where
  configScale_isAdmissible : 𝒮.configScale.IsAdmissible
  equationScale_isAdmissible : 𝒮.equationScale.IsAdmissible
  infinitesimalScale_isAdmissible : 𝒮.infinitesimalScale.IsAdmissible
  sliceScale_isAdmissible : 𝒮.sliceScale.IsAdmissible
  algebraScale_isAdmissible : 𝒮.algebraScale.IsAdmissible
  formScale_isAdmissible : 𝒮.formScale.IsAdmissible
  mul_isTameBilinear : 𝒮.algebraScale.IsTameBilinear 𝒮.algebraScale 𝒮.algebraScale 𝒮.mul
  configAction_isTameBilinear : 𝒮.algebraScale.IsTameBilinear 𝒮.configScale 𝒮.configScale 𝒮.configAction
  equationAction_isTameBilinear : 𝒮.algebraScale.IsTameBilinear 𝒮.equationScale 𝒮.equationScale 𝒮.equationAction
  infinitesimalGaugeAction_isTameBilinear : 𝒮.algebraScale.IsTameBilinear 𝒮.infinitesimalScale 𝒮.infinitesimalScale 𝒮.infinitesimalGaugeAction
  gaugeFixingAction_isTameBilinear : 𝒮.algebraScale.IsTameBilinear 𝒮.sliceScale 𝒮.sliceScale 𝒮.gaugeFixingAction
  inhomogeneousTerm_isTameBilinear : 𝒮.formScale.IsTameBilinear 𝒮.algebraScale 𝒮.configScale 𝒮.inhomogeneousTerm
  configRightMul_isTameBilinear : 𝒮.algebraScale.IsTameBilinear 𝒮.configScale 𝒮.formScale 𝒮.configRightMul
  configLeftMul_isTameBilinear : 𝒮.configScale.IsTameBilinear 𝒮.algebraScale 𝒮.formScale 𝒮.configLeftMul
  equationQuadratic_isTameBilinear : ∀ t, 𝒮.configScale.IsTameBilinear 𝒮.configScale 𝒮.equationScale (𝒮.equationQuadratic t)
  contDiff_bilinearExtension_equationQuadratic : ∀ m j, 7 ≤ m → j ≤ m → ContDiff ℝ ∞ fun t => 𝒮.configScale.bilinearExtension 𝒮.configScale 𝒮.equationScale m j j (𝒮.equationQuadratic t)
  gaugeFixingQuadratic_isTameBilinear : ∀ t, 𝒮.configScale.IsTameBilinear 𝒮.configScale 𝒮.sliceScale (𝒮.gaugeFixingQuadratic t)
  contDiff_gaugeFixingQuadratic : ∀ m j, 7 ≤ m → j ≤ m → ContDiff ℝ ∞ fun t => 𝒮.configScale.bilinearExtension 𝒮.configScale 𝒮.sliceScale m j j (𝒮.gaugeFixingQuadratic t)
  isBoundedLinear_star : ∀ k, 𝒮.algebraScale.IsBoundedLinear 𝒮.algebraScale k k 𝒮.star
  isBoundedLinear_ofInfinitesimalGauge : ∀ k, 𝒮.infinitesimalScale.IsBoundedLinear 𝒮.algebraScale k k 𝒮.ofInfinitesimalGauge
  isBoundedLinear_toInfinitesimalGauge : ∀ k, 𝒮.algebraScale.IsBoundedLinear 𝒮.infinitesimalScale k k 𝒮.toInfinitesimalGauge
  isSmoothFirstOrderPath_covariantDeriv : 𝒮.algebraScale.IsSmoothFirstOrderPath 𝒮.formScale 𝒮.covariantDeriv
  isSmoothFirstOrderPath_equationLinear : 𝒮.configScale.IsSmoothFirstOrderPath 𝒮.equationScale 𝒮.equationLinear
  isSmoothFirstOrderPath_gaugeFixingLinear : 𝒮.configScale.IsSmoothFirstOrderPath 𝒮.sliceScale 𝒮.gaugeFixingLinear
  contDiff_equationConst : ∀ k, ContDiff ℝ ∞ fun t => 𝒮.equationScale.toCompletedLevel k (𝒮.equationConst t)
  toInfinitesimalGauge_ofInfinitesimalGauge : ∀ ξ, 𝒮.toInfinitesimalGauge (𝒮.ofInfinitesimalGauge ξ) = ξ
  mul_assoc : ∀ g h k, 𝒮.mul (𝒮.mul g h) k = 𝒮.mul g (𝒮.mul h k)
  one_mul_and_mul_one : ∀ g, 𝒮.mul 𝒮.one g = g ∧ 𝒮.mul g 𝒮.one = g
  action_one : (∀ u, 𝒮.configAction 𝒮.one u = u) ∧ (∀ y, 𝒮.equationAction 𝒮.one y = y) ∧ ∀ ξ, 𝒮.infinitesimalGaugeAction 𝒮.one ξ = ξ
  action_mul : ∀ g h, (∀ u, 𝒮.configAction (𝒮.mul g h) u = 𝒮.configAction g (𝒮.configAction h u)) ∧
    (∀ y, 𝒮.equationAction (𝒮.mul g h) y = 𝒮.equationAction g (𝒮.equationAction h y)) ∧ ∀ ξ, 𝒮.infinitesimalGaugeAction (𝒮.mul g h) ξ = 𝒮.infinitesimalGaugeAction g (𝒮.infinitesimalGaugeAction h ξ)
  gaugeFixingAction_one : ∀ ξ, 𝒮.gaugeFixingAction 𝒮.one ξ = ξ
  gaugeFixingAction_mul : ∀ g h ξ, 𝒮.gaugeFixingAction (𝒮.mul g h) ξ = 𝒮.gaugeFixingAction g (𝒮.gaugeFixingAction h ξ)
  covariantDeriv_one : ∀ t, 𝒮.covariantDeriv t 𝒮.one = 0
  one_mem_gaugeGroup : 𝒮.one ∈ 𝒮.gaugeGroup
  mul_mem_gaugeGroup : ∀ g ∈ 𝒮.gaugeGroup, ∀ h ∈ 𝒮.gaugeGroup, 𝒮.mul g h ∈ 𝒮.gaugeGroup
  star_mem_gaugeGroup_and_mul_star : ∀ g ∈ 𝒮.gaugeGroup, 𝒮.star g ∈ 𝒮.gaugeGroup ∧ 𝒮.mul g (𝒮.star g) = 𝒮.one ∧ 𝒮.mul (𝒮.star g) g = 𝒮.one
  gaugeAct_mul : ∀ t, ∀ g ∈ 𝒮.gaugeGroup, ∀ h ∈ 𝒮.gaugeGroup, ∀ u, 𝒮.gaugeAct t (𝒮.mul g h) u = 𝒮.gaugeAct t g (𝒮.gaugeAct t h u)
  equation_gaugeAct : ∀ t, ∀ g ∈ 𝒮.gaugeGroup, ∀ u, 𝒮.equation t (𝒮.gaugeAct t g u) = 𝒮.equationAction g (𝒮.equation t u)
  gaugeFixing_gaugeAct : ∀ t, ∀ g ∈ 𝒮.gaugeGroup, ∀ u v, 𝒮.gaugeFixing t (𝒮.gaugeAct t g u) (𝒮.configAction g v) = 𝒮.gaugeFixingAction g (𝒮.gaugeFixing t u v)
  infinitesimalAction_gaugeAct : ∀ t, ∀ g ∈ 𝒮.gaugeGroup, ∀ u ξ, 𝒮.infinitesimalAction t (𝒮.gaugeAct t g u) (𝒮.infinitesimalGaugeAction g ξ) = 𝒮.configAction g (𝒮.infinitesimalAction t u ξ)
  covariantDeriv_eq_sub : ∀ t, ∀ g ∈ 𝒮.gaugeGroup, ∀ u, 𝒮.covariantDeriv t g = 𝒮.configRightMul g u - 𝒮.configLeftMul (𝒮.gaugeAct t g u) g
  levelNorm_succ_le_covariantDeriv : ∀ t k, ∃ C, ∀ g, 𝒮.algebraScale.levelNorm (k + 1) g ≤ C * (𝒮.formScale.levelNorm k (𝒮.covariantDeriv t g) + 𝒮.algebraScale.levelNorm k g)
  covariantDeriv_elliptic_regularity : ∀ t k (x : 𝒮.algebraScale.CompletedLevel (k + 1)) (y : 𝒮.formScale.CompletedLevel (k + 1)),
    𝒮.algebraScale.continuousExtension 𝒮.formScale (k + 1) k (𝒮.covariantDeriv t) x = 𝒮.formScale.inclusion (k + 1) k y →
    ∃ z : 𝒮.algebraScale.CompletedLevel (k + 2), 𝒮.algebraScale.inclusion (k + 2) (k + 1) z = x
  exists_bound_gaugeAct : ∀ T : ℝ, ∃ C, ∀ t, |t| ≤ T → ∀ g ∈ 𝒮.gaugeGroup, ∀ u,
    𝒮.algebraScale.levelNorm 0 g ≤ C * (1 + 𝒮.configScale.levelNorm 0 u + 𝒮.configScale.levelNorm 0 (𝒮.gaugeAct t g u))
  mem_gaugeGroup_of_mem_closure : ∀ m, 9 ≤ m → ∀ g, 𝒮.algebraScale.toCompletedLevel m g ∈ closure (𝒮.algebraScale.toCompletedLevel m '' 𝒮.gaugeGroup) → g ∈ 𝒮.gaugeGroup
  expCompletedLevel_mem : ∀ m, 9 ≤ m → ∀ ξ, 𝒮.expCompletedLevel m (𝒮.algebraScale.toCompletedLevel m (𝒮.ofInfinitesimalGauge ξ)) ∈ 𝒮.algebraScale.toCompletedLevel m '' 𝒮.gaugeGroup
  mem_range_of_expCompletedLevel_mem : ∀ m, 9 ≤ m → ∃ ε > 0, ∀ η : 𝒮.algebraScale.CompletedLevel m, ‖η‖ < ε → 𝒮.expCompletedLevel m η ∈ 𝒮.algebraScale.toCompletedLevel m '' 𝒮.gaugeGroup →
    η ∈ range (𝒮.infinitesimalScale.continuousExtension 𝒮.algebraScale m m 𝒮.ofInfinitesimalGauge)
def IsEllipticAt (t : ℝ) (u : SX) : Prop := ∃ (SW : Type) (_ : AddCommGroup SW) (_ : Module ℝ SW) (σW : InnerProductScale SW)
  (pY : SW →ₗ[ℝ] SY) (pM : SW →ₗ[ℝ] SQ) (iY : SY →ₗ[ℝ] SW) (iM : SQ →ₗ[ℝ] SW) (T : SX →ₗ[ℝ] SW)
  (Ts : SW →ₗ[ℝ] SX), σW.IsAdmissible ∧ σW.OrthogonalSplitting 𝒮.equationScale 𝒮.sliceScale pY pM iY iM ∧ InnerProductScale.IsElliptic 𝒮.configScale σW T Ts ∧
    pY ∘ₗ T = 𝒮.equationDeriv t u ∧ pM ∘ₗ T = 𝒮.gaugeFixing t u
def IsComplexOrientableAt (t : ℝ) : Prop := ∃ (SW : Type) (_ : AddCommGroup SW) (_ : Module ℝ SW) (σW : InnerProductScale SW)
  (pY : SW →ₗ[ℝ] SY) (pM : SW →ₗ[ℝ] SQ) (iY : SY →ₗ[ℝ] SW) (iM : SQ →ₗ[ℝ] SW) (T₀ B K : SX →ₗ[ℝ] SW)
  (J : SX →ₗ[ℝ] SX) (J' : SW →ₗ[ℝ] SW), σW.IsAdmissible ∧ σW.OrthogonalSplitting 𝒮.equationScale 𝒮.sliceScale pY pM iY iM ∧
    pY ∘ₗ (T₀ + B + K) = 𝒮.equationLinear t ∧ pM ∘ₗ (T₀ + B + K) = 𝒮.gaugeFixingLinear t ∧ 𝒮.configScale.IsBoundedOfDegreeZero σW K ∧ 𝒮.configScale.IsOrderOne σW B ∧
    (∀ s ∈ Icc (0 : ℝ) 1, InnerProductScale.HasEllipticRegularity 𝒮.configScale σW 1 (T₀ + s • B)) ∧ InnerProductScale.algebraicIndex T₀ = 0 ∧
    𝒮.configScale.IsBoundedOfDegreeZero 𝒮.configScale J ∧ σW.IsBoundedOfDegreeZero σW J' ∧ (∀ u, J (J u) = -u) ∧ (∀ w, J' (J' w) = -w) ∧
    (∀ u, T₀ (J u) = J' (T₀ u)) ∧ ∀ g ∈ 𝒮.gaugeGroup, (∀ u, 𝒮.configAction g (J u) = J (𝒮.configAction g u)) ∧
      (∀ w, (iY ∘ₗ 𝒮.equationAction g ∘ₗ pY + iM ∘ₗ 𝒮.gaugeFixingAction g ∘ₗ pM) (J' w) =
        J' ((iY ∘ₗ 𝒮.equationAction g ∘ₗ pY + iM ∘ₗ 𝒮.gaugeFixingAction g ∘ₗ pM) w)) ∧
      𝒮.configScale.IsBoundedOfDegreeZero σW ((iY ∘ₗ 𝒮.equationAction g ∘ₗ pY + iM ∘ₗ 𝒮.gaugeFixingAction g ∘ₗ pM) ∘ₗ B - B ∘ₗ 𝒮.configAction g)
structure IsAdmissible : Prop where
  valid : 𝒮.IsAlgebraicallyWellPosed
  isEllipticAt : ∀ t u, 𝒮.IsEllipticAt t u
  isComplexOrientableAt : ∀ t, 𝒮.IsComplexOrientableAt t
  gaugeFixing_comp_infinitesimalAction_zero_index_zero : ∀ t, InnerProductScale.HasEllipticRegularity 𝒮.infinitesimalScale 𝒮.sliceScale 2 (𝒮.gaugeFixing t 0 ∘ₗ 𝒮.infinitesimalAction t 0) ∧ InnerProductScale.algebraicIndex (𝒮.gaugeFixing t 0 ∘ₗ 𝒮.infinitesimalAction t 0) = 0
  infinitesimalAction_eq_zero_of_gaugeFixing_eq_zero : ∀ t u ξ, 𝒮.gaugeFixing t u (𝒮.infinitesimalAction t u ξ) = 0 → 𝒮.infinitesimalAction t u ξ = 0
  isIrreducible : ∀ t u, 𝒮.IsIrreducible t u
structure IsEquivariantPerturbation (N : ℝ → SX → SY) (DN : ℝ → SX → SX →ₗ[ℝ] SY) : Prop where
  extendsSmoothly : 𝒮.configScale.ExtendsSmoothly 𝒮.equationScale N
  map_gaugeAct : ∀ t, ∀ g ∈ 𝒮.gaugeGroup, ∀ u, N t (𝒮.gaugeAct t g u) = 𝒮.equationAction g (N t u)
  exists_separating_deriv : ∃ Λ : Set (SY →ₗ[ℝ] ℝ), (∀ lam ∈ Λ, ∃ C, ∀ y, |lam y| ≤ C * 𝒮.equationScale.levelNorm 8 y) ∧
    (∀ y, (∀ lam ∈ Λ, lam y = 0) → y = 0) ∧
    ∀ lam ∈ Λ, ∀ t u v, HasDerivAt (fun h : ℝ => lam (N t (u + h • v))) (lam (DN t u v)) 0
structure IsInvariantOpenDomain (O : Set SX) : Prop where
  gaugeAct_mem : ∀ t, ∀ g ∈ 𝒮.gaugeGroup, ∀ u ∈ O, 𝒮.gaugeAct t g u ∈ O
  exists_levelNorm_ball_subset : ∀ u ∈ O, ∃ ε > 0, ∀ u', 𝒮.configScale.levelNorm 8 (u' - u) < ε → u' ∈ O
variable {n : ℕ} (N : Fin n → ℝ → SX → SY) (DN : Fin n → ℝ → SX → SX →ₗ[ℝ] SY) (O : Set SX)
def IsPerturbedZero (t : ℝ) (l : RealCoordinateSpace n) (u : SX) : Prop := u ∈ O ∧ 𝒮.equation t u = ∑ j, l j • N j t u
structure IsPerturbedZeroCompact (S : Set ℝ) (ε : ℝ) : Prop where
  exists_uniform_ball_subset : ∃ δ > 0, ∀ t ∈ S, ∀ l : RealCoordinateSpace n, ‖l‖ < ε → ∀ u, 𝒮.IsPerturbedZero N O t l u →
    ∀ u', 𝒮.configScale.levelNorm 8 (u' - u) < δ → u' ∈ O
  exists_subseq_gaugeAct_bounded : ∀ (t : ℕ → ℝ) (l : ℕ → RealCoordinateSpace n) (u : ℕ → SX), (∀ i, t i ∈ S ∧ ‖l i‖ < ε ∧ 𝒮.IsPerturbedZero N O (t i) (l i) (u i)) →
    ∃ (φ : ℕ → ℕ) (g : ℕ → SA) (C : ℕ → ℝ), StrictMono φ ∧ ∀ i, g i ∈ 𝒮.gaugeGroup ∧
      ∀ k, 𝒮.configScale.levelNorm k (𝒮.gaugeAct (t (φ i)) (g i) (u (φ i))) ≤ C k
def IsPerturbedRegular (t : ℝ) (l : RealCoordinateSpace n) (u : SX) : Prop :=
  ∀ v, 𝒮.equationDeriv t u v = ∑ j, l j • DN j t u v → 𝒮.gaugeFixing t u v = 0 → v = 0
structure IsRegularZeroEnumeration (t : ℝ) (l : RealCoordinateSpace n) (m : ℕ) (u : Fin m → SX) : Prop where
  isPerturbedZero : ∀ i, 𝒮.IsPerturbedZero N O t l (u i)
  isPerturbedRegular : ∀ i, 𝒮.IsPerturbedRegular DN t l (u i)
  eq_of_gaugeAct_eq : ∀ i j, ∀ g ∈ 𝒮.gaugeGroup, 𝒮.gaugeAct t g (u i) = u j → i = j
  exists_gaugeAct_eq : ∀ u', 𝒮.IsPerturbedZero N O t l u' → ∃ i, ∃ g ∈ 𝒮.gaugeGroup, 𝒮.gaugeAct t g (u i) = u'
structure IsAdmissiblePerturbationData (t ε : ℝ) : Prop where
  perturbation_admissible : ∀ j, 𝒮.IsEquivariantPerturbation (N j) (DN j)
  isInvariantOpenDomain : 𝒮.IsInvariantOpenDomain O
  mem_of_equation_eq_zero : ∀ u, 𝒮.equation t u = 0 → u ∈ O
  radius_pos : 0 < ε
  isPerturbedZeroCompact : 𝒮.IsPerturbedZeroCompact N O {t} ε
def IsUnperturbedZeroCompact (S : Set ℝ) : Prop := 𝒮.IsPerturbedZeroCompact (n := 0) (fun _ _ _ => 0) univ S 1
def PerturbationsSpanCokernel (t : ℝ) : Prop := ∀ u, 𝒮.equation t u = 0 → ∀ y, ∃ (v : SX) (c : RealCoordinateSpace n), y = 𝒮.equationDeriv t u v + ∑ j, c j • N j t u
def completedDomain : Set (ℝ × 𝒮.configScale.CompletedLevel (7 + 1)) :=
  {z | ∃ ε > 0, ∀ u, dist (𝒮.configScale.toCompletedLevel (7 + 1) u) z.2 < ε → u ∈ O}
def completedPerturbation (N : ℝ → SX → SY) (t : ℝ) (x : 𝒮.configScale.CompletedLevel (7 + 1)) : 𝒮.equationScale.CompletedLevel 7 :=
  𝒮.equationScale.inclusion (7 + 1) 7 (𝒮.configScale.smoothExtension 𝒮.equationScale (7 + 1) N t x)
def perturbedSystem {G : Type} [Group G]
    (𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (7 + 1)) (𝒮.equationScale.CompletedLevel 7) (𝒮.infinitesimalScale.CompletedLevel (7 + 2)) (𝒮.sliceScale.CompletedLevel 7) G) (l : RealCoordinateSpace n) :
    ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (7 + 1)) (𝒮.equationScale.CompletedLevel 7) (𝒮.infinitesimalScale.CompletedLevel (7 + 2)) (𝒮.sliceScale.CompletedLevel 7) G :=
  𝒢.withFieldEquation (fun t x => 𝒢.fieldEquation t x - ∑ j, l j • 𝒮.completedPerturbation (N j) t x) (𝒢.domain ∩ 𝒮.completedDomain O)
end ScaledGaugeSliceSystem
open ScaledGaugeSliceSystem ParametrizedGaugeSystem

def IsWellPosedOfHypotheses : Prop := ∀ (SX SY SL SQ SA ST : Type) [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY] [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SQ] [Module ℝ SQ] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST] (𝒮 : ScaledGaugeSliceSystem SX SY SL SQ SA ST), 𝒮.IsAdmissible → 𝒮.IsWellPosed
def OrientationActionTrivialCriterion : Prop := ∀ (SX SY SL SQ SA ST : Type) [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY] [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SQ] [Module ℝ SQ] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST] (𝒮 : ScaledGaugeSliceSystem SX SY SL SQ SA ST), ScaledGaugeSliceSystem.IsWellPosed 𝒮 → ∀ (J : Set ℝ) (G : Type) [Group G] (𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (7 + 1)) (𝒮.equationScale.CompletedLevel 7) (𝒮.infinitesimalScale.CompletedLevel (7 + 2)) (𝒮.sliceScale.CompletedLevel 7) G) (val : G → 𝒮.algebraScale.CompletedLevel (7 + 2)), ScaledGaugeSliceSystem.IsLevelCompletion 𝒮 7 J 𝒢 val → IsOpen J →
  ∀ t, 𝒮.IsComplexOrientableAt t → (∀ x, index (𝒢.deformationOperator t x) = 0) ∧ ∀ g ∈ 𝒮.gaugeGroup, ∀ γ,
  val γ = 𝒮.algebraScale.toCompletedLevel (7 + 2) g → orientationActionSign (𝒢.deformationOperator t 0) (𝒢.configurationAction γ) ((𝒢.equationAction γ).prodCongr (𝒢.gaugeFixingAction γ)) = 1
def PerturbationExtendsToCompletion : Prop := ∀ (SX SY SL SQ SA ST : Type) [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY] [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SQ] [Module ℝ SQ] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST] (𝒮 : ScaledGaugeSliceSystem SX SY SL SQ SA ST), ScaledGaugeSliceSystem.IsWellPosed 𝒮 → ∀ (J : Set ℝ) (G : Type) [Group G] (𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (7 + 1)) (𝒮.equationScale.CompletedLevel 7) (𝒮.infinitesimalScale.CompletedLevel (7 + 2)) (𝒮.sliceScale.CompletedLevel 7) G) (val : G → 𝒮.algebraScale.CompletedLevel (7 + 2)), ScaledGaugeSliceSystem.IsLevelCompletion 𝒮 7 J 𝒢 val → IsOpen J →
  (∀ N DN, 𝒮.IsEquivariantPerturbation N DN → 𝒢.IsEquivariantPerturbation univ (𝒮.completedPerturbation N) ∧
    (∀ t u, 𝒮.completedPerturbation N t (𝒮.configScale.toCompletedLevel (7 + 1) u) = 𝒮.equationScale.toCompletedLevel 7 (N t u)) ∧
    ∀ t u v, ∀ m, 8 ≤ m → fderiv ℝ (𝒮.configScale.smoothExtension 𝒮.equationScale m N t) (𝒮.configScale.toCompletedLevel m u) (𝒮.configScale.toCompletedLevel m v) = 𝒮.equationScale.toCompletedLevel m (DN t u v)) ∧
  ∀ O, 𝒮.IsInvariantOpenDomain O → 𝒢.IsOpenInvariant (𝒮.completedDomain O) ∧ ∀ t u, (t, 𝒮.configScale.toCompletedLevel (7 + 1) u) ∈ 𝒮.completedDomain O ↔ u ∈ O
def PerturbedZeroSmoothModGauge : Prop := ∀ (SX SY SL SQ SA ST : Type) [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY] [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SQ] [Module ℝ SQ] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST] (𝒮 : ScaledGaugeSliceSystem SX SY SL SQ SA ST), ScaledGaugeSliceSystem.IsWellPosed 𝒮 → ∀ (J : Set ℝ) (G : Type) [Group G] (𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (7 + 1)) (𝒮.equationScale.CompletedLevel 7) (𝒮.infinitesimalScale.CompletedLevel (7 + 2)) (𝒮.sliceScale.CompletedLevel 7) G) (val : G → 𝒮.algebraScale.CompletedLevel (7 + 2)), ScaledGaugeSliceSystem.IsLevelCompletion 𝒮 7 J 𝒢 val → IsOpen J →
  ∀ (n : ℕ) (N : Fin n → ℝ → SX → SY) (DN : Fin n → ℝ → SX → SX →ₗ[ℝ] SY) (O : Set SX),
  (∀ j, 𝒮.IsEquivariantPerturbation (N j) (DN j)) → 𝒮.IsInvariantOpenDomain O → ∀ (l : RealCoordinateSpace n) (t : ℝ),
  (∀ u, (t, 𝒮.configScale.toCompletedLevel (7 + 1) u) ∈ (𝒮.perturbedSystem N O 𝒢 l).zeroSet ↔ t ∈ J ∧ 𝒮.IsIrreducible t u ∧ 𝒮.IsPerturbedZero N O t l u) ∧
  ∀ x, (t, x) ∈ (𝒮.perturbedSystem N O 𝒢 l).zeroSet → ∃ γ u, 𝒢.action t γ x = 𝒮.configScale.toCompletedLevel (7 + 1) u ∧
    (t, 𝒮.configScale.toCompletedLevel (7 + 1) u) ∈ (𝒮.perturbedSystem N O 𝒢 l).zeroSet
def PerturbedDeformationKernelSmooth : Prop := ∀ (SX SY SL SQ SA ST : Type) [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY] [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SQ] [Module ℝ SQ] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST] (𝒮 : ScaledGaugeSliceSystem SX SY SL SQ SA ST), ScaledGaugeSliceSystem.IsWellPosed 𝒮 → ∀ (J : Set ℝ) (G : Type) [Group G] (𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (7 + 1)) (𝒮.equationScale.CompletedLevel 7) (𝒮.infinitesimalScale.CompletedLevel (7 + 2)) (𝒮.sliceScale.CompletedLevel 7) G) (val : G → 𝒮.algebraScale.CompletedLevel (7 + 2)), ScaledGaugeSliceSystem.IsLevelCompletion 𝒮 7 J 𝒢 val → IsOpen J →
  ∀ (n : ℕ) (N : Fin n → ℝ → SX → SY) (DN : Fin n → ℝ → SX → SX →ₗ[ℝ] SY) (O : Set SX),
  (∀ j, 𝒮.IsEquivariantPerturbation (N j) (DN j)) → ∀ (l : RealCoordinateSpace n) (t : ℝ) (u : SX),
  (Function.Injective ((𝒮.perturbedSystem N O 𝒢 l).deformationOperator t (𝒮.configScale.toCompletedLevel (7 + 1) u)) ↔ 𝒮.IsPerturbedRegular DN t l u) ∧
  IsFiniteRankLimit ((𝒮.perturbedSystem N O 𝒢 l).deformationOperator t (𝒮.configScale.toCompletedLevel (7 + 1) u) - 𝒢.deformationOperator t (𝒮.configScale.toCompletedLevel (7 + 1) u))
def PerturbedZeroSeqCompact : Prop := ∀ (SX SY SL SQ SA ST : Type) [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY] [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SQ] [Module ℝ SQ] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST] (𝒮 : ScaledGaugeSliceSystem SX SY SL SQ SA ST), ScaledGaugeSliceSystem.IsWellPosed 𝒮 → ∀ (J : Set ℝ) (G : Type) [Group G] (𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (7 + 1)) (𝒮.equationScale.CompletedLevel 7) (𝒮.infinitesimalScale.CompletedLevel (7 + 2)) (𝒮.sliceScale.CompletedLevel 7) G) (val : G → 𝒮.algebraScale.CompletedLevel (7 + 2)), ScaledGaugeSliceSystem.IsLevelCompletion 𝒮 7 J 𝒢 val → IsOpen J →
  ∀ (n : ℕ) (N : Fin n → ℝ → SX → SY) (DN : Fin n → ℝ → SX → SX →ₗ[ℝ] SY) (O : Set SX),
  (∀ j, 𝒮.IsEquivariantPerturbation (N j) (DN j)) → 𝒮.IsInvariantOpenDomain O → (∀ t u, 𝒮.IsIrreducible t u) →
  ∀ (S : Set ℝ) (ε : ℝ), S ⊆ J → 𝒮.IsPerturbedZeroCompact N O S ε →
  ∀ (t : ℕ → ℝ) (l : ℕ → RealCoordinateSpace n) (x : ℕ → 𝒮.configScale.CompletedLevel (7 + 1)) (t₀ : ℝ) (l₀ : RealCoordinateSpace n),
    (∀ i, t i ∈ S ∧ ‖l i‖ < ε ∧ (t i, x i) ∈ (𝒮.perturbedSystem N O 𝒢 (l i)).zeroSet) → t₀ ∈ S →
    Tendsto t atTop (𝓝 t₀) → Tendsto l atTop (𝓝 l₀) →
    ∃ (φ : ℕ → ℕ) (γ : ℕ → G) (x₀ : 𝒮.configScale.CompletedLevel (7 + 1)), StrictMono φ ∧ (t₀, x₀) ∈ (𝒮.perturbedSystem N O 𝒢 l₀).zeroSet ∧
      Tendsto (fun i => 𝒢.action (t (φ i)) (γ i) (x (φ i))) atTop (𝓝 x₀)
def RegularZerosCorrespond : Prop := ∀ (SX SY SL SQ SA ST : Type) [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY] [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SQ] [Module ℝ SQ] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST] (𝒮 : ScaledGaugeSliceSystem SX SY SL SQ SA ST), ScaledGaugeSliceSystem.IsWellPosed 𝒮 → ∀ (J : Set ℝ) (G : Type) [Group G] (𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (7 + 1)) (𝒮.equationScale.CompletedLevel 7) (𝒮.infinitesimalScale.CompletedLevel (7 + 2)) (𝒮.sliceScale.CompletedLevel 7) G) (val : G → 𝒮.algebraScale.CompletedLevel (7 + 2)), ScaledGaugeSliceSystem.IsLevelCompletion 𝒮 7 J 𝒢 val → IsOpen J →
  ∀ (n : ℕ) (N : Fin n → ℝ → SX → SY) (DN : Fin n → ℝ → SX → SX →ₗ[ℝ] SY) (O : Set SX),
  (∀ j, 𝒮.IsEquivariantPerturbation (N j) (DN j)) → 𝒮.IsInvariantOpenDomain O → (∀ t u, 𝒮.IsIrreducible t u) →
  ∀ t ∈ J, (∀ x, index (𝒢.deformationOperator t x) = 0) → ∀ l : RealCoordinateSpace n,
  ((𝒮.perturbedSystem N O 𝒢 l).IsRegularAt t → ∃ m u, 𝒮.IsRegularZeroEnumeration N DN O t l m u) ∧
  ∀ m u, 𝒮.IsRegularZeroEnumeration N DN O t l m u →
    (∀ i, (t, 𝒮.configScale.toCompletedLevel (7 + 1) (u i)) ∈ (𝒮.perturbedSystem N O 𝒢 l).zeroSet ∧
      Function.Surjective ((𝒮.perturbedSystem N O 𝒢 l).linearizedEquation t (𝒮.configScale.toCompletedLevel (7 + 1) (u i)))) ∧
    (∀ i j γ, 𝒮.configScale.toCompletedLevel (7 + 1) (u j) = 𝒢.action t γ (𝒮.configScale.toCompletedLevel (7 + 1) (u i)) → i = j) ∧
    ∀ y, (t, y) ∈ (𝒮.perturbedSystem N O 𝒢 l).zeroSet → ∃ i γ, y = 𝒢.action t γ (𝒮.configScale.toCompletedLevel (7 + 1) (u i))
def ExistsOrientedCompletion : Prop := ∀ (SX SY SL SQ SA ST : Type) [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY] [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SQ] [Module ℝ SQ] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST] (𝒮 : ScaledGaugeSliceSystem SX SY SL SQ SA ST), 𝒮.IsAdmissible → 𝒮.IsWellPosed ∧ SecondCountableTopology (𝒮.configScale.CompletedLevel (7 + 1)) ∧
  ∃ (G : Type) (_ : Group G) (𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (7 + 1)) (𝒮.equationScale.CompletedLevel 7) (𝒮.infinitesimalScale.CompletedLevel (7 + 2)) (𝒮.sliceScale.CompletedLevel 7) G)
    (val : G → 𝒮.algebraScale.CompletedLevel (7 + 2)) (R : ℝ → 𝒮.configScale.CompletedLevel (7 + 1) →L[ℝ] (𝒮.equationScale.CompletedLevel 7 × 𝒮.sliceScale.CompletedLevel 7) × RealCoordinateSpace 0),
    𝒮.IsLevelCompletion 7 (Ioo (-1) 2) 𝒢 val ∧ 𝒢.IsOrientedIndexZero R ∧ ∀ t x, index (𝒢.deformationOperator t x) = 0
def AeSmallPerturbationRegular : Prop := ∀ (X Y L L' G : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G] (𝒢 : ParametrizedGaugeSystem X Y L L' G),
  ∀ R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0, 𝒢.IsOrientedIndexZero R → SecondCountableTopology X →
  ∀ (t ε : ℝ) (n : ℕ) (σ : Fin n → ℝ → X → Y) (O : Set (ℝ × X)), 𝒢.IsOpenInvariant O → O ⊆ 𝒢.domain →
  (∀ j, 𝒢.IsEquivariantPerturbation O (σ j)) → 0 < ε →
  (∀ (x : ℕ → X) (l : ℕ → RealCoordinateSpace n) (l₀ : RealCoordinateSpace n), (∀ i, (t, x i) ∈ O ∧ ‖l i‖ < ε ∧
    𝒢.fieldEquation t (x i) = ∑ j, l i j • σ j t (x i)) → Tendsto l atTop (𝓝 l₀) → ‖l₀‖ < ε →
    ∃ (φ : ℕ → ℕ) (g : ℕ → G) (x₀ : X), StrictMono φ ∧ (t, x₀) ∈ O ∧
      Tendsto (fun i => 𝒢.action t (g i) (x (φ i))) atTop (𝓝 x₀)) →
  (∀ x, (t, x) ∈ O → 𝒢.fieldEquation t x = 0 → ∀ y, ∃ (v : X) (c : RealCoordinateSpace n), y = 𝒢.linearizedEquation t x v + ∑ j, c j • σ j t x) →
  ∃ ε' > 0, ∀ᵐ l : RealCoordinateSpace n, ‖l‖ < ε' →
    (𝒢.withFieldEquation (fun t x => 𝒢.fieldEquation t x - ∑ j, l j • σ j t x) O).IsRegularAt t
def FiniteSubfamilySpans : Prop := ∀ (X Y L L' G : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G] (𝒢 : ParametrizedGaugeSystem X Y L L' G),
  𝒢.IsAdmissible → ∀ (t : ℝ) (α : Type) (σ : α → ℝ → X → Y), IsCompact (𝒢.orbitZeroSetOn {t}) →
  (∀ a, 𝒢.IsEquivariantPerturbation 𝒢.domain (σ a)) →
  (∀ x, (t, x) ∈ 𝒢.zeroSet → ∃ (γ : G) (n : ℕ) (a : Fin n → α), ∀ y, ∃ (v : X) (c : RealCoordinateSpace n),
    y = 𝒢.linearizedEquation t (𝒢.action t γ x) v + ∑ j, c j • σ (a j) t (𝒢.action t γ x)) →
  ∃ (n : ℕ) (a : Fin n → α), ∀ x, (t, x) ∈ 𝒢.zeroSet → ∀ y, ∃ (v : X) (c : RealCoordinateSpace n),
    y = 𝒢.linearizedEquation t x v + ∑ j, c j • σ (a j) t x
def SpanningSmoothIffCompleted : Prop := ∀ (SX SY SL SQ SA ST : Type) [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY] [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SQ] [Module ℝ SQ] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST] (𝒮 : ScaledGaugeSliceSystem SX SY SL SQ SA ST), ScaledGaugeSliceSystem.IsWellPosed 𝒮 → ∀ (J : Set ℝ) (G : Type) [Group G] (𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (7 + 1)) (𝒮.equationScale.CompletedLevel 7) (𝒮.infinitesimalScale.CompletedLevel (7 + 2)) (𝒮.sliceScale.CompletedLevel 7) G) (val : G → 𝒮.algebraScale.CompletedLevel (7 + 2)), ScaledGaugeSliceSystem.IsLevelCompletion 𝒮 7 J 𝒢 val → IsOpen J →
  ∀ t ∈ J, ∀ u, 𝒮.equation t u = 0 → 𝒮.IsIrreducible t u →
  (∀ (n : ℕ) (w : Fin n → SY), (∀ y, ∃ (v : SX) (c : RealCoordinateSpace n), y = 𝒮.equationDeriv t u v + ∑ j, c j • w j) ↔
    ∀ y, ∃ (v : 𝒮.configScale.CompletedLevel (7 + 1)) (c : RealCoordinateSpace n),
      y = 𝒢.linearizedEquation t (𝒮.configScale.toCompletedLevel (7 + 1) u) v + ∑ j, c j • 𝒮.equationScale.toCompletedLevel 7 (w j)) ∧
  (𝒮.IsEllipticAt t u → ∀ (α : Type) (w : α → SY),
    (∀ y, (∀ v, 𝒮.equationScale.innerForm 0 (𝒮.equationDeriv t u v) y = 0) → (∀ a, 𝒮.equationScale.innerForm 0 (w a) y = 0) → y = 0) →
    ∃ (n : ℕ) (a : Fin n → α), ∀ y, ∃ (v : SX) (c : RealCoordinateSpace n), y = 𝒮.equationDeriv t u v + ∑ j, c j • w (a j))

def ZeroCountParityConstantOnPath : Prop := ∀ (SX SY SL SQ SA ST : Type) [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY] [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SQ] [Module ℝ SQ] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST] (𝒮 : ScaledGaugeSliceSystem SX SY SL SQ SA ST), 𝒮.IsAdmissible → 𝒮.IsUnperturbedZeroCompact (Icc 0 1) → ∃ d : ℝ → ℤ, d 0 = d 1 ∧ ∀ t ∈ Icc (0 : ℝ) 1,
  ∀ (n : ℕ) (N : Fin n → ℝ → SX → SY) (DN : Fin n → ℝ → SX → SX →ₗ[ℝ] SY) (O : Set SX),
  ∀ ε, 𝒮.IsAdmissiblePerturbationData N DN O t ε → ∀ l : RealCoordinateSpace n, ‖l‖ < ε → ∀ m u, 𝒮.IsRegularZeroEnumeration N DN O t l m u → (d t : ZMod 2) = m
def ExistsFiniteSpanningPerturbations : Prop := ∀ (SX SY SL SQ SA ST : Type) [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY] [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SQ] [Module ℝ SQ] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST] (𝒮 : ScaledGaugeSliceSystem SX SY SL SQ SA ST), 𝒮.IsAdmissible → ∀ t ∈ Icc (0 : ℝ) 1, 𝒮.IsUnperturbedZeroCompact {t} →
  ∀ (α : Type) (N : α → ℝ → SX → SY) (DN : α → ℝ → SX → SX →ₗ[ℝ] SY), (∀ a, 𝒮.IsEquivariantPerturbation (N a) (DN a)) →
  (∀ u, 𝒮.equation t u = 0 → ∀ y, (∀ v, 𝒮.equationScale.innerForm 0 (𝒮.equationDeriv t u v) y = 0) → (∀ a, 𝒮.equationScale.innerForm 0 (N a t u) y = 0) → y = 0) →
  ∃ (n : ℕ) (a : Fin n → α), 𝒮.PerturbationsSpanCokernel (fun j => N (a j)) t
def GenericPerturbedZerosRegular : Prop := ∀ (SX SY SL SQ SA ST : Type) [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY] [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SQ] [Module ℝ SQ] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST] (𝒮 : ScaledGaugeSliceSystem SX SY SL SQ SA ST), 𝒮.IsAdmissible → ∀ t ∈ Icc (0 : ℝ) 1,
  ∀ (n : ℕ) (N : Fin n → ℝ → SX → SY) (DN : Fin n → ℝ → SX → SX →ₗ[ℝ] SY) (O : Set SX),
  ∀ ε, 𝒮.IsAdmissiblePerturbationData N DN O t ε → 𝒮.PerturbationsSpanCokernel N t →
  ∃ ε' > 0, ∀ᵐ l : RealCoordinateSpace n, ‖l‖ < ε' → ∃ m u, 𝒮.IsRegularZeroEnumeration N DN O t l m u
end MonopoleEquations
