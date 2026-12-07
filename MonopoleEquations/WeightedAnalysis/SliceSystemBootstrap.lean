import MonopoleEquations.WeightedAnalysis.SliceCompletion
import MonopoleEquations.WeightedAnalysis.OrderZeroPerturbationLifting
import MonopoleEquations.WeightedAnalysis.InvertibleIndexRegularity
open scoped Topology
noncomputable section
namespace MonopoleEquations
namespace GaugeFixedEquationRegularity
open InnerProductScale

variable {SX SY SL SU SA ST : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SU] [Module ℝ SU] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST]
  (𝒮 : ScaledGaugeSliceSystem SX SY SL SU SA ST)

theorem continuousExtension_succ_eq_inclusion_comp_of_isOrderZero (hS : ContinuousExtensionProperties) {S S' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S']
    [Module ℝ S'] (σ : InnerProductScale S) (σ' : InnerProductScale S') {K : S →ₗ[ℝ] S'} (h : IsOrderZero σ σ' K) (m : ℕ) :
    σ.continuousExtension σ' (m + 1) m K = σ'.inclusion (m + 1) m ∘L σ.continuousExtension σ' (m + 1) (m + 1) K :=
  ContinuousLinearMap.ext fun x => continuousExtension_eq_inclusion_of_isOrderZero hS σ σ' h m x

theorem isFiniteRankLimit_continuousExtension_succ_of_isOrderZero (hS : ContinuousExtensionProperties) (hI : InclusionProperties) (hC : ApproximableIsClosedIdeal) {S S' : Type} [AddCommGroup S]
    [Module ℝ S] [AddCommGroup S'] [Module ℝ S'] (σ : InnerProductScale S) (σ' : InnerProductScale S') (hg : σ'.IsAdmissible)
    {K : S →ₗ[ℝ] S'} (h : IsOrderZero σ σ' K) (m : ℕ) : IsFiniteRankLimit (σ.continuousExtension σ' (m + 1) m K) := by
  rw [continuousExtension_succ_eq_inclusion_comp_of_isOrderZero hS σ σ' h m]
  exact (hC (σ.CompletedLevel (m + 1)) (σ'.CompletedLevel (m + 1)) (σ'.CompletedLevel m)).2.2.2.2.2.1 _ _ ((hI S' σ').2.1 hg.hasCompactEmbedding (m + 1) m (Nat.lt_succ_self m))

theorem isFiniteIndex_continuousExtension_prod (hS : ContinuousExtensionProperties) (hI : InclusionProperties) (hC : ApproximableIsClosedIdeal) (hIS : IndexStability) (hV : 𝒮.IsWellPosed)
    (k : ℕ) (t : ℝ) (u : SX) :
    IsFiniteIndex ((𝒮.configScale.continuousExtension 𝒮.equationScale (k + 1) k (𝒮.equationDeriv t u)).prod (𝒮.configScale.continuousExtension 𝒮.sliceScale (k + 1) k (𝒮.gaugeFixing t u))) := by
  have hDF : 𝒮.equationDeriv t u = 𝒮.equationLinear t + (𝒮.equationQuadratic t u + (𝒮.equationQuadratic t).flip u) := add_assoc (𝒮.equationLinear t) _ _
  have hδe : 𝒮.gaugeFixing t u = 𝒮.gaugeFixingLinear t + 𝒮.gaugeFixingQuadratic t u := rfl
  have oY : IsOrderZero 𝒮.configScale 𝒮.equationScale (𝒮.equationQuadratic t u + (𝒮.equationQuadratic t).flip u) :=
    isOrderZero_add hS _ _ (isOrderZero_equationQuadratic 𝒮 hV t u) (isOrderZero_equationQuadratic_flip 𝒮 hV t u)
  have eY := (continuousExtension_add hS _ _ (isBoundedLinear_equationLinear 𝒮 hV t k) (isBoundedLinear_mono hS _ _ (oY (k + 1)) le_rfl (Nat.le_succ k))).2
  have eL := (continuousExtension_add hS _ _ (isBoundedLinear_gaugeFixingLinear 𝒮 hV t k)
    (isBoundedLinear_mono hS _ _ (isOrderZero_gaugeFixingQuadratic 𝒮 hV t u (k + 1)) le_rfl (Nat.le_succ k))).2
  have hK : IsFiniteRankLimit ((𝒮.configScale.continuousExtension 𝒮.equationScale (k + 1) k (𝒮.equationQuadratic t u + (𝒮.equationQuadratic t).flip u)).prod
      (𝒮.configScale.continuousExtension 𝒮.sliceScale (k + 1) k (𝒮.gaugeFixingQuadratic t u))) :=
    (hC (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) (𝒮.sliceScale.CompletedLevel k)).2.2.2.2.2.2.1 _ _ (isFiniteRankLimit_continuousExtension_succ_of_isOrderZero hS hI hC _ _ hV.isAdmissible_equation oY k)
      (isFiniteRankLimit_continuousExtension_succ_of_isOrderZero hS hI hC _ _ hV.isAdmissible_gaugeFixing (isOrderZero_gaugeFixingQuadratic 𝒮 hV t u) k)
  have := ((hIS (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k × 𝒮.sliceScale.CompletedLevel k) _ (hV.isFiniteIndex_linearization t k)).2.1 _
    ((hC (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k × 𝒮.sliceScale.CompletedLevel k) (𝒮.equationScale.CompletedLevel k)).2.2.2.2.2.2.2.1 _ hK)).1
  convert this using 1
  rw [hDF, hδe, eY, eL]
  ext x <;> simp

end GaugeFixedEquationRegularity
open GaugeFixedEquationRegularity

theorem sliceSystemBootstrap_holds [Fact ContinuousExtensionProperties] [Fact InclusionProperties] [Fact IndexStability] [Fact ApproximableIsClosedIdeal] : SliceSystemBootstrap := by
  have hS : ContinuousExtensionProperties := Fact.out
  have hI : InclusionProperties := Fact.out
  have hIS : IndexStability := Fact.out
  have hC : ApproximableIsClosedIdeal := Fact.out
  intro SX SY SL SU SA ST _ _ _ _ _ _ _ _ _ _ _ _ 𝒮 hV k hk J
  refine ⟨fun t w x y z hy hz => exists_lift_of_equation_gaugeFixing 𝒮 hS hV (by omega) t w x y z hy hz,
    fun t w x y z hy hz => exists_toCompletedLevel_eq_of_equation_gaugeFixing 𝒮 hS hI hV (by omega) t w x y z hy hz, fun t u => ?_⟩
  have hDF : 𝒮.equationDeriv t u = 𝒮.equationLinear t + (𝒮.equationQuadratic t u + (𝒮.equationQuadratic t).flip u) := add_assoc (𝒮.equationLinear t) _ _
  have oY : IsOrderZero 𝒮.configScale 𝒮.equationScale (𝒮.equationQuadratic t u + (𝒮.equationQuadratic t).flip u) :=
    isOrderZero_add hS _ _ (isOrderZero_equationQuadratic 𝒮 hV t u) (isOrderZero_equationQuadratic_flip 𝒮 hV t u)
  have bY : 𝒮.configScale.IsBoundedLinear 𝒮.equationScale (k + 1) k (𝒮.equationDeriv t u) := hDF ▸ isBoundedLinear_add_of_isOrderZero hS _ _ (isBoundedLinear_equationLinear 𝒮 hV t k) oY
  have bL : 𝒮.configScale.IsBoundedLinear 𝒮.sliceScale (k + 1) k (𝒮.gaugeFixing t u) := isBoundedLinear_add_of_isOrderZero hS _ _ (isBoundedLinear_gaugeFixingLinear 𝒮 hV t k) (isOrderZero_gaugeFixingQuadratic 𝒮 hV t u)
  have h3a := exists_toCompletedLevel_eq_of_equationDeriv_gaugeFixing 𝒮 hS hI hV k t u
  refine ⟨h3a, isInvertible_surjective_index_eq_of_regular _ ((𝒮.equationDeriv t u).prod (𝒮.gaugeFixing t u)) (𝒮.configScale.toCompletedLevel (k + 1))
    ((𝒮.equationScale.toCompletedLevel k).prodMap (𝒮.sliceScale.toCompletedLevel k)) (toCompletedLevel_injective hS _ _) ?_ ?_ ?_ ?_ (isFiniteIndex_continuousExtension_prod 𝒮 hS hI hC hIS hV k t u)⟩
  · rw [LinearMap.coe_prodMap]
    exact (toCompletedLevel_injective hS _ _).prodMap (toCompletedLevel_injective hS _ _)
  · rw [LinearMap.coe_prodMap]
    exact (denseRange_toCompletedLevel hS _ _).prodMap (denseRange_toCompletedLevel hS _ _)
  · intro v
    simp [continuousExtension_toCompletedLevel hS _ _ bY, continuousExtension_toCompletedLevel hS _ _ bL]
  · rintro x ⟨y, z⟩ h
    simp only [ContinuousLinearMap.prod_apply, LinearMap.prodMap_apply, Prod.mk.injEq] at h
    exact h3a x y z h.1 h.2

instance instFactSliceSystemBootstrap
    [Fact ContinuousExtensionProperties] [Fact InclusionProperties] [Fact IndexStability] [Fact ApproximableIsClosedIdeal] : Fact SliceSystemBootstrap :=
  ⟨sliceSystemBootstrap_holds⟩

end MonopoleEquations
