import MonopoleEquations.ThickenedFiniteIndexSystems.LevelCompletion
import MonopoleEquations.ThickenedFiniteIndexSystems.OrderZeroPerturbations
import MonopoleEquations.ThickenedFiniteIndexSystems.InvertibilityFromRegularity
open scoped Topology
noncomputable section
namespace MonopoleEquations
namespace SliceEquationRegularity
open InnerProductScale

variable {SX SY SL SA ST : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST]
  (𝒮 : ScaledGaugeSystem SX SY SL SA ST)

theorem continuousExtension_eq_inclusion_comp_of_isOrderZero (hS : ContinuousExtensionProperties) {S S' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S']
    [Module ℝ S'] (σ : InnerProductScale S) (σ' : InnerProductScale S') {K : S →ₗ[ℝ] S'} (h : IsOrderZero σ σ' K) (m : ℕ) :
    σ.continuousExtension σ' (m + 1) m K = σ'.inclusion (m + 1) m ∘L σ.continuousExtension σ' (m + 1) (m + 1) K :=
  ContinuousLinearMap.ext fun x => continuousExtension_lowerLevel_of_isOrderZero hS σ σ' h m x

theorem isFiniteRankLimit_continuousExtension_of_isOrderZero (hS : ContinuousExtensionProperties) (hI : InclusionProperties) (hC : ApproximableIsClosedIdeal) {S S' : Type} [AddCommGroup S]
    [Module ℝ S] [AddCommGroup S'] [Module ℝ S'] (σ : InnerProductScale S) (σ' : InnerProductScale S') (hg : σ'.IsAdmissible)
    {K : S →ₗ[ℝ] S'} (h : IsOrderZero σ σ' K) (m : ℕ) : IsFiniteRankLimit (σ.continuousExtension σ' (m + 1) m K) := by
  rw [continuousExtension_eq_inclusion_comp_of_isOrderZero hS σ σ' h m]
  exact (hC (σ.CompletedLevel (m + 1)) (σ'.CompletedLevel (m + 1)) (σ'.CompletedLevel m)).2.2.2.2.2.1 _ _ ((hI S' σ').2.1 hg.hasCompactEmbedding (m + 1) m (Nat.lt_succ_self m))

theorem isFiniteIndex_linearizedEquation_prod_sliceOperator (hS : ContinuousExtensionProperties) (hI : InclusionProperties) (hC : ApproximableIsClosedIdeal) (hIS : IndexStability) (hV : 𝒮.IsAdmissible)
    (k : ℕ) (t : ℝ) (u : SX) :
    IsFiniteIndex ((𝒮.configScale.continuousExtension 𝒮.equationScale (k + 1) k (𝒮.linearizedEquation t u)).prod (𝒮.configScale.continuousExtension 𝒮.infinitesimalScale (k + 1) k (𝒮.sliceOperator t u))) := by
  have hDF : 𝒮.linearizedEquation t u = 𝒮.linearTerm t + (𝒮.quadraticTerm t u + (𝒮.quadraticTerm t).flip u) := add_assoc (𝒮.linearTerm t) _ _
  have hδe : 𝒮.sliceOperator t u = 𝒮.sliceBaseOperator t + 𝒮.sliceCorrection u := rfl
  have oY : IsOrderZero 𝒮.configScale 𝒮.equationScale (𝒮.quadraticTerm t u + (𝒮.quadraticTerm t).flip u) :=
    isOrderZero_add_of_isOrderZero hS _ _ (isOrderZero_quadraticTerm_apply 𝒮 hV t u) (isOrderZero_quadraticTerm_flip_apply 𝒮 hV t u)
  have eY := (isBounded_add_and_continuousExtension_add hS _ _ (isBoundedLinear_linearTerm 𝒮 hV t k) (isBoundedLinear_mono hS _ _ (oY (k + 1)) le_rfl (Nat.le_succ k))).2
  have eL := (isBounded_add_and_continuousExtension_add hS _ _ (isBoundedLinear_sliceBaseOperator 𝒮 hV t k)
    (isBoundedLinear_mono hS _ _ (isOrderZero_sliceCorrection 𝒮 hV u (k + 1)) le_rfl (Nat.le_succ k))).2
  have hK : IsFiniteRankLimit ((𝒮.configScale.continuousExtension 𝒮.equationScale (k + 1) k (𝒮.quadraticTerm t u + (𝒮.quadraticTerm t).flip u)).prod
      (𝒮.configScale.continuousExtension 𝒮.infinitesimalScale (k + 1) k (𝒮.sliceCorrection u))) :=
    (hC (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) (𝒮.infinitesimalScale.CompletedLevel k)).2.2.2.2.2.2.1 _ _ (isFiniteRankLimit_continuousExtension_of_isOrderZero hS hI hC _ _ hV.equation_isAdmissible oY k)
      (isFiniteRankLimit_continuousExtension_of_isOrderZero hS hI hC _ _ hV.infinitesimalGauge_isAdmissible (isOrderZero_sliceCorrection 𝒮 hV u) k)
  have := ((hIS (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k × 𝒮.infinitesimalScale.CompletedLevel k) _ (hV.isFiniteIndex_linearization t k)).2.1 _
    ((hC (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k × 𝒮.infinitesimalScale.CompletedLevel k) (𝒮.equationScale.CompletedLevel k)).2.2.2.2.2.2.2.1 _ hK)).1
  convert this using 1
  rw [hDF, hδe, eY, eL]
  ext x <;> simp

end SliceEquationRegularity
open SliceEquationRegularity

theorem ellipticRegularityBootstrap_holds [Fact ContinuousExtensionProperties] [Fact InclusionProperties] [Fact IndexStability] [Fact ApproximableIsClosedIdeal] : EllipticRegularityBootstrap := by
  have hS : ContinuousExtensionProperties := Fact.out
  have hI : InclusionProperties := Fact.out
  have hIS : IndexStability := Fact.out
  have hC : ApproximableIsClosedIdeal := Fact.out
  intro SX SY SL SA ST _ _ _ _ _ _ _ _ _ _ 𝒮 hV k hk J
  refine ⟨fun t w x y z hy hz => exists_inclusion_eq_of_nonlinear_eq 𝒮 hS hV (by omega) t w x y z hy hz,
    fun t w x y z hy hz => exists_toCompletedLevel_eq_of_nonlinear_eq 𝒮 hS hI hV (by omega) t w x y z hy hz, fun t u => ?_⟩
  have hDF : 𝒮.linearizedEquation t u = 𝒮.linearTerm t + (𝒮.quadraticTerm t u + (𝒮.quadraticTerm t).flip u) := add_assoc (𝒮.linearTerm t) _ _
  have oY : IsOrderZero 𝒮.configScale 𝒮.equationScale (𝒮.quadraticTerm t u + (𝒮.quadraticTerm t).flip u) :=
    isOrderZero_add_of_isOrderZero hS _ _ (isOrderZero_quadraticTerm_apply 𝒮 hV t u) (isOrderZero_quadraticTerm_flip_apply 𝒮 hV t u)
  have bY : 𝒮.configScale.IsBoundedLinear 𝒮.equationScale (k + 1) k (𝒮.linearizedEquation t u) := hDF ▸ isBoundedLinear_add_of_isOrderZero hS _ _ (isBoundedLinear_linearTerm 𝒮 hV t k) oY
  have bL : 𝒮.configScale.IsBoundedLinear 𝒮.infinitesimalScale (k + 1) k (𝒮.sliceOperator t u) := isBoundedLinear_add_of_isOrderZero hS _ _ (isBoundedLinear_sliceBaseOperator 𝒮 hV t k) (isOrderZero_sliceCorrection 𝒮 hV u)
  have h3a := exists_toCompletedLevel_eq_of_linearizedEquation_eq 𝒮 hS hI hV k t u
  refine ⟨h3a, isInvertible_iff_bijective_and_index_eq_of_regularity _ ((𝒮.linearizedEquation t u).prod (𝒮.sliceOperator t u)) (𝒮.configScale.toCompletedLevel (k + 1))
    ((𝒮.equationScale.toCompletedLevel k).prodMap (𝒮.infinitesimalScale.toCompletedLevel k)) (injective_toCompletedLevel hS _ _) ?_ ?_ ?_ ?_ (isFiniteIndex_linearizedEquation_prod_sliceOperator 𝒮 hS hI hC hIS hV k t u)⟩
  · rw [LinearMap.coe_prodMap]
    exact (injective_toCompletedLevel hS _ _).prodMap (injective_toCompletedLevel hS _ _)
  · rw [LinearMap.coe_prodMap]
    exact (denseRange_toCompletedLevel hS _ _).prodMap (denseRange_toCompletedLevel hS _ _)
  · intro v
    simp [continuousExtension_toCompletedLevel_apply hS _ _ bY, continuousExtension_toCompletedLevel_apply hS _ _ bL]
  · rintro x ⟨y, z⟩ h
    simp only [ContinuousLinearMap.prod_apply, LinearMap.prodMap_apply, Prod.mk.injEq] at h
    exact h3a x y z h.1 h.2

instance instFactEllipticRegularityBootstrap
    [Fact ContinuousExtensionProperties] [Fact InclusionProperties] [Fact IndexStability] [Fact ApproximableIsClosedIdeal] : Fact EllipticRegularityBootstrap :=
  ⟨ellipticRegularityBootstrap_holds⟩

end MonopoleEquations
