import MonopoleEquations.ThickenedFiniteIndexSystems.ScaledGaugeSystem
import MonopoleEquations.ThickenedFiniteIndexSystems.EquivariantPerturbation
import MonopoleEquations.SectionSpacesAndFibreAlgebras.RelativeSignFiniteRankLimit
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace RealizationDegreeSign

section
variable {S S' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']

theorem continuousExtension_apply_toCompletedLevel (hE : ContinuousExtensionProperties) (σ : InnerProductScale S) (σ' : InnerProductScale S') (j k : ℕ) (P : S →ₗ[ℝ] S')
    (hP : σ.IsBoundedLinear σ' j k P) (u : S) : σ.continuousExtension σ' j k P (σ.toCompletedLevel j u) = σ'.toCompletedLevel k (P u) :=
  (hE S σ S' σ' j k).2.2.2.2.2.2.2.1 P hP u

theorem inclusion_apply_toCompletedLevel (hE : ContinuousExtensionProperties) (σ : InnerProductScale S) (j k : ℕ) (h : k ≤ j) (u : S) :
    σ.inclusion j k (σ.toCompletedLevel j u) = σ.toCompletedLevel k u :=
  ((hE S σ S σ j k).2.2.2.2.2.1 h).1 u

theorem neg_inclusion_comp_apply_of_eq (hE : ContinuousExtensionProperties) (σ : InnerProductScale S) {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f' : E →L[ℝ] σ.CompletedLevel (7 + 1)) (x : E) (y : S) (h : f' x = σ.toCompletedLevel (7 + 1) y) :
    (-((σ.inclusion (7 + 1) 7) ∘L f')) x = -(σ.toCompletedLevel 7 y) := by
  rw [ContinuousLinearMap.neg_apply, ContinuousLinearMap.comp_apply, h, inclusion_apply_toCompletedLevel hE σ _ _ (by norm_num)]

theorem equiv_toCompletedLevel_eq_prod {SW SY SL : Type} [AddCommGroup SW] [Module ℝ SW] [AddCommGroup SY] [Module ℝ SY]
    [AddCommGroup SL] [Module ℝ SL] (hE : ContinuousExtensionProperties) (σW : InnerProductScale SW) (σY : InnerProductScale SY) (σL : InnerProductScale SL)
    (pY : SW →ₗ[ℝ] SY) (pL : SW →ₗ[ℝ] SL) (hbY : σW.IsBoundedLinear σY 7 7 pY) (hbL : σW.IsBoundedLinear σL 7 7 pL)
    (e : σW.CompletedLevel 7 ≃L[ℝ] (σY.CompletedLevel 7 × σL.CompletedLevel 7)) (he : ∀ x, e x = (σW.continuousExtension σY 7 7 pY x, σW.continuousExtension σL 7 7 pL x))
    (w : SW) : e (σW.toCompletedLevel 7 w) = (σY.toCompletedLevel 7 (pY w), σL.toCompletedLevel 7 (pL w)) := by
  rw [he, continuousExtension_apply_toCompletedLevel hE _ _ _ _ _ hbY, continuousExtension_apply_toCompletedLevel hE _ _ _ _ _ hbL]

theorem eq_equiv_comp_continuousExtension {SW : Type} [AddCommGroup SW] [Module ℝ SW] (hE : ContinuousExtensionProperties) (σ : InnerProductScale S)
    (σW : InnerProductScale SW) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : σ.CompletedLevel (7 + 1) →L[ℝ] F) (e : σW.CompletedLevel 7 ≃L[ℝ] F) (TN : S →ₗ[ℝ] SW)
    (h : ∀ v, A (σ.toCompletedLevel (7 + 1) v) = e (σW.toCompletedLevel 7 (TN v))) :
    A = (e : σW.CompletedLevel 7 →L[ℝ] F) ∘L σ.continuousExtension σW (7 + 1) 7 TN := by
  have h10 := (hE S σ SW σW (7 + 1) 7).2.2.2.2.2.2.2.2.2.1 TN
    ((e.symm : F →L[ℝ] σW.CompletedLevel 7) ∘L A) (fun v => by simp [h v])
  rw [h10.2]
  ext x
  simp
end

section
variable {SX SY SL SA ST : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST]
  (𝒮 : ScaledGaugeSystem SX SY SL SA ST) {J : Set ℝ} {G : Type} [Group G]
  {𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (7 + 1)) (𝒮.equationScale.CompletedLevel 7) (𝒮.infinitesimalScale.CompletedLevel (7 + 2)) (𝒮.infinitesimalScale.CompletedLevel 7) G} {val : G → 𝒮.algebraScale.CompletedLevel (7 + 2)}

theorem differentiableAt_fieldEquation (hR : 𝒮.IsLevelCompletion 7 J 𝒢 val) (t : ℝ) (x : 𝒮.configScale.CompletedLevel (7 + 1)) :
    DifferentiableAt ℝ (𝒢.fieldEquation t) x :=
  (((differentiableAt_const _).add (ContinuousLinearMap.differentiableAt _)).add
      ((ContinuousLinearMap.differentiableAt _).clm_apply differentiableAt_id)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall (fun y => hR.fieldEquation_eq t y))

theorem deformationOperator_withFieldEquation_add_apply (hE : ContinuousExtensionProperties) (hR : 𝒮.IsLevelCompletion 7 J 𝒢 val) (p : ℝ → 𝒮.configScale.CompletedLevel (7 + 1) → 𝒮.equationScale.CompletedLevel 7)
    (O : Set (ℝ × 𝒮.configScale.CompletedLevel (7 + 1))) (t : ℝ) (u v : SX) (p' : 𝒮.configScale.CompletedLevel (7 + 1) →L[ℝ] 𝒮.equationScale.CompletedLevel 7)
    (hp : HasFDerivAt (p t) p' (𝒮.configScale.toCompletedLevel (7 + 1) u))
    (hBDF : 𝒮.configScale.IsBoundedLinear 𝒮.equationScale (7 + 1) 7 (𝒮.linearizedEquation t u)) (hBδ : 𝒮.configScale.IsBoundedLinear 𝒮.infinitesimalScale (7 + 1) 7 (𝒮.sliceOperator t u))
    (hDF : 𝒢.linearizedEquation t (𝒮.configScale.toCompletedLevel (7 + 1) u) = 𝒮.configScale.continuousExtension 𝒮.equationScale (7 + 1) 7 (𝒮.linearizedEquation t u))
    (hδ : 𝒢.gaugeFixing t (𝒮.configScale.toCompletedLevel (7 + 1) u) = 𝒮.configScale.continuousExtension 𝒮.infinitesimalScale (7 + 1) 7 (𝒮.sliceOperator t u))
    (y : SY) (hy : p' (𝒮.configScale.toCompletedLevel (7 + 1) v) = -(𝒮.equationScale.toCompletedLevel 7 y)) :
    (𝒢.withFieldEquation (fun t x => 𝒢.fieldEquation t x + p t x) O).deformationOperator t (𝒮.configScale.toCompletedLevel (7 + 1) u) (𝒮.configScale.toCompletedLevel (7 + 1) v) =
      (𝒮.equationScale.toCompletedLevel 7 (𝒮.linearizedEquation t u v - y), 𝒮.infinitesimalScale.toCompletedLevel 7 (𝒮.sliceOperator t u v)) := by
  have h : HasFDerivAt (fun x => 𝒢.fieldEquation t x + p t x) (𝒢.linearizedEquation t (𝒮.configScale.toCompletedLevel (7 + 1) u) + p')
      (𝒮.configScale.toCompletedLevel (7 + 1) u) := (differentiableAt_fieldEquation 𝒮 hR t _).hasFDerivAt.add hp
  show ((fderiv ℝ (fun x => 𝒢.fieldEquation t x + p t x) (𝒮.configScale.toCompletedLevel (7 + 1) u)).prod
    (𝒢.gaugeFixing t (𝒮.configScale.toCompletedLevel (7 + 1) u))) (𝒮.configScale.toCompletedLevel (7 + 1) v) = _
  rw [h.fderiv, ContinuousLinearMap.prod_apply, ContinuousLinearMap.add_apply, hy, hDF, hδ,
    continuousExtension_apply_toCompletedLevel hE _ _ _ _ _ hBDF, continuousExtension_apply_toCompletedLevel hE _ _ _ _ _ hBδ, map_sub, sub_eq_add_neg]

theorem deformationOperator_withFieldEquation_add (hR : 𝒮.IsLevelCompletion 7 J 𝒢 val) (p : ℝ → 𝒮.configScale.CompletedLevel (7 + 1) → 𝒮.equationScale.CompletedLevel 7)
    (O : Set (ℝ × 𝒮.configScale.CompletedLevel (7 + 1))) (t : ℝ) (x : 𝒮.configScale.CompletedLevel (7 + 1)) (hp : DifferentiableAt ℝ (p t) x) :
    (𝒢.withFieldEquation (fun t x => 𝒢.fieldEquation t x + p t x) O).deformationOperator t x =
      𝒢.deformationOperator t x + (fderiv ℝ (p t) x).prod (0 : 𝒮.configScale.CompletedLevel (7 + 1) →L[ℝ] 𝒮.infinitesimalScale.CompletedLevel 7) := by
  have h : HasFDerivAt (fun x => 𝒢.fieldEquation t x + p t x) _ x :=
    (differentiableAt_fieldEquation 𝒮 hR t x).hasFDerivAt.add hp.hasFDerivAt
  show (fderiv ℝ (fun x => 𝒢.fieldEquation t x + p t x) x).prod (𝒢.gaugeFixing t x) = (𝒢.linearizedEquation t x).prod (𝒢.gaugeFixing t x) + _
  rw [h.fderiv]
  ext v <;> simp [ParametrizedGaugeSystem.linearizedEquation]

theorem compact_deformationOperator_withFieldEquation_add_sub [Fact ApproximableIsClosedIdeal] (hR : 𝒮.IsLevelCompletion 7 J 𝒢 val) (p : ℝ → 𝒮.configScale.CompletedLevel (7 + 1) → 𝒮.equationScale.CompletedLevel 7)
    (O : Set (ℝ × 𝒮.configScale.CompletedLevel (7 + 1))) (t : ℝ) (x x' : 𝒮.configScale.CompletedLevel (7 + 1))
    (hp : DifferentiableAt ℝ (p t) x) (hp' : DifferentiableAt ℝ (p t) x')
    (hK : IsFiniteRankLimit (𝒢.deformationOperator t x' - 𝒢.deformationOperator t x)) (hk : IsFiniteRankLimit (fderiv ℝ (p t) x)) (hk' : IsFiniteRankLimit (fderiv ℝ (p t) x')) :
    IsFiniteRankLimit ((𝒢.withFieldEquation (fun t x => 𝒢.fieldEquation t x + p t x) O).deformationOperator t x' -
      (𝒢.withFieldEquation (fun t x => 𝒢.fieldEquation t x + p t x) O).deformationOperator t x) := by
  rw [deformationOperator_withFieldEquation_add 𝒮 hR p O t x' hp', deformationOperator_withFieldEquation_add 𝒮 hR p O t x hp]
  have hI := (Fact.out : ApproximableIsClosedIdeal)
  have e1 : 𝒢.deformationOperator t x' + (fderiv ℝ (p t) x').prod (0 : 𝒮.configScale.CompletedLevel (7 + 1) →L[ℝ] 𝒮.infinitesimalScale.CompletedLevel 7) -
      (𝒢.deformationOperator t x + (fderiv ℝ (p t) x).prod (0 : 𝒮.configScale.CompletedLevel (7 + 1) →L[ℝ] 𝒮.infinitesimalScale.CompletedLevel 7)) =
      (𝒢.deformationOperator t x' - 𝒢.deformationOperator t x) + (fderiv ℝ (p t) x' - fderiv ℝ (p t) x).prod
        (0 : 𝒮.configScale.CompletedLevel (7 + 1) →L[ℝ] 𝒮.infinitesimalScale.CompletedLevel 7) := by
    ext v <;> simp; abel
  rw [e1]
  have h7 := (hI (𝒮.configScale.CompletedLevel (7 + 1)) (𝒮.equationScale.CompletedLevel 7) (𝒮.infinitesimalScale.CompletedLevel 7)).2.2.2.2.2.2.1 _ _ (isFiniteRankLimit_sub _ _ hk hk')
    (isFiniteRankLimit_zero _ _)
  exact (hI (𝒮.configScale.CompletedLevel (7 + 1)) (𝒮.equationScale.CompletedLevel 7 × 𝒮.infinitesimalScale.CompletedLevel 7) (𝒮.configScale.CompletedLevel (7 + 1))).2.1 _ _ hK h7
end
end RealizationDegreeSign
end MonopoleEquations
