import MonopoleEquations.WeightedAnalysis.PerturbedLinearizationExtension
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
open InnerProductScale
namespace PerturbedLinearization

theorem isFiniteRankLimit_zero (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : IsFiniteRankLimit (0 : E →L[ℝ] F) := by
  apply subset_closure
  show FiniteDimensional ℝ (LinearMap.range ((0 : E →L[ℝ] F) : E →ₗ[ℝ] F))
  rw [ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero]
  infer_instance

variable {SX SY SL SW SA ST : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SW] [Module ℝ SW] [AddCommGroup SA] [Module ℝ SA]
  [AddCommGroup ST] [Module ℝ ST]

lemma perturbedSystem_gaugeFixing (𝒮 : ScaledGaugeSliceSystem SX SY SL SW SA ST) {G : Type} [Group G]
    (𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (7 + 1)) (𝒮.equationScale.CompletedLevel 7) (𝒮.infinitesimalScale.CompletedLevel (7 + 2)) (𝒮.sliceScale.CompletedLevel 7) G) {n : ℕ}
    (N : Fin n → ℝ → SX → SY) (O : Set SX) (l : RealCoordinateSpace n) : (𝒮.perturbedSystem N O 𝒢 l).gaugeFixing = 𝒢.gaugeFixing := rfl

section
variable [Fact ContinuousExtensionProperties] [Fact InclusionProperties] [Fact SmoothLiftCalculus] [Fact SliceCompletionValues] [Fact SliceCompletionGlobalAxioms] [Fact PerturbationExtendsToCompletion]
  {𝒮 : ScaledGaugeSliceSystem SX SY SL SW SA ST} {J : Set ℝ} {G : Type} [Group G]
  {𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (7 + 1)) (𝒮.equationScale.CompletedLevel 7) (𝒮.infinitesimalScale.CompletedLevel (7 + 2)) (𝒮.sliceScale.CompletedLevel 7) G} {val : G → 𝒮.algebraScale.CompletedLevel (7 + 2)}
  (hV : 𝒮.IsWellPosed) (hJ : IsOpen J) (hR : 𝒮.IsLevelCompletion 7 J 𝒢 val)
  {n : ℕ} {N : Fin n → ℝ → SX → SY} {DN : Fin n → ℝ → SX → SX →ₗ[ℝ] SY}
  (hN : ∀ j, 𝒮.IsEquivariantPerturbation (N j) (DN j)) (O : Set SX) (l : RealCoordinateSpace n) (t : ℝ) (u : SX)
include hV hJ hR hN

lemma exists_inclusion_eq_of_linearizedEquation_gaugeFixing_eq_zero (k : ℕ) (hk : 7 ≤ k) (x : 𝒮.configScale.CompletedLevel (k + 1))
    (h1 : (𝒮.perturbedSystem N O 𝒢 l).linearizedEquation t (𝒮.configScale.toCompletedLevel (7 + 1) u) (𝒮.configScale.inclusion (k + 1) (7 + 1) x) = 0)
    (h2 : 𝒢.gaugeFixing t (𝒮.configScale.toCompletedLevel (7 + 1) u) (𝒮.configScale.inclusion (k + 1) (7 + 1) x) = 0) :
    ∃ w : 𝒮.configScale.CompletedLevel (k + 1 + 1), 𝒮.configScale.inclusion (k + 1 + 1) (k + 1) w = x := by
  have hΦ : perturbedLinearization 𝒮 N l t u k x = 0 := inclusion_injective 𝒮.equationScale hV.isAdmissible_equation.hasInjectiveInclusion hk
    (by rw [inclusion_perturbedLinearization hV hJ hR hN O l t u k hk, h1, map_zero])
  have hΨ : gaugeFixingLinearization 𝒮 t u k x = 0 := inclusion_injective 𝒮.sliceScale hV.isAdmissible_gaugeFixing.hasInjectiveInclusion hk
    (by rw [inclusion_gaugeFixingLinearization_eq_gaugeFixing hV hJ hR t u k hk, h2, map_zero])
  simp only [perturbedLinearization, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply] at hΦ
  simp only [gaugeFixingLinearization, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply] at hΨ
  exact hV.regularity_linearization t k x _ _ (by rw [map_neg]; exact eq_neg_of_add_eq_zero_left hΦ)
    (by rw [map_neg]; exact eq_neg_of_add_eq_zero_left hΨ)

lemma exists_toCompletedLevel_eq_of_linearizedEquation_eq_zero (x : 𝒮.configScale.CompletedLevel (7 + 1)) (h1 : (𝒮.perturbedSystem N O 𝒢 l).linearizedEquation t (𝒮.configScale.toCompletedLevel (7 + 1) u) x = 0)
    (h2 : 𝒢.gaugeFixing t (𝒮.configScale.toCompletedLevel (7 + 1) u) x = 0) : ∃ s, 𝒮.configScale.toCompletedLevel (7 + 1) s = x := by
  have key : ∀ k, 7 ≤ k → ∃ y : 𝒮.configScale.CompletedLevel (k + 1), 𝒮.configScale.inclusion (k + 1) (7 + 1) y = x := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact ⟨x, inclusion_self_apply _ _ _⟩
    | succ k hk ih =>
      obtain ⟨y, hy⟩ := ih
      obtain ⟨w, hw⟩ := exists_inclusion_eq_of_linearizedEquation_gaugeFixing_eq_zero hV hJ hR hN O l t u k hk y (by rw [hy]; exact h1) (by rw [hy]; exact h2)
      exact ⟨w, by rw [← inclusion_inclusion 𝒮.configScale (l := k + 1) (by omega) (by omega) w, hw, hy]⟩
  apply ((Fact.out : InclusionProperties) SX 𝒮.configScale).2.2.1 hV.isAdmissible_config.hasInjectiveInclusion hV.isAdmissible_config.isCompleteAllLevels (7 + 1) x
  intro m hm
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  obtain ⟨y, hy⟩ := key k (by omega)
  exact ⟨y, hy⟩

lemma deformationOperator_injective_iff_isPerturbedRegular : Function.Injective ((𝒮.perturbedSystem N O 𝒢 l).deformationOperator t (𝒮.configScale.toCompletedLevel (7 + 1) u)) ↔ 𝒮.IsPerturbedRegular DN t l u := by
  constructor
  · intro hI v h1 h2
    have e : (𝒮.perturbedSystem N O 𝒢 l).deformationOperator t (𝒮.configScale.toCompletedLevel (7 + 1) u) (𝒮.configScale.toCompletedLevel (7 + 1) v) = 0 := by
      simp only [ParametrizedGaugeSystem.deformationOperator, ContinuousLinearMap.prod_apply, perturbedSystem_gaugeFixing]
      rw [linearizedEquation_perturbedSystem_toCompletedLevel hV hJ hR hN O l t u, gaugeFixing_toCompletedLevel hV hJ hR t u, sub_eq_zero.2 h1, h2, map_zero, map_zero]
      rfl
    apply toCompletedLevel_injective 𝒮.configScale (7 + 1)
    rw [map_zero]
    exact hI (e.trans (map_zero _).symm)
  · intro hReg
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h1 : (𝒮.perturbedSystem N O 𝒢 l).linearizedEquation t (𝒮.configScale.toCompletedLevel (7 + 1) u) x = 0 := congrArg Prod.fst hx
    have h2 : 𝒢.gaugeFixing t (𝒮.configScale.toCompletedLevel (7 + 1) u) x = 0 := congrArg Prod.snd hx
    obtain ⟨s, rfl⟩ := exists_toCompletedLevel_eq_of_linearizedEquation_eq_zero hV hJ hR hN O l t u x h1 h2
    rw [linearizedEquation_perturbedSystem_toCompletedLevel hV hJ hR hN O l t u] at h1
    rw [gaugeFixing_toCompletedLevel hV hJ hR t u] at h2
    have hs := hReg s (sub_eq_zero.1 (toCompletedLevel_injective _ _ (h1.trans (map_zero _).symm)))
      (toCompletedLevel_injective _ _ (h2.trans (map_zero _).symm))
    rw [hs, map_zero]

lemma isFiniteRankLimit_deformationOperator_sub [Fact ApproximableIsClosedIdeal] (x : 𝒮.configScale.CompletedLevel (7 + 1)) : IsFiniteRankLimit ((𝒮.perturbedSystem N O 𝒢 l).deformationOperator t x - 𝒢.deformationOperator t x) := by
  have hE : (𝒮.perturbedSystem N O 𝒢 l).deformationOperator t x - 𝒢.deformationOperator t x =
      (-(∑ j, l j • fderiv ℝ (𝒮.completedPerturbation (N j) t) x)).prod 0 := by
    refine ContinuousLinearMap.ext fun v => Prod.ext ?_ ?_
    · show (𝒮.perturbedSystem N O 𝒢 l).linearizedEquation t x v - 𝒢.linearizedEquation t x v = -((∑ j, l j • fderiv ℝ (𝒮.completedPerturbation (N j) t) x) v)
      rw [linearizedEquation_perturbedSystem hV hJ hR hN, ContinuousLinearMap.sub_apply]
      abel
    · simp [ParametrizedGaugeSystem.deformationOperator, perturbedSystem_gaugeFixing]
  rw [hE]
  have hC := (Fact.out : ApproximableIsClosedIdeal)
  have hP : ∀ j, IsFiniteRankLimit (fderiv ℝ (𝒮.completedPerturbation (N j) t) x) := fun j =>
    (((Fact.out : PerturbationExtendsToCompletion) SX SY SL SW SA ST 𝒮 hV J G 𝒢 val hR hJ).1 _ _ (hN j)).1.isFiniteRankLimit_fderiv t x trivial
  have hS : IsFiniteRankLimit (∑ j, l j • fderiv ℝ (𝒮.completedPerturbation (N j) t) x) :=
    Finset.sum_induction _ IsFiniteRankLimit (fun a b ha hb => (hC (𝒮.configScale.CompletedLevel (7 + 1)) (𝒮.equationScale.CompletedLevel 7) (𝒮.equationScale.CompletedLevel 7)).2.1 a b ha hb) (isFiniteRankLimit_zero _ _)
      (fun j _ => (hC (𝒮.configScale.CompletedLevel (7 + 1)) (𝒮.equationScale.CompletedLevel 7) (𝒮.equationScale.CompletedLevel 7)).2.2.1 (l j) _ (hP j))
  have hN' : IsFiniteRankLimit (-(∑ j, l j • fderiv ℝ (𝒮.completedPerturbation (N j) t) x)) := by
    rw [← neg_one_smul ℝ]
    exact (hC (𝒮.configScale.CompletedLevel (7 + 1)) (𝒮.equationScale.CompletedLevel 7) (𝒮.equationScale.CompletedLevel 7)).2.2.1 (-1) _ hS
  exact (hC (𝒮.configScale.CompletedLevel (7 + 1)) (𝒮.equationScale.CompletedLevel 7) (𝒮.sliceScale.CompletedLevel 7)).2.2.2.2.2.2.1 _ _ hN' (isFiniteRankLimit_zero _ _)

end
end PerturbedLinearization
end MonopoleEquations
