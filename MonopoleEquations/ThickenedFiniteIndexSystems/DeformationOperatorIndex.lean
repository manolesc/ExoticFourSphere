import MonopoleEquations.ThickenedFiniteIndexSystems.Thickening
import MonopoleEquations.ThickenedFiniteIndexSystems.SliceChartMap
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace DeformationOperatorIndex
open ContinuousLinearMap ParametrizedGaugeSystem

variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L]
  [NormedSpace ℝ L] [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L']
  [Group G]

theorem surjective_deformationOperator (𝒢 : ParametrizedGaugeSystem X Y L L' G) (hv : 𝒢.IsAdmissible) {t : ℝ} {x : X} (hΩ : (t, x) ∈ 𝒢.domain)
    (hAd : 𝒢.linearizedEquation t x ∘L 𝒢.infinitesimalAction t x = 0) (hs : Function.Surjective (𝒢.linearizedEquation t x)) :
    Function.Surjective (𝒢.deformationOperator t x) := by
  rintro ⟨y, l⟩
  obtain ⟨h₁, hh₁⟩ := hs y
  obtain ⟨ξ, hξ⟩ := SliceChartConstruction.surjective_of_isInvertible (hv.isInvertible_gaugeFixing_comp_infinitesimalAction t x hΩ) (l - 𝒢.gaugeFixing t x h₁)
  refine ⟨h₁ + 𝒢.infinitesimalAction t x ξ, ?_⟩
  have e1 : 𝒢.linearizedEquation t x (𝒢.infinitesimalAction t x ξ) = 0 := by
    have := congrArg (fun f : L →L[ℝ] Y => f ξ) hAd; simpa using this
  simp only [comp_apply] at hξ
  simp only [ParametrizedGaugeSystem.deformationOperator, prod_apply, map_add, e1, add_zero, hh₁, hξ, add_sub_cancel]

theorem index_deformationOperator_eq_finrank_ker (𝒢 : ParametrizedGaugeSystem X Y L L' G) (hv : 𝒢.IsAdmissible) {t : ℝ} {x : X} (hΩ : (t, x) ∈ 𝒢.domain)
    (hAd : 𝒢.linearizedEquation t x ∘L 𝒢.infinitesimalAction t x = 0) (hs : Function.Surjective (𝒢.linearizedEquation t x)) :
    index (𝒢.deformationOperator t x) = Module.finrank ℝ (𝒢.deformationOperator t x).ker := by
  have hr : (𝒢.deformationOperator t x).range = ⊤ := LinearMap.range_eq_top.2 (surjective_deformationOperator 𝒢 hv hΩ hAd hs)
  unfold index
  rw [hr]
  have : Subsingleton ((Y × L') ⧸ (⊤ : Submodule ℝ (Y × L'))) := ⟨fun a b => by
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    exact (Submodule.Quotient.eq _).2 trivial⟩
  rw [Module.finrank_zero_of_subsingleton (M := (Y × L') ⧸ (⊤ : Submodule ℝ (Y × L')))]
  simp

theorem exists_isKernelBasisModOrbit_gaugeFixing_comp_eq_zero (𝒢 : ParametrizedGaugeSystem X Y L L' G) (hv : 𝒢.IsAdmissible) {t : ℝ} {x : X} (hΩ : (t, x) ∈ 𝒢.domain)
    (hAd : 𝒢.linearizedEquation t x ∘L 𝒢.infinitesimalAction t x = 0) (hs : Function.Surjective (𝒢.linearizedEquation t x)) (n : ℕ)
    (hn : index (𝒢.deformationOperator t x) = n) :
    ∃ v₀ : RealCoordinateSpace n →L[ℝ] X, 𝒢.IsKernelBasisModOrbit t x v₀ ∧ 𝒢.gaugeFixing t x ∘L v₀ = 0 := by
  have : FiniteDimensional ℝ (𝒢.deformationOperator t x).ker := (hv.isFiniteIndex_deformationOperator t x hΩ).finiteDimensional_ker
  have hk : Module.finrank ℝ (RealCoordinateSpace n) = Module.finrank ℝ (𝒢.deformationOperator t x).ker := by
    rw [finrank_euclideanSpace_fin]
    have := index_deformationOperator_eq_finrank_ker 𝒢 hv hΩ hAd hs
    omega
  let e : RealCoordinateSpace n ≃ₗ[ℝ] (𝒢.deformationOperator t x).ker := LinearEquiv.ofFinrankEq _ _ hk
  let v₀ : RealCoordinateSpace n →L[ℝ] X :=
    LinearMap.toContinuousLinearMap (((𝒢.deformationOperator t x).ker.subtype).comp e.toLinearMap)
  have hv₀ : ∀ a, v₀ a = ((e a : (𝒢.deformationOperator t x).ker) : X) := fun a => rfl
  have hmem : ∀ h : X, h ∈ (𝒢.deformationOperator t x).ker ↔ 𝒢.linearizedEquation t x h = 0 ∧ 𝒢.gaugeFixing t x h = 0 := fun h => by
    simp [LinearMap.mem_ker, ParametrizedGaugeSystem.deformationOperator]
  have hDF : ∀ a, 𝒢.linearizedEquation t x (v₀ a) = 0 := fun a => ((hmem _).1 (e a).2).1
  have hδ : ∀ a, 𝒢.gaugeFixing t x (v₀ a) = 0 := fun a => ((hmem _).1 (e a).2).2
  have hinj : Function.Injective v₀ := fun a b hab => by
    rw [hv₀, hv₀] at hab
    exact e.injective (Subtype.ext hab)
  obtain ⟨P, hP⟩ := SliceChartConstruction.exists_comp_eq_one_of_injective v₀ hinj
  have hPv : ∀ a, P (v₀ a) = a := fun a => by
    have := congrArg (fun f : RealCoordinateSpace n →L[ℝ] RealCoordinateSpace n => f a) hP; simpa using this
  have hAw : 𝒢.linearizedEquation t x ∘L v₀ = 0 := ContinuousLinearMap.ext fun a => by simp [hDF]
  have hDw : 𝒢.gaugeFixing t x ∘L v₀ = 0 := ContinuousLinearMap.ext fun a => by simp [hδ]
  refine ⟨v₀, SliceChartConstruction.injective_coprod_and_range_eq_ker hAw hDw hP hAd (hv.isInvertible_gaugeFixing_comp_infinitesimalAction t x hΩ) ?_, hDw⟩
  intro h h1 h2 h3
  have hm : h ∈ (𝒢.deformationOperator t x).ker := (hmem h).2 ⟨h1, h2⟩
  have hh : v₀ (e.symm ⟨h, hm⟩) = h := by rw [hv₀, e.apply_symm_apply]
  rw [← hh, hPv] at h3
  rw [← hh, h3, map_zero]

end DeformationOperatorIndex
end MonopoleEquations
