import MonopoleEquations.ThickenedFiniteIndexSystems.DegreeProperties
import MonopoleEquations.ProductDecompositionDegree.OrientedDegreeHomotopyProperties
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
open ParametrizedGaugeSystem

namespace EquivariantOperatorFamilySum

lemma isFiniteRankLimit_zero {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] : IsFiniteRankLimit (0 : E →L[ℝ] F) := by
  apply subset_closure
  show FiniteDimensional ℝ (LinearMap.range ((0 : E →L[ℝ] F) : E →ₗ[ℝ] F))
  rw [ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero]
  infer_instance

lemma isFiniteRankLimit_sum (hC : ApproximableIsClosedIdeal) {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {ι : Type} (s : Finset ι)
    (f : ι → E →L[ℝ] F) (h : ∀ i ∈ s, IsFiniteRankLimit (f i)) : IsFiniteRankLimit (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isFiniteRankLimit_zero : IsFiniteRankLimit (0 : E →L[ℝ] F))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hC E F E).2.1 _ _ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma eventually_toOrbitSpace_ne (hQ : OrbitMapOpenSeparated) {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
    [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]
    (𝒢 : ParametrizedGaugeSystem X Y L L' G) (hV : 𝒢.IsAdmissible) (z₀ z₁ : ℝ × X) (h₀ : z₀ ∈ 𝒢.domain) (h₁ : z₁ ∈ 𝒢.domain)
    (hne : 𝒢.toOrbitSpace z₀ ≠ 𝒢.toOrbitSpace z₁) : ∀ᶠ z in 𝓝 z₀, 𝒢.toOrbitSpace z ≠ 𝒢.toOrbitSpace z₁ := by
  obtain ⟨-, hπ, -, hT2, -⟩ := hQ X Y L L' G 𝒢 hV
  let f : 𝒢.domain → 𝒢.toOrbitSpace '' 𝒢.domain := fun z => ⟨𝒢.toOrbitSpace z, z, z.2, rfl⟩
  have hf : Continuous f := (hπ.comp continuous_subtype_val).subtype_mk _
  have hne' : f ⟨z₀, h₀⟩ ≠ f ⟨z₁, h₁⟩ := fun h => hne (congrArg Subtype.val h)
  have h1 : ∀ᶠ z in 𝓝 (⟨z₀, h₀⟩ : 𝒢.domain), f z ≠ f ⟨z₁, h₁⟩ :=
    hf.continuousAt.eventually (isOpen_ne.mem_nhds hne')
  have h2 : ∀ᶠ z in map ((↑) : 𝒢.domain → ℝ × X) (𝓝 ⟨z₀, h₀⟩), 𝒢.toOrbitSpace z ≠ 𝒢.toOrbitSpace z₁ := by
    rw [eventually_map]
    exact h1.mono fun z hz h => hz (Subtype.ext h)
  rwa [map_nhds_subtype_coe_eq_nhds h₀ (hV.isOpen_domain.mem_nhds h₀)] at h2

end EquivariantOperatorFamilySum
end MonopoleEquations
