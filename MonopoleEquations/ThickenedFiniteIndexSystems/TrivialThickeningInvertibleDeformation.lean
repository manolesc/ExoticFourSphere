import MonopoleEquations.ThickenedFiniteIndexSystems.TrivialThickeningInvariantOrientation
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace TrivialThickeningValidity
open ParametrizedGaugeSystem

variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]
  (𝒢 : ParametrizedGaugeSystem X Y L L' G) {N : ℕ} (σ : Fin N → ℝ → X → Y) (O : Set (ℝ × X)) (ε : ℝ)

theorem isInvertible_deformationOperator_of_surjective (hC : ApproximableIsClosedIdeal) (hI : IndexCalculus) (hS : IndexStability) (hOT : OrbitDirectionsEquivariant) (hV : 𝒢.IsAdmissible)
    (R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0) (hOri : 𝒢.InvariantOrientation 0 R) {t : ℝ} {x : X} (hx : (t, x) ∈ 𝒢.domain)
    (hF0 : 𝒢.fieldEquation t x = 0) (hsurj : Function.Surjective (𝒢.linearizedEquation t x)) : (𝒢.deformationOperator t x).IsInvertible := by
  have hOTx := (hOT X Y L L' G 𝒢 hV).2.2.2.2 t x hx
  have hDd : 𝒢.linearizedEquation t x ∘L 𝒢.infinitesimalAction t x = 0 := hOTx.1 hF0
  obtain ⟨e, he⟩ := hV.isInvertible_gaugeFixing_comp_infinitesimalAction t x hx
  have hTs : Function.Surjective (𝒢.deformationOperator t x) := by
    rintro ⟨y, l⟩
    obtain ⟨w0, hw0⟩ := hsurj y
    refine ⟨w0 + 𝒢.infinitesimalAction t x (e.symm (l - 𝒢.gaugeFixing t x w0)), ?_⟩
    have h1 : 𝒢.linearizedEquation t x (𝒢.infinitesimalAction t x (e.symm (l - 𝒢.gaugeFixing t x w0))) = 0 := by
      rw [← ContinuousLinearMap.comp_apply, hDd]; rfl
    have h2 : 𝒢.gaugeFixing t x (𝒢.infinitesimalAction t x (e.symm (l - 𝒢.gaugeFixing t x w0))) = l - 𝒢.gaugeFixing t x w0 := by
      rw [← ContinuousLinearMap.comp_apply, ← he]; simp
    show (𝒢.linearizedEquation t x (w0 + _), 𝒢.gaugeFixing t x (w0 + _)) = (y, l)
    rw [map_add, map_add, h1, h2, hw0]; simp
  obtain ⟨hRi, hRc⟩ := hOri.isInvertible_and_isFiniteRankLimit_sub t x hx
  have hR0 := (hI X ((Y × L') × RealCoordinateSpace 0) (R t)).1 hRi
  have hT0 := isFiniteIndex_add_and_index_eq hC hS hR0.1 hRc
  rw [add_sub_cancel] at hT0
  have hT0s : ((𝒢.deformationOperator t x).prod (0 : X →L[ℝ] RealCoordinateSpace 0)).range = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨y, m⟩ -
    obtain ⟨w, hw⟩ := hTs y
    exact ⟨w, by simp [hw, eq_zero_of_realCoordinateSpace_zero m]⟩
  have hT0i := (hI _ _ ((𝒢.deformationOperator t x).prod (0 : X →L[ℝ] RealCoordinateSpace 0))).2.1 hT0.1 (hT0.2.trans hR0.2) (Or.inr hT0s)
  have e' : 𝒢.deformationOperator t x = (prodRealCoordinateZeroEquiv (Y × L') : ((Y × L') × RealCoordinateSpace 0) →L[ℝ] (Y × L')) ∘L
      (𝒢.deformationOperator t x).prod (0 : X →L[ℝ] RealCoordinateSpace 0) := by
    ext v <;> simp
  rw [e']; exact ContinuousLinearMap.isInvertible_equiv.comp hT0i

omit [CompleteSpace X] [CompleteSpace Y] [CompleteSpace L] [CompleteSpace L'] in
theorem exists_infinitesimalAction_eq_of_linearizedEquation_eq_zero (hV : 𝒢.IsAdmissible) {t : ℝ} {x : X} (hx : (t, x) ∈ 𝒢.domain) (hT : (𝒢.deformationOperator t x).IsInvertible)
    (hDd : 𝒢.linearizedEquation t x ∘L 𝒢.infinitesimalAction t x = 0) (w : X) (hw : 𝒢.linearizedEquation t x w = 0) : ∃ ξ, 𝒢.infinitesimalAction t x ξ = w := by
  obtain ⟨e, he⟩ := hV.isInvertible_gaugeFixing_comp_infinitesimalAction t x hx
  refine ⟨e.symm (𝒢.gaugeFixing t x w), ?_⟩
  have h1 : 𝒢.linearizedEquation t x (𝒢.infinitesimalAction t x (e.symm (𝒢.gaugeFixing t x w))) = 0 := by
    rw [← ContinuousLinearMap.comp_apply, hDd]; rfl
  have h2 : 𝒢.gaugeFixing t x (𝒢.infinitesimalAction t x (e.symm (𝒢.gaugeFixing t x w))) = 𝒢.gaugeFixing t x w := by
    rw [← ContinuousLinearMap.comp_apply, ← he]; simp
  have h3 : 𝒢.deformationOperator t x (w - 𝒢.infinitesimalAction t x (e.symm (𝒢.gaugeFixing t x w))) = 0 := by
    show (𝒢.linearizedEquation t x (w - _), 𝒢.gaugeFixing t x (w - _)) = 0
    rw [map_sub, map_sub, h1, h2, hw]; simp
  have := hT.injective (h3.trans (map_zero _).symm)
  exact (sub_eq_zero.1 this).symm

omit [CompleteSpace X] [CompleteSpace Y] [CompleteSpace L] [CompleteSpace L'] in
theorem injective_snd_comp_of_isKernelBasisModOrbit {t : ℝ} {x : X} (v : RealCoordinateSpace N →L[ℝ] X × RealCoordinateSpace N)
    (hB : (𝒢.trivialThickening σ O ε).IsKernelBasisModOrbit t (x, 0) v)
    (hd : (𝒢.trivialThickening σ O ε).infinitesimalAction t (x, 0) = (𝒢.infinitesimalAction t x).prod 0)
    (hDF : (𝒢.trivialThickening σ O ε).linearizedEquation t (x, 0) =
      𝒢.linearizedEquation t x ∘L ContinuousLinearMap.fst ℝ X (RealCoordinateSpace N) - linearCombinationSections σ t x ∘L ContinuousLinearMap.snd ℝ X (RealCoordinateSpace N))
    (hker : ∀ w, 𝒢.linearizedEquation t x w = 0 → ∃ ξ, 𝒢.infinitesimalAction t x ξ = w) :
    Function.Injective (ContinuousLinearMap.snd ℝ X (RealCoordinateSpace N) ∘L v) := by
  refine (injective_iff_map_eq_zero (ContinuousLinearMap.snd ℝ X (RealCoordinateSpace N) ∘L v)).2 fun u hu => ?_
  have hu' : (v u).2 = 0 := hu
  have hmem : v u ∈ ((𝒢.trivialThickening σ O ε).linearizedEquation t (x, 0)).ker := by
    rw [← hB.2]; exact ⟨(u, 0), by simp⟩
  have h1 : 𝒢.linearizedEquation t x (v u).1 = 0 := by
    have := LinearMap.mem_ker.1 hmem
    rw [hDF] at this
    simpa [hu'] using this
  obtain ⟨ξ, hξ⟩ := hker _ h1
  have h2 : (v.coprod ((𝒢.trivialThickening σ O ε).infinitesimalAction t (x, 0))) (u, -ξ) = 0 := by
    rw [hd]
    refine Prod.ext ?_ ?_
    · simp [hξ]
    · simp [hu']
  have := hB.1 (h2.trans (map_zero _).symm)
  exact congrArg Prod.fst this

end TrivialThickeningValidity
end MonopoleEquations
