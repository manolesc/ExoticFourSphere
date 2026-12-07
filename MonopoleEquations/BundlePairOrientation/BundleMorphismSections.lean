import MonopoleEquations.BundlePairOrientation.BundlePairWithSymbol
open scoped Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations

namespace BundleMorphismSections
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

theorem mem_chartTarget_of_mem_overlap {a b : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b) : x ∈ 𝒜.chartTarget a := hx.1

theorem transition_mem_chartTarget_of_mem_overlap {a b : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b) : 𝒜.transition a b x ∈ 𝒜.chartTarget b :=
  (𝒜.chart b).map_source hx.2

def mapSections (κ : TransitionCocycle 𝒜 W) (κ' : TransitionCocycle 𝒜 W') (L : 𝒜.LocalFamily (W →L[ℝ] W')) (h : κ.IsBundleMorphism κ' L) :
    κ.smoothSections →ₗ[ℝ] κ'.smoothSections where
  toFun u := ⟨fun a x => L a x (u.1 a x), by
    refine ⟨⟨fun a => ?_, fun a b x hx => ?_⟩, fun a x hx => ?_⟩
    · exact (h.isSmooth a).clm_apply (u.2.1.1 a)
    · have h1 := u.2.1.2 a b x hx
      have h2 := congrArg (fun T : W →L[ℝ] W' => T (u.1 b (𝒜.transition a b x))) (h.comp_transition_eq a b x hx)
      simp only [ContinuousLinearMap.comp_apply] at h2
      show L a x (u.1 a x) = κ' a b x (L b (𝒜.transition a b x) (u.1 b (𝒜.transition a b x)))
      rw [h1, h2]
    · simp [u.2.2 a x hx]⟩
  map_add' u v := by
    apply Subtype.ext; funext a x; simp
  map_smul' c u := by
    apply Subtype.ext; funext a x; simp

theorem mapSections_apply (κ : TransitionCocycle 𝒜 W) (κ' : TransitionCocycle 𝒜 W') (L : 𝒜.LocalFamily (W →L[ℝ] W')) (h : κ.IsBundleMorphism κ' L)
    (u : κ.smoothSections) (a : Fin 𝒜.numCharts) (x : RealFourSpace) : (mapSections κ κ' L h u).1 a x = L a x (u.1 a x) := rfl

theorem isPointwiseMultiplication_mapSections (κ : TransitionCocycle 𝒜 W) (κ' : TransitionCocycle 𝒜 W') (L : 𝒜.LocalFamily (W →L[ℝ] W')) (h : κ.IsBundleMorphism κ' L) :
    IsPointwiseMultiplication (mapSections κ κ' L h) L := fun _ _ _ _ => rfl

theorem eq_of_isPointwiseMultiplication {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} {L : 𝒜.LocalFamily (W →L[ℝ] W')}
    (Λ Λ' : κ.smoothSections →ₗ[ℝ] κ'.smoothSections) (h : IsPointwiseMultiplication Λ L) (h' : IsPointwiseMultiplication Λ' L) : Λ = Λ' := by
  ext u : 1
  apply Subtype.ext; funext a x
  by_cases hx : x ∈ 𝒜.chartTarget a
  · rw [h u a x hx, h' u a x hx]
  · rw [(Λ u).2.2 a x hx, (Λ' u).2.2 a x hx]

theorem isBundleMorphism_inverse [FiniteDimensional ℝ W] {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} {L : 𝒜.LocalFamily (W →L[ℝ] W')}
    (h : κ.IsBundleMorphism κ' L) (hi : ∀ a, ∀ x ∈ 𝒜.chartTarget a, (L a x).IsInvertible) :
    κ'.IsBundleMorphism κ (fun a x => (L a x).inverse) := by
  refine ⟨fun a x hx => ?_, fun a b x hx => ?_⟩
  · exact ((hi a x hx).contDiffAt_map_inverse).comp_contDiffWithinAt x (h.isSmooth a x hx)
  · have hb := hi b _ (transition_mem_chartTarget_of_mem_overlap hx)
    have ha := hi a x (mem_chartTarget_of_mem_overlap hx)
    have hc := h.comp_transition_eq a b x hx
    ext v
    simp only [ContinuousLinearMap.comp_apply]
    have e1 : L a x (κ a b x ((L b (𝒜.transition a b x)).inverse v)) = κ' a b x v := by
      have := congrArg (fun T : W →L[ℝ] W' => T ((L b (𝒜.transition a b x)).inverse v)) hc
      simp only [ContinuousLinearMap.comp_apply] at this
      rw [this, hb.self_apply_inverse]
    rw [← e1, ha.inverse_apply_self]

def mapSectionsEquiv [FiniteDimensional ℝ W] (κ : TransitionCocycle 𝒜 W) (κ' : TransitionCocycle 𝒜 W') (L : 𝒜.LocalFamily (W →L[ℝ] W'))
    (h : κ.IsBundleMorphism κ' L) (hi : ∀ a, ∀ x ∈ 𝒜.chartTarget a, (L a x).IsInvertible) : κ.smoothSections ≃ₗ[ℝ] κ'.smoothSections :=
  { mapSections κ κ' L h with
    invFun := mapSections κ' κ _ (isBundleMorphism_inverse h hi)
    left_inv := fun u => by
      apply Subtype.ext; funext a x
      show (L a x).inverse (L a x (u.1 a x)) = u.1 a x
      by_cases hx : x ∈ 𝒜.chartTarget a
      · exact (hi a x hx).inverse_apply_self _
      · simp [u.2.2 a x hx]
    right_inv := fun v => by
      apply Subtype.ext; funext a x
      show L a x ((L a x).inverse (v.1 a x)) = v.1 a x
      by_cases hx : x ∈ 𝒜.chartTarget a
      · exact (hi a x hx).self_apply_inverse _
      · simp [v.2.2 a x hx] }
end BundleMorphismSections

open BundleMorphismSections in
theorem bundleMapsActOnSections [Fact CoordinateScaleDifferentialBounds] : BundleMapsActOnSections := by
  intro X _ _ _ _ _ _ _ 𝒜 G W _ _ _ W' _ _ _ κ κ' L hκ hκ' hL
  refine ⟨⟨mapSections κ κ' L hL, isPointwiseMultiplication_mapSections κ κ' L hL⟩, fun Λ Λ' h h' => eq_of_isPointwiseMultiplication Λ Λ' h h',
    fun Λ σ σ' hΛ hσ hσ' k => ?_, fun hi => ⟨isBundleMorphism_inverse hL hi, mapSectionsEquiv κ κ' L hL hi,
      fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩⟩
  exact ((Fact.out : CoordinateScaleDifferentialBounds) X 𝒜 W κ hκ W' κ' hκ' σ σ' hσ hσ' Λ k).2.1 ⟨L, hL.isSmooth, hΛ⟩

instance instFactBundleMapsActOnSections [Fact CoordinateScaleDifferentialBounds] : Fact BundleMapsActOnSections := ⟨bundleMapsActOnSections⟩

end MonopoleEquations
