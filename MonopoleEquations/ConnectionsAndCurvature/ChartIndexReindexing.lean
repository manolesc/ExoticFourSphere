import MonopoleEquations.ConnectionsAndCurvature.CompatibleSmoothFormFamily
open scoped RealInnerProductSpace ContDiff Topology Manifold
noncomputable section
namespace MonopoleEquations
namespace CoordinateFormTransfer
open _root_.MonopoleEquations.Frame

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒞 𝒟 : FiniteAtlas X}
  {ι : Fin 𝒟.numCharts → Fin 𝒞.numCharts} (hφ : ∀ a, 𝒞.chart (ι a) = 𝒟.chart a) (hC : 𝒞.IsAdmissible) (hD : 𝒟.IsAdmissible)
include hφ hC hD

theorem mem_overlap_chartIndex {c : Fin 𝒞.numCharts} {y : RealFourSpace} (hy : y ∈ 𝒞.chartTarget c) :
    y ∈ 𝒞.overlap c (ι (𝒟.chartIndex ((𝒞.chart c).symm y))) := ⟨hy, by rw [hφ]; exact hD.mem_chart_chartIndex_source _⟩

theorem transition_mem_chartTarget_chartIndex {c : Fin 𝒞.numCharts} {y : RealFourSpace} (hy : y ∈ 𝒞.chartTarget c) :
    𝒞.transition c (ι (𝒟.chartIndex ((𝒞.chart c).symm y))) y ∈ 𝒟.chartTarget (𝒟.chartIndex ((𝒞.chart c).symm y)) := by
  rw [← chartTarget_reindex hφ]; exact hC.overlap_subset _ _ (hC.transition_mem_overlap _ _ y (mem_overlap_chartIndex hφ hC hD hy))

theorem differentiableAt_reindex {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    {pb : (RealFourSpace →L[ℝ] RealFourSpace) → M → M} {T : 𝒞.LocalFamily M} (hT : IsCompatibleSmoothFamily 𝒞 pb T) {a : Fin 𝒟.numCharts} {x : RealFourSpace}
    (hx : x ∈ 𝒟.chartTarget a) : DifferentiableAt ℝ (T (ι a)) x := by
  rw [← chartTarget_reindex hφ] at hx
  exact ((hT.contDiffOn _).contDiffAt ((hC.isOpen_chartTarget _).mem_nhds hx)).differentiableAt (by simp)

theorem exists_extDerivOneForm_eq_transition {T : 𝒞.LocalFamily OneFormSpace} (hT : IsCompatibleSmoothFamily 𝒞 pullbackOneForm T) {c : Fin 𝒞.numCharts} {y : RealFourSpace} (hy : y ∈ 𝒞.chartTarget c)
    (v w : RealFourSpace) : ∃ a, y ∈ 𝒞.overlap c (ι a) ∧ 𝒞.transition c (ι a) y ∈ 𝒟.chartTarget a ∧
      extDerivOneForm (T c) y v w = extDerivOneForm (T (ι a)) (𝒞.transition c (ι a) y) (fderiv ℝ (𝒞.transition c (ι a)) y v)
        (fderiv ℝ (𝒞.transition c (ι a)) y w) := by
  have hy' := mem_overlap_chartIndex hφ hC hD hy
  refine ⟨_, hy', transition_mem_chartTarget_chartIndex hφ hC hD hy, ?_⟩
  rw [extDerivOneForm_congr_of_eventuallyEq (hT.eventuallyEq_pullback hC hy'), extDerivOneForm_pullbackOneForm (contDiffAt_transition hC hy') (differentiableAt_reindex hφ hC hD hT (transition_mem_chartTarget_chartIndex hφ hC hD hy))]

theorem exists_extDerivTwoForm_eq_linearMap {T : 𝒞.LocalFamily BilinearFormSpace} (hT : IsCompatibleSmoothFamily 𝒞 pullbackTwoForm T) {c : Fin 𝒞.numCharts} {y : RealFourSpace} (hy : y ∈ 𝒞.chartTarget c)
    (hsk : ∀ a, ∀ x ∈ 𝒟.chartTarget a, ∀ v w, T (ι a) x v w = -T (ι a) x w v) (u v w : RealFourSpace) :
    ∃ a, ∃ x ∈ 𝒟.chartTarget a, ∃ L : RealFourSpace →L[ℝ] RealFourSpace, extDerivTwoForm (T c) y u v w = extDerivTwoForm (T (ι a)) x (L u) (L v) (L w) := by
  have hy' := mem_overlap_chartIndex hφ hC hD hy
  refine ⟨_, _, transition_mem_chartTarget_chartIndex hφ hC hD hy, fderiv ℝ (𝒞.transition c (ι (𝒟.chartIndex ((𝒞.chart c).symm y)))) y, ?_⟩
  rw [extDerivTwoForm_congr_of_eventuallyEq (hT.eventuallyEq_pullback hC hy'), extDerivTwoForm_pullbackTwoForm (contDiffAt_transition hC hy') (differentiableAt_reindex hφ hC hD hT (transition_mem_chartTarget_chartIndex hφ hC hD hy))
    (hsk _ _ (transition_mem_chartTarget_chartIndex hφ hC hD hy))]

theorem apply_swap_eq_neg_of_reindex {T : 𝒞.LocalFamily BilinearFormSpace} (hT : IsCompatibleSmoothFamily 𝒞 pullbackTwoForm T)
    (hsk : ∀ a, ∀ x ∈ 𝒟.chartTarget a, ∀ v w, T (ι a) x v w = -T (ι a) x w v) {c : Fin 𝒞.numCharts} {y : RealFourSpace}
    (hy : y ∈ 𝒞.chartTarget c) (v w : RealFourSpace) : T c y v w = -T c y w v := by
  have hy' := mem_overlap_chartIndex hφ hC hD hy
  rw [hT.eq_pullback_on_overlap _ _ y hy', pullbackTwoForm_apply, pullbackTwoForm_apply, hsk _ _ (transition_mem_chartTarget_chartIndex hφ hC hD hy)]

end CoordinateFormTransfer
end MonopoleEquations
