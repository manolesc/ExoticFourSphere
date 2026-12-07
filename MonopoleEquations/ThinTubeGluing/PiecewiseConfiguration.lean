import MonopoleEquations.ThinTubeGluing.DiagonalLiftDeckTransform
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Filter Set Metric
noncomputable section
namespace MonopoleEquations.CoveringPushforward
open MonopoleEquations PlanarFieldEquations DeckPeriodicTubeSolutions QuasiChartPullback

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜}

theorem isOpen_chartTargetOver {Y : Set X} (hY : IsOpen Y) (a : Fin 𝒜.numCharts) : IsOpen (𝒜.chartTargetOver Y a) :=
  (𝒜.chart a).isOpen_inter_preimage_symm hY

theorem chart_symm_transition {a b : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b) :
    (𝒜.chart b).symm (𝒜.transition a b x) = (𝒜.chart a).symm x := by
  simp only [FiniteAtlas.transition, Function.comp_apply]; exact (𝒜.chart b).left_inv hx.2

theorem transition_mem_chartTarget {a b : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b) : 𝒜.transition a b x ∈ 𝒜.chartTarget b :=
  (𝒜.chart b).map_source hx.2

open Classical in
def piecewiseConfig (Y : Set X) (c c' : Configuration 𝒜 r s V) : Configuration 𝒜 r s V :=
  ⟨fun a y => if (𝒜.chart a).symm y ∈ Y then c.potential a y else c'.potential a y,
   fun a y => if (𝒜.chart a).symm y ∈ Y then c.matterField a y else c'.matterField a y⟩

theorem piecewiseConfig_isSmoothConfiguration_and_eq (M : CompatibleMetric B) {Y Y' : Set X} {c c' : Configuration 𝒜 r s V} (hY : IsOpen Y) (hY' : IsOpen Y')
    (hU : Y ∪ Y' = univ) (hc : M.IsSmoothConfigurationOn Y c) (hc' : M.IsSmoothConfigurationOn Y' c')
    (hag : ∀ a, ∀ y ∈ 𝒜.chartTargetOver (Y ∩ Y') a, c.potential a y = c'.potential a y ∧ c.matterField a y = c'.matterField a y) :
    M.IsSmoothConfiguration (piecewiseConfig Y c c') ∧
      (∀ a, ∀ y ∈ 𝒜.chartTargetOver Y a, (piecewiseConfig Y c c').potential a y = c.potential a y ∧ (piecewiseConfig Y c c').matterField a y = c.matterField a y) ∧
      ∀ a, ∀ y ∈ 𝒜.chartTargetOver Y' a, (piecewiseConfig Y c c').potential a y = c'.potential a y ∧ (piecewiseConfig Y c c').matterField a y = c'.matterField a y := by
  have e1 : ∀ a, ∀ y ∈ 𝒜.chartTargetOver Y a, (piecewiseConfig Y c c').potential a y = c.potential a y ∧ (piecewiseConfig Y c c').matterField a y = c.matterField a y :=
    fun a y hy => ⟨if_pos hy.2, if_pos hy.2⟩
  have e2 : ∀ a, ∀ y ∈ 𝒜.chartTargetOver Y' a, (piecewiseConfig Y c c').potential a y = c'.potential a y ∧ (piecewiseConfig Y c c').matterField a y = c'.matterField a y :=
    fun a y hy => by
      by_cases h : (𝒜.chart a).symm y ∈ Y
      · simp only [piecewiseConfig, h, if_true]; exact hag a y ⟨hy.1, h, hy.2⟩
      · simp [piecewiseConfig, h]
  have cover : ∀ a, ∀ y ∈ 𝒜.chartTarget a, y ∈ 𝒜.chartTargetOver Y a ∨ y ∈ 𝒜.chartTargetOver Y' a := fun a y hy => by
    have : (𝒜.chart a).symm y ∈ Y ∪ Y' := hU ▸ mem_univ _
    rcases this with h | h
    · exact Or.inl ⟨hy, h⟩
    · exact Or.inr ⟨hy, h⟩
  have smooth : ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (f f' g : 𝒜.LocalFamily W),
      (∀ a, ContDiffOn ℝ ∞ (f a) (𝒜.chartTargetOver Y a)) → (∀ a, ContDiffOn ℝ ∞ (f' a) (𝒜.chartTargetOver Y' a)) →
      (∀ a, ∀ y ∈ 𝒜.chartTargetOver Y a, g a y = f a y) → (∀ a, ∀ y ∈ 𝒜.chartTargetOver Y' a, g a y = f' a y) →
      ∀ a, ContDiffOn ℝ ∞ (g a) (𝒜.chartTarget a) := by
    intro W _ _ f f' g hf hf' hg hg' a
    refine contDiffOn_of_locally_contDiffOn fun y hy => ?_
    rcases cover a y hy with h | h
    · exact ⟨_, isOpen_chartTargetOver hY a, h, ((hf a).congr (hg a)).mono inter_subset_right⟩
    · exact ⟨_, isOpen_chartTargetOver hY' a, h, ((hf' a).congr (hg' a)).mono inter_subset_right⟩
  have hov : ∀ a b, ∀ x ∈ 𝒜.overlap a b, x ∈ 𝒜.chartTargetOver Y a → 𝒜.transition a b x ∈ 𝒜.chartTargetOver Y b := fun a b x hx h =>
    ⟨transition_mem_chartTarget hx, by rw [mem_preimage, chart_symm_transition hx]; exact h.2⟩
  have hov' : ∀ a b, ∀ x ∈ 𝒜.overlap a b, x ∈ 𝒜.chartTargetOver Y' a → 𝒜.transition a b x ∈ 𝒜.chartTargetOver Y' b := fun a b x hx h =>
    ⟨transition_mem_chartTarget hx, by rw [mem_preimage, chart_symm_transition hx]; exact h.2⟩
  refine ⟨⟨⟨smooth _ _ _ hc.contDiffOn_potential hc'.contDiffOn_potential (fun a y hy => (e1 a y hy).1) (fun a y hy => (e2 a y hy).1),
    fun a b x hx => ?_⟩, ⟨smooth _ _ _ hc.contDiffOn_matterField hc'.contDiffOn_matterField (fun a y hy => (e1 a y hy).2)
      (fun a y hy => (e2 a y hy).2), fun a b x hx => ?_⟩⟩, e1, e2⟩
  · rcases cover a x hx.1 with h | h
    · rw [(e1 a x h).1, (hc.eq_transition_on_overlap a b x ⟨hx, h⟩).1]
      exact transA_apply_eq_of_apply_eq _ _ _ (e1 b _ (hov a b x hx h)).1.symm
    · rw [(e2 a x h).1, (hc'.eq_transition_on_overlap a b x ⟨hx, h⟩).1]
      exact transA_apply_eq_of_apply_eq _ _ _ (e2 b _ (hov' a b x hx h)).1.symm
  · rcases cover a x hx.1 with h | h
    · rw [(e1 a x h).2, (hc.eq_transition_on_overlap a b x ⟨hx, h⟩).2, LiftedPrincipalBundle.positiveActionCocycle, (e1 b _ (hov a b x hx h)).2]
    · rw [(e2 a x h).2, (hc'.eq_transition_on_overlap a b x ⟨hx, h⟩).2, LiftedPrincipalBundle.positiveActionCocycle, (e2 b _ (hov' a b x hx h)).2]
end

end MonopoleEquations.CoveringPushforward
