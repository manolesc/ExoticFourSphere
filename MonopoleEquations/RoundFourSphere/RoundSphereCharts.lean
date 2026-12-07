import MonopoleEquations.RoundFourSphere.RoundSphereConformalChange
open scoped ContDiff Topology RealInnerProductSpace Quaternion Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace RoundSphereClutching

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem eq_originChartIndex_or_eq_infinityChartIndex (T : InversionChartPair X) (a : Fin T.toFiniteAtlas.numCharts) : a = T.originChartIndex ∨ a = T.infinityChartIndex := by
  change Fin 2 at a
  fin_cases a
  exacts [Or.inl rfl, Or.inr rfl]
theorem chartTarget_eq_univ (T : InversionChartPair X) (a : Fin T.toFiniteAtlas.numCharts) : T.toFiniteAtlas.chartTarget a = univ := T.chart_target_eq_univ a
theorem overlap_origin_infinity_eq_compl_zero (T : InversionChartPair X) : T.toFiniteAtlas.overlap T.originChartIndex T.infinityChartIndex = {0}ᶜ :=
  ClutchingConstruction.overlap_eq_compl_zero_of_ne T (a := 0) (b := 1) (by decide)
theorem overlap_infinity_origin_eq_compl_zero (T : InversionChartPair X) : T.toFiniteAtlas.overlap T.infinityChartIndex T.originChartIndex = {0}ᶜ :=
  ClutchingConstruction.overlap_eq_compl_zero_of_ne T (a := 1) (b := 0) (by decide)
theorem overlap_self (T : InversionChartPair X) (a : Fin T.toFiniteAtlas.numCharts) : T.toFiniteAtlas.overlap a a = univ := ClutchingConstruction.overlap_self T a
theorem transition_origin_infinity_apply (T : InversionChartPair X) {y : RealFourSpace} (hy : y ≠ 0) : T.toFiniteAtlas.transition T.originChartIndex T.infinityChartIndex y = quaternionNegInv y :=
  T.transition_eq_quaternionNegInv 0 1 (by decide) y hy
theorem transition_infinity_origin_apply (T : InversionChartPair X) {y : RealFourSpace} (hy : y ≠ 0) : T.toFiniteAtlas.transition T.infinityChartIndex T.originChartIndex y = quaternionNegInv y :=
  T.transition_eq_quaternionNegInv 1 0 (by decide) y hy
theorem transition_self_apply (T : InversionChartPair X) (a : Fin T.toFiniteAtlas.numCharts) (y : RealFourSpace) : T.toFiniteAtlas.transition a a y = y :=
  congrFun (ClutchingConstruction.transition_self T a) y
theorem quaternionNegInv_ne_zero {y : RealFourSpace} (hy : y ≠ 0) : quaternionNegInv y ≠ 0 := ClutchingConstruction.quaternionNegInv_ne_zero constantCurvatureModels hy
theorem quaternionNegInv_quaternionNegInv (y : RealFourSpace) : quaternionNegInv (quaternionNegInv y) = y := ClutchingConstruction.quaternionNegInv_quaternionNegInv constantCurvatureModels y

theorem isSmoothSection_iff (T : InversionChartPair X) {κ : TransitionCocycle T.toFiniteAtlas W} (hκ : κ.IsOrthogonalCocycle) (u : T.toFiniteAtlas.LocalFamily W) :
    κ.IsSmoothSection u ↔ ContDiff ℝ ∞ (u T.originChartIndex) ∧ ContDiff ℝ ∞ (u T.infinityChartIndex) ∧
      ∀ y, y ≠ 0 → u T.originChartIndex y = κ T.originChartIndex T.infinityChartIndex y (u T.infinityChartIndex (quaternionNegInv y)) := by
  constructor
  · rintro ⟨hs, hsec⟩
    refine ⟨?_, ?_, fun y hy => ?_⟩
    · have := hs T.originChartIndex; rw [chartTarget_eq_univ] at this; exact contDiffOn_univ.mp this
    · have := hs T.infinityChartIndex; rw [chartTarget_eq_univ] at this; exact contDiffOn_univ.mp this
    · have hx : y ∈ T.toFiniteAtlas.overlap T.originChartIndex T.infinityChartIndex := by rw [overlap_origin_infinity_eq_compl_zero]; exact hy
      have := hsec T.originChartIndex T.infinityChartIndex y hx
      rwa [transition_origin_infinity_apply T hy] at this
  · rintro ⟨h0, h1, h01⟩
    refine ⟨fun a => ?_, fun a b x hx => ?_⟩
    · rw [chartTarget_eq_univ]
      rcases eq_originChartIndex_or_eq_infinityChartIndex T a with rfl | rfl
      · exact h0.contDiffOn
      · exact h1.contDiffOn
    · rcases eq_originChartIndex_or_eq_infinityChartIndex T a with rfl | rfl <;> rcases eq_originChartIndex_or_eq_infinityChartIndex T b with rfl | rfl
      · rw [transition_self_apply, hκ.apply_self_eq_one T.originChartIndex x (by rw [chartTarget_eq_univ]; trivial)]; rfl
      · have hy : x ≠ 0 := by rw [overlap_origin_infinity_eq_compl_zero] at hx; exact hx
        rw [transition_origin_infinity_apply T hy]; exact h01 x hy
      · have hy : x ≠ 0 := by rw [overlap_infinity_origin_eq_compl_zero] at hx; exact hx
        have hc := hκ.mul_comp_eq T.infinityChartIndex T.originChartIndex T.infinityChartIndex x ⟨hx, by rw [overlap_self]; trivial⟩
        rw [transition_infinity_origin_apply T hy, hκ.apply_self_eq_one T.infinityChartIndex x (by rw [chartTarget_eq_univ]; trivial)] at hc
        rw [transition_infinity_origin_apply T hy, h01 (quaternionNegInv x) (quaternionNegInv_ne_zero hy), quaternionNegInv_quaternionNegInv]
        have := congrArg (fun L : W →L[ℝ] W => L (u T.infinityChartIndex x)) hc
        simpa using this.symm
      · rw [transition_self_apply, hκ.apply_self_eq_one T.infinityChartIndex x (by rw [chartTarget_eq_univ]; trivial)]; rfl

theorem mem_smoothSections_iff (T : InversionChartPair X) {κ : TransitionCocycle T.toFiniteAtlas W} (hκ : κ.IsOrthogonalCocycle) (u : T.toFiniteAtlas.LocalFamily W) :
    u ∈ κ.smoothSections ↔ ContDiff ℝ ∞ (u T.originChartIndex) ∧ ContDiff ℝ ∞ (u T.infinityChartIndex) ∧
      ∀ y, y ≠ 0 → u T.originChartIndex y = κ T.originChartIndex T.infinityChartIndex y (u T.infinityChartIndex (quaternionNegInv y)) := by
  rw [← isSmoothSection_iff T hκ]
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, fun a x hx => ?_⟩
    rw [chartTarget_eq_univ] at hx
    exact absurd trivial hx

theorem mem_smoothSections_iff_isWeightedSection_zero (T : InversionChartPair X) {κ : TransitionCocycle T.toFiniteAtlas W} (hκ : κ.IsOrthogonalCocycle) (ρ : RealFourSpace → W →L[ℝ] W)
    (hρ : ∀ y, y ≠ 0 → κ T.originChartIndex T.infinityChartIndex y = ρ y) (u : T.toFiniteAtlas.LocalFamily W) :
    u ∈ κ.smoothSections ↔ IsWeightedSection 0 ρ (u T.originChartIndex) (u T.infinityChartIndex) := by
  rw [mem_smoothSections_iff T hκ]
  constructor
  · rintro ⟨h0, h1, h⟩
    exact ⟨h0, h1, fun y hy => by rw [h y hy, hρ y hy]; simp⟩
  · rintro ⟨h0, h1, h⟩
    exact ⟨h0, h1, fun y hy => by rw [h y hy, hρ y hy]; simp⟩
end

end RoundSphereClutching
end MonopoleEquations
