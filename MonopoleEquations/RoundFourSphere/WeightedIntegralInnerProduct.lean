import MonopoleEquations.RoundFourSphere.ClutchedBundleStatements
open scoped ContDiff Topology RealInnerProductSpace Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace WeightedIntegralInnerProduct

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem norm_mul_inner_le (e : RealFourSpace → E →L[ℝ] W) (wt : RealFourSpace → ℝ) (C : ℝ) (hC : ∀ y, ‖e y‖ ≤ C) (x x' : E) (y : RealFourSpace) :
    ‖wt y * ⟪e y x, e y x'⟫‖ ≤ ‖wt y‖ * (C * C) * ‖x‖ * ‖x'‖ := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC y)
  have h1 : ‖e y x‖ ≤ C * ‖x‖ := ((e y).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hC y) (norm_nonneg _))
  have h2 : ‖e y x'‖ ≤ C * ‖x'‖ := ((e y).le_opNorm x').trans (mul_le_mul_of_nonneg_right (hC y) (norm_nonneg _))
  calc ‖wt y * ⟪e y x, e y x'⟫‖ = ‖wt y‖ * ‖⟪e y x, e y x'⟫‖ := norm_mul _ _
    _ ≤ ‖wt y‖ * (‖e y x‖ * ‖e y x'‖) := by gcongr; exact norm_inner_le_norm _ _
    _ ≤ ‖wt y‖ * ((C * ‖x‖) * (C * ‖x'‖)) := by
        gcongr
    _ = ‖wt y‖ * (C * C) * ‖x‖ * ‖x'‖ := by ring

theorem integrable_mul_inner (e : RealFourSpace → E →L[ℝ] W) (wt : RealFourSpace → ℝ) (C : ℝ) (hC : ∀ y, ‖e y‖ ≤ C)
    (hc : ∀ x, Continuous fun y => e y x) (hwc : Continuous wt) (hwi : Integrable wt) (x x' : E) :
    Integrable (fun y => wt y * ⟪e y x, e y x'⟫) := by
  refine ((hwi.norm.mul_const (C * C)).mul_const ‖x‖ |>.mul_const ‖x'‖).mono' ?_ ?_
  · exact (hwc.mul ((hc x).inner (hc x'))).aestronglyMeasurable
  · exact ae_of_all _ fun y => norm_mul_inner_le e wt C hC x x' y

def weightedIntegralInnerLinear (e : RealFourSpace → E →L[ℝ] W) (wt : RealFourSpace → ℝ) (C : ℝ) (hC : ∀ y, ‖e y‖ ≤ C)
    (hc : ∀ x, Continuous fun y => e y x) (hwc : Continuous wt) (hwi : Integrable wt) :
    E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x x' => ∫ y, wt y * ⟪e y x, e y x'⟫)
    (fun x₁ x₂ x' => by
      simp only [map_add, inner_add_left, mul_add]
      exact integral_add (integrable_mul_inner e wt C hC hc hwc hwi _ _) (integrable_mul_inner e wt C hC hc hwc hwi _ _))
    (fun c x x' => by
      simp only [map_smul, real_inner_smul_left, smul_eq_mul]
      rw [← integral_const_mul]; congr 1; funext y; ring)
    (fun x x₁ x₂ => by
      simp only [map_add, inner_add_right, mul_add]
      exact integral_add (integrable_mul_inner e wt C hC hc hwc hwi _ _) (integrable_mul_inner e wt C hC hc hwc hwi _ _))
    (fun c x x' => by
      simp only [map_smul, real_inner_smul_right, smul_eq_mul]
      rw [← integral_const_mul]; congr 1; funext y; ring)

def weightedIntegralInner (e : RealFourSpace → E →L[ℝ] W) (wt : RealFourSpace → ℝ) (C : ℝ) (hC : ∀ y, ‖e y‖ ≤ C)
    (hc : ∀ x, Continuous fun y => e y x) (hwc : Continuous wt) (hwi : Integrable wt) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  (weightedIntegralInnerLinear e wt C hC hc hwc hwi).mkContinuous₂ ((∫ y, ‖wt y‖) * (C * C)) fun x x' => by
    change ‖∫ y, wt y * ⟪e y x, e y x'⟫‖ ≤ _
    calc ‖∫ y, wt y * ⟪e y x, e y x'⟫‖ ≤ ∫ y, ‖wt y‖ * (C * C) * ‖x‖ * ‖x'‖ :=
          norm_integral_le_of_norm_le ((hwi.norm.mul_const (C * C)).mul_const ‖x‖ |>.mul_const ‖x'‖)
            (ae_of_all _ fun y => norm_mul_inner_le e wt C hC x x' y)
      _ = (∫ y, ‖wt y‖) * (C * C) * ‖x‖ * ‖x'‖ := by
          rw [integral_mul_const, integral_mul_const, integral_mul_const]

theorem weightedIntegralInner_apply (e : RealFourSpace → E →L[ℝ] W) (wt : RealFourSpace → ℝ) (C : ℝ) (hC : ∀ y, ‖e y‖ ≤ C)
    (hc : ∀ x, Continuous fun y => e y x) (hwc : Continuous wt) (hwi : Integrable wt) (x x' : E) :
    weightedIntegralInner e wt C hC hc hwc hwi x x' = ∫ y, wt y * ⟪e y x, e y x'⟫ := rfl

theorem eq_zero_of_not_weightedIntegralInner_pos (e : RealFourSpace → E →L[ℝ] W) (wt : RealFourSpace → ℝ) (C : ℝ) (hC : ∀ y, ‖e y‖ ≤ C)
    (hc : ∀ x, Continuous fun y => e y x) (hwc : Continuous wt) (hwi : Integrable wt)
    (hpos : ∀ y, 0 < wt y) (x : E) (h0 : ¬ 0 < weightedIntegralInner e wt C hC hc hwc hwi x x) : ∀ y, e y x = 0 := by
  rw [weightedIntegralInner_apply] at h0
  have hnn : 0 ≤ fun y => wt y * ⟪e y x, e y x⟫ := fun y =>
    mul_nonneg (hpos y).le real_inner_self_nonneg
  have hI := integrable_mul_inner e wt C hC hc hwc hwi x x
  have heq : ∫ y, wt y * ⟪e y x, e y x⟫ = 0 := le_antisymm (not_lt.1 h0) (integral_nonneg hnn)
  have hae := (integral_eq_zero_iff_of_nonneg hnn hI).1 heq
  have hcont : Continuous fun y => wt y * ⟪e y x, e y x⟫ := hwc.mul ((hc x).inner (hc x))
  have hall := (Continuous.ae_eq_iff_eq volume hcont continuous_const).1 hae
  intro y
  have : wt y * ⟪e y x, e y x⟫ = 0 := congrFun hall y
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h (hpos y).ne'
  · exact inner_self_eq_zero.1 h
end

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (T : InversionChartPair X)

theorem chartTarget_eq_univ (a : Fin T.toFiniteAtlas.numCharts) : T.toFiniteAtlas.chartTarget a = univ := T.chart_target_eq_univ a

theorem mem_chartTarget (a : Fin T.toFiniteAtlas.numCharts) (y : RealFourSpace) : y ∈ T.toFiniteAtlas.chartTarget a := by rw [chartTarget_eq_univ]; trivial

theorem eq_originChartIndex_or_eq_infinityChartIndex (a : Fin T.toFiniteAtlas.numCharts) : a = T.originChartIndex ∨ a = T.infinityChartIndex := by
  rcases a with ⟨i, hi⟩
  change i < 2 at hi
  interval_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem mem_overlap_of_ne_zero {w : RealFourSpace} (hw : w ≠ 0) : w ∈ T.toFiniteAtlas.overlap T.infinityChartIndex T.originChartIndex := by
  change w ∈ (T.chart 1).target ∩ (T.chart 1).symm ⁻¹' (T.chart 0).source
  refine ⟨?_, ?_⟩
  · rw [T.chart_target_eq_univ]; trivial
  · exact (T.symm_mem_source_iff_ne_zero 1 0 (by decide) w).2 hw

theorem exists_symm_bilinear_eq_integral_inner_pos [Fact PointEvaluationProperties] [Fact ContinuousExtensionProperties] {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] (κ : TransitionCocycle T.toFiniteAtlas W) (σ : InnerProductScale κ.smoothSections) (m : ℕ) (wt : RealFourSpace → ℝ) (hκ : κ.IsOrthogonalCocycle)
    (hσ : IsEquivalentToCoordinateNorm σ) (hm : 4 ≤ m) (hwc : Continuous wt) (hwi : Integrable wt) :
    ∃ b : σ.CompletedLevel m →L[ℝ] σ.CompletedLevel m →L[ℝ] ℝ, (∀ x y, b x y = b y x) ∧
      (∀ u w, b (σ.toCompletedLevel m u) (σ.toCompletedLevel m w) = ∫ y, wt y * ⟪u.1 T.originChartIndex y, w.1 T.originChartIndex y⟫) ∧
      ((∀ y, 0 < wt y) → ∀ x, x ≠ 0 → 0 < b x x) := by
  obtain ⟨hev, -, ⟨C, hC⟩, hinj, hcont⟩ := (Fact.out : PointEvaluationProperties) X T.toFiniteAtlas W κ hκ σ hσ m hm
  have hC' : ∀ y, ‖pointEvaluation σ m T.originChartIndex y‖ ≤ C := fun y => hC T.originChartIndex y (mem_chartTarget T _ y)
  have hc : ∀ a (x : σ.CompletedLevel m), Continuous fun y => pointEvaluation σ m a y x := fun a x => by
    have := hcont x a; rw [chartTarget_eq_univ] at this; exact continuousOn_univ.1 this
  refine ⟨weightedIntegralInner (fun y => pointEvaluation σ m T.originChartIndex y) wt C hC' (hc T.originChartIndex) hwc hwi, ?_, ?_, ?_⟩
  · intro x x'; simp only [weightedIntegralInner_apply]; congr 1; funext y; rw [real_inner_comm]
  · intro u w; simp only [weightedIntegralInner_apply]; congr 1; funext y
    rw [hev _ _ (mem_chartTarget T _ y), hev _ _ (mem_chartTarget T _ y)]
  · intro hpos x hx
    by_contra h0
    have h0' := eq_zero_of_not_weightedIntegralInner_pos _ wt C hC' (hc T.originChartIndex) hwc hwi hpos x h0
    apply hx
    have hden : DenseRange (σ.toCompletedLevel m) := ((Fact.out : ContinuousExtensionProperties) _ σ _ σ m m).2.2.1
    have hid : ∀ w, w ≠ 0 →
        pointEvaluation σ m T.infinityChartIndex w x = κ T.infinityChartIndex T.originChartIndex w (pointEvaluation σ m T.originChartIndex (T.toFiniteAtlas.transition T.infinityChartIndex T.originChartIndex w) x) := by
      intro w hw
      have := hden.equalizer (g := fun x => pointEvaluation σ m T.infinityChartIndex w x)
        (h := fun x => κ T.infinityChartIndex T.originChartIndex w (pointEvaluation σ m T.originChartIndex (T.toFiniteAtlas.transition T.infinityChartIndex T.originChartIndex w) x))
        (pointEvaluation σ m T.infinityChartIndex w).continuous ((κ T.infinityChartIndex T.originChartIndex w).continuous.comp (pointEvaluation σ m T.originChartIndex _).continuous) (by
          funext u
          simp only [Function.comp]
          rw [hev _ _ (mem_chartTarget T _ _), hev _ _ (mem_chartTarget T _ _)]
          exact (u.2 : κ.IsSmoothSection u.1 ∧ _).1.2 T.infinityChartIndex T.originChartIndex w (mem_overlap_of_ne_zero T hw))
      exact congrFun this x
    have hf : (fun w => pointEvaluation σ m T.infinityChartIndex w x) = fun _ => 0 := by
      refine Continuous.ext_on (dense_compl_singleton (0 : RealFourSpace)) (hc T.infinityChartIndex x) continuous_const ?_
      intro w hw
      simp only
      rw [hid w hw, h0', map_zero]
    apply hinj
    intro a y _
    rcases eq_originChartIndex_or_eq_infinityChartIndex T a with rfl | rfl
    · exact h0' y
    · exact congrFun hf y
end

end WeightedIntegralInnerProduct

theorem weightedIntegralExtendsContinuously_holds [Fact PointEvaluationProperties] [Fact ContinuousExtensionProperties] : WeightedIntegralExtendsContinuously :=
  fun _X _ _ _ _ _ _ _ T _W _ _ _ κ σ m wt hκ hσ hm hwc hwi =>
    WeightedIntegralInnerProduct.exists_symm_bilinear_eq_integral_inner_pos T κ σ m wt hκ hσ hm hwc hwi

instance instFactWeightedIntegralExtendsContinuously [Fact PointEvaluationProperties] [Fact ContinuousExtensionProperties] : Fact WeightedIntegralExtendsContinuously := ⟨weightedIntegralExtendsContinuously_holds⟩

end MonopoleEquations
