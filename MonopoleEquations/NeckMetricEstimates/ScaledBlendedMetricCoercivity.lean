import MonopoleEquations.NeckMetricEstimates.ChartLogVolumeRatio
open scoped RealInnerProductSpace ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace ScaledChartComparisonBounds
open HolomorphicMapRealForm BubbleGluing

variable {κ A CB r : ℝ}

theorem hasUniformDerivBounds_chartLogVolumeRatio [Fact CoframeComplexSecondDerivCalculus] (hS : UniformScaledChartBounds κ A CB r) (hT : UniformScaledCoframeBounds κ A CB r) (hr : 0 < r) (hr4 : r ≤ 1 / 4)
    (hCB : 1 ≤ CB) (c : ℝ) (hc : 0 < c) :
    HasUniformDerivBounds 12 (fun I : {I : AdmissibleChart κ A CB r // I.1.IsUniformlyPositiveOnImage c} => I.1.1.domain) 1 (fun I => I.1.1.chartLogVolumeRatio) := by
  obtain ⟨c'', hc'', hlb⟩ := exists_pos_mul_sq_le_comparisonForm hS hT hr hr4 hCB
  suffices h : HasUniformDerivBounds 12 (fun q : ChartPointPair κ A CB r c => ({q.1.2} : Set (ℝ × RealFourSpace))) 1 (fun q => q.1.1.1.chartLogVolumeRatio) by
    obtain ⟨h1, C, hC, h2⟩ := h
    exact ⟨fun I z hz => h1 ⟨(I.1, z), I.2, hz⟩ z rfl, C, hC,
      fun I z hz j hj => h2 ⟨(I.1, z), I.2, hz⟩ z rfl j hj⟩
  let Z : ChartPointPair κ A CB r c → Prop := fun q => ∀ᶠ w in 𝓝 q.1.2, q.1.1.1.chartLogVolumeRatio w = 0
  refine HasUniformDerivBounds.of_subtype_of_subtype_not Z (fun _ => zero_le_one) ?_ ?_
  · refine (HasUniformDerivBounds.const 12 _ _ (fun _ => (0 : ℝ)) ⟨0, fun _ => by simp⟩ (fun _ => zero_le_one)).congr_eventuallyEq
      fun q z hz => ?_
    rw [mem_singleton_iff.1 hz]; exact q.2
  · have hlowq : ∀ q : {q : ChartPointPair κ A CB r c // ¬ Z q}, ∀ v,
        (c * c'') * ‖v‖ ^ 2 ≤ ⟪q.1.1.1.1.scaledComplexSecondDerivMatrix q.1.1.2 v, v⟫ := by
      rintro ⟨⟨⟨I, z⟩, hLw, hz⟩, hZ⟩ v
      change ¬ ∀ᶠ w in 𝓝 z, I.1.chartLogVolumeRatio w = 0 at hZ
      have hLow := hLw z.1 hz.1 z.2 hz.2
      obtain ⟨hd, -⟩ := differentiableAt_localChart_and_bounds hS hr hr4 I hz.2
      rcases hLow.2.2 with ⟨-, -, hbd⟩ | h0
      · have e : ⟪I.1.scaledComplexSecondDerivMatrix z v, v⟫ = ⟪(I.1.baseChartData z.1).complexSecondDerivMatrix I.1.exponent 0 (I.1.localChart z.2) (I.1.scaling v), I.1.scaling v⟫ := by
          show ⟪(I.1.scaling ∘L (I.1.baseChartData z.1).complexSecondDerivMatrix I.1.exponent 0 (I.1.localChart z.2) ∘L I.1.scaling) v, v⟫ = _
          rw [ScaledCuspChart.scaling_eq_diagonalCLM, inner_diagonalCLM_conj_apply]
        show c * c'' * ‖v‖ ^ 2 ≤ ⟪I.1.scaledComplexSecondDerivMatrix z v, v⟫
        rw [e]
        calc c * c'' * ‖v‖ ^ 2 = c * (c'' * ‖v‖ ^ 2) := by ring
          _ ≤ c * (I.1.baseChartData z.1).comparisonForm I.1.exponent 0 (I.1.localChart z.2) (I.1.scaling v) :=
            mul_le_mul_of_nonneg_left (hlb I z hz v) hc.le
          _ ≤ _ := hbd (I.1.scaling v)
      · exact absurd (chartLogVolumeRatio_eventually_eq_zero hd h0) hZ
    have restr : ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {k : ℕ} {g : AdmissibleChart κ A CB r → ℝ × RealFourSpace → X},
        HasUniformDerivBounds k (fun I : AdmissibleChart κ A CB r => I.1.domain) 1 g →
        HasUniformDerivBounds k (fun q : {q : ChartPointPair κ A CB r c // ¬ Z q} => ({q.1.1.2} : Set (ℝ × RealFourSpace))) 1 (fun q => g q.1.1.1) :=
      fun h => (h.reindex (fun q : {q : ChartPointPair κ A CB r c // ¬ Z q} => q.1.1.1)).mono 1 _ _ le_rfl
        (fun q => singleton_subset_iff.2 q.1.2.2) ⟨1, zero_le_one, fun _ _ => by simp⟩
    have hST : ∀ I : AdmissibleChart κ A CB r, MapsTo Prod.snd I.1.domain (ball (0 : RealFourSpace) 1) := fun I z hz => hz.2
    have hHlq := restr (hasUniformDerivBounds_scaledComplexSecondDerivMatrix hT)
    have hcc : 0 < c * c'' := mul_pos hc hc''
    have hlogq := ((uniformBoundsInvLogDetInvSqrt 12 (fun q : {q : ChartPointPair κ A CB r c // ¬ Z q} => ({q.1.1.2} : Set (ℝ × RealFourSpace))) 1 (c * c'')
      (fun q => q.1.1.1.1.scaledComplexSecondDerivMatrix) (fun q => q.1.1.1.1.scaledComplexSecondDerivMatrix) hcc hHlq).1
      (fun q x hx v => by rw [mem_singleton_iff.1 hx]; exact mul_norm_le_norm_apply_of_coercive hcc (hlowq q) v)).2.1
    have hzeq := restr (hasUniformDerivBounds_of_le_order (hasUniformDerivBounds_comp_snd (k := 13) hS.2.2.1 hST) (by norm_num : 12 ≤ 14))
    have huq := restr (hasUniformDerivBounds_of_le_order hT.2.2.1 (by norm_num : 12 ≤ 14))
    have hG := (hasUniformDerivBounds_bilinear_apply (ContinuousLinearMap.mul ℝ ℝ) hzeq (hlogq.continuousLinearMap_comp ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ))).sub
      (hasUniformDerivBounds_bilinear_apply (ContinuousLinearMap.mul ℝ ℝ) hzeq huq)
    refine hG.congr_eventuallyEq fun q z hz => ?_
    rw [mem_singleton_iff.1 hz]
    obtain ⟨⟨⟨I, z0⟩, hLw, hz0⟩, hZ⟩ := q
    obtain ⟨-, -, -, ha0, -⟩ := differentiableAt_localChart_and_bounds hS hr hr4 I hz0.2
    have hr' : 0 < I.1.scale := by rw [I.2.numericalHypotheses_and_params_eq.2.2.2]; exact hr
    have hsm : IsSmoothNear I.1.scaledComplexSecondDerivMatrix z0 := (hasUniformDerivBounds_scaledComplexSecondDerivMatrix hT).1 I z0 hz0
    have hcont : ContinuousAt (fun w => (I.1.scaledComplexSecondDerivMatrix w).det) z0 :=
      ContinuousLinearMap.continuous_det.continuousAt.comp hsm.self_of_nhds.continuousAt
    have hdet : (I.1.scaledComplexSecondDerivMatrix z0).det ≠ 0 :=
      InvertibleOperatorSmoothness.det_ne_zero_of_lower_bound hcc (mul_norm_le_norm_apply_of_coercive hcc (hlowq ⟨⟨(I, z0), hLw, hz0⟩, hZ⟩))
    filter_upwards [hcont.eventually_ne hdet] with w hw
    rw [chartLogVolumeRatio_eq_log_abs_det hr' (by linarith) hw]
    simp

theorem exists_pos_mul_sq_le_inner_scaledBlendedMetricMatrix (hS : UniformScaledChartBounds κ A CB r) (hT : UniformScaledCoframeBounds κ A CB r) (hr : 0 < r) (hr4 : r ≤ 1 / 4) (hCB : 1 ≤ CB)
    (c : ℝ) (hc : 0 < c) : ∃ c' > 0, ∀ I : AdmissibleChart κ A CB r, I.1.IsUniformlyPositiveOnImage c → ∀ z ∈ I.1.domain, I.1.scaledBlendedMetricMatrix z ∈ posDefComplexLinearOperators ∧
      ∀ v, c' * ‖v‖ ^ 2 ≤ ⟪I.1.scaledBlendedMetricMatrix z v, v⟫ := by
  obtain ⟨c'', hc'', hlb⟩ := exists_pos_mul_sq_le_comparisonForm hS hT hr hr4 hCB
  refine ⟨c * c'', mul_pos hc hc'', fun I hLw z hz => ?_⟩
  have hLow := hLw z.1 hz.1 z.2 hz.2
  obtain ⟨-, -, -, ha0, -⟩ := differentiableAt_localChart_and_bounds hS hr hr4 I hz.2
  have hr0 : I.1.scale ≠ 0 := by rw [I.2.numericalHypotheses_and_params_eq.2.2.2]; exact hr.ne'
  have hHm : I.1.scaledBlendedMetricMatrix z = diagonalCLM (I.1.scale * I.1.centerHeight) I.1.scale ∘L (I.1.baseChartData z.1).blendedMetricMatrix I.1.exponent 0 (I.1.localChart z.2) ∘L
      diagonalCLM (I.1.scale * I.1.centerHeight) I.1.scale := rfl
  refine ⟨?_, fun v => ?_⟩
  · rw [hHm]; exact diagonalCLM_conj_mem_posDefComplexLinearOperators (mul_ne_zero hr0 (by linarith)) hr0 hLow.1
  · rw [hHm, inner_diagonalCLM_conj_apply, ← ScaledCuspChart.scaling_eq_diagonalCLM]
    calc c * c'' * ‖v‖ ^ 2 = c * (c'' * ‖v‖ ^ 2) := by ring
      _ ≤ c * (I.1.baseChartData z.1).comparisonForm I.1.exponent 0 (I.1.localChart z.2) (I.1.scaling v) :=
        mul_le_mul_of_nonneg_left (hlb I z hz v) hc.le
      _ ≤ _ := hLow.2.1 (I.1.scaling v)

end ScaledChartComparisonBounds
end MonopoleEquations
