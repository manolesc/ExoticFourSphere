import MonopoleEquations.NeckMetricEstimates.CoframeCorrectionLogScale
open scoped RealInnerProductSpace ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace ScaledCoframeBounds
open HolomorphicMapRealForm BubbleGluing

theorem eventually_snd_mem_ball {z : ℝ × RealFourSpace} (hz : z.2 ∈ ball (0 : RealFourSpace) 1) : ∀ᶠ w in 𝓝 z, w.2 ∈ ball (0 : RealFourSpace) 1 :=
  (isOpen_ball.preimage continuous_snd).mem_nhds hz

variable {CB r : ℝ} {ι : Type} {J : ι → ScaledChart}

theorem hasUniformDerivBounds_coframe_of_large_width (hC : 1 ≤ CB) (hJ : ∀ i, ChartHypotheses (J i) CB r) (hZ : ∀ i, ScaledCoframeHypotheses (J i))
    (hM : ∀ i, 10 * (J i).centerHeight < (J i).bubblingData.widthAt (J i).exponent (J i).center) :
    HasUniformDerivBounds 13 (fun i => (J i).domain) 1 (fun i => (J i).scaledWidthShiftedCoframe) := by
  have h1 := HasUniformDerivBounds.mono 1 13 (fun i => (J i).domain) (hasUniformDerivBounds_scaledCoframe hC hJ) (by norm_num) (fun _ => subset_rfl)
    ⟨1, zero_le_one, fun _ _ => by simp⟩
  refine h1.congr_eventuallyEq fun i z hz => (eventually_snd_mem_ball hz.2).mono fun w hw => ?_
  rw [scaledWidthShiftedCoframe_eq, coframeCorrectionTerm_eq_zero_of_large_width (hJ i) (hZ i) (hM i) hw, add_zero]

theorem hasUniformDerivBounds_coframe_of_small_width (hC : 1 ≤ CB) (hJ : ∀ i, ChartHypotheses (J i) CB r) (hZ : ∀ i, ScaledCoframeHypotheses (J i))
    (hM : ∀ i, (J i).bubblingData.widthAt (J i).exponent (J i).center ≤ 10 * (J i).centerHeight)
    (hmu : HasUniformDerivBounds 14 (fun _ : ι => ball (0 : RealFourSpace) 1) 1 (fun i ξ => (J i).bubblingData.widthCutoff (J i).exponent ((J i).chartMap ξ)))
    (hD : HasUniformDerivBounds 14 (fun _ : ι => ball (0 : RealFourSpace) 1) 1 (fun i => logScaleIncrement (J i))) (hr : 0 < r) :
    HasUniformDerivBounds 13 (fun i => (J i).domain) 1 (fun i => (J i).scaledWidthShiftedCoframe) := by
  have m13 : ∀ {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {g : ι → RealFourSpace → A},
      HasUniformDerivBounds 14 (fun _ : ι => ball (0 : RealFourSpace) 1) 1 g → HasUniformDerivBounds 13 (fun _ : ι => ball (0 : RealFourSpace) 1) 1 g :=
    fun hg => HasUniformDerivBounds.mono 1 13 _ hg (by norm_num) (fun _ => subset_rfl) ⟨1, zero_le_one, fun _ _ => by simp⟩
  have hexp := (uniformDerivBoundsSpecialFunctions_holds 13 (fun _ : ι => ball (0 : RealFourSpace) 1) 1 1 one_pos).2.1 _ (m13 hD)
  have hme := HasUniformDerivBounds.mono 1 13 _ (HasUniformDerivBounds.bilinear (ContinuousLinearMap.mul ℝ ℝ) (m13 hmu) hexp) le_rfl
    (fun _ => subset_rfl) ⟨1, zero_le_one, fun _ _ => by simp⟩
  have hdL : HasUniformDerivBounds 13 (fun _ : ι => ball (0 : RealFourSpace) 1) 1
      (fun i => fderiv ℝ (fun y => (J i).bubblingData.logScales (J i).exponent 3 ((J i).chartMap y))) :=
    ((HasUniformDerivBounds.succ_iff _).1 hD).2.congr_eventuallyEq fun i x _ => Filter.Eventually.of_forall fun y => by rw [fderiv_logScaleIncrement]
  have hp := HasUniformDerivBounds.mono 1 13 _ (HasUniformDerivBounds.bilinear (ContinuousLinearMap.lsmul ℝ ℝ) hme hdL) le_rfl
    (fun _ => subset_rfl) ⟨1, zero_le_one, fun _ _ => by simp⟩
  have hG := HasUniformDerivBounds.smul (fun i => (J i).bubblingData.widthAt (J i).exponent (J i).center / ((J i).scale * (J i).centerHeight)) hp
  have hG' : HasUniformDerivBounds 13 (fun _ : ι => ball (0 : RealFourSpace) 1) 1 (fun i => weightedLogScaleFDeriv (J i)) := by
    refine HasUniformDerivBounds.mono 1 13 _ hG le_rfl (fun _ => subset_rfl) ⟨10 / r, by positivity, fun i _ => ?_⟩
    have ha := centerHeight_pos (hJ i)
    have hM0 : 0 < (J i).bubblingData.widthAt (J i).exponent (J i).center := widthOfDepth_pos (hZ i).numericalHypotheses _ _
    simp only [Pi.one_apply, mul_one]
    rw [(hJ i).scale_eq, abs_of_pos (by positivity), div_le_div_iff₀ (by positivity) hr]
    nlinarith [hM i]
  have hE := HasUniformDerivBounds.continuousLinearMap_comp covectorFirstComplexComponentCLM hG'
  have hE' := hasUniformDerivBounds_comp 12 (fun i => (J i).domain) (fun _ : ι => ball (0 : RealFourSpace) 1) (fun i ξ => covectorFirstComplexComponentCLM (weightedLogScaleFDeriv (J i) ξ))
    (fun _ => Prod.snd) (ContinuousLinearMap.snd ℝ ℝ RealFourSpace) hE (fun i w hw => hw.2)
    (fun i x _ => isSmoothNear_continuousLinearMap (ContinuousLinearMap.snd ℝ ℝ RealFourSpace) x)
    (fun i => funext fun _ => (ContinuousLinearMap.snd ℝ ℝ RealFourSpace).fderiv)
  have h1 := HasUniformDerivBounds.mono 1 13 (fun i => (J i).domain) (hasUniformDerivBounds_scaledCoframe hC hJ) (by norm_num) (fun _ => subset_rfl)
    ⟨1, zero_le_one, fun _ _ => by simp⟩
  refine (h1.add hE').congr_eventuallyEq fun i z hz => (eventually_snd_mem_ball hz.2).mono fun w hw => ?_
  rw [scaledWidthShiftedCoframe_eq, coframeCorrectionTerm_eq_weightedLogScaleFDeriv (hJ i) (hZ i) hw]; rfl

theorem hasUniformDerivBounds_scaledWidthShiftedCoframe (hC : 1 ≤ CB) (hJ : ∀ i, ChartHypotheses (J i) CB r) (hZ : ∀ i, ScaledCoframeHypotheses (J i))
    (hmu : HasUniformDerivBounds 14 (fun _ : ι => ball (0 : RealFourSpace) 1) 1 (fun i ξ => (J i).bubblingData.widthCutoff (J i).exponent ((J i).chartMap ξ)))
    (hD : HasUniformDerivBounds 14 (fun _ : ι => ball (0 : RealFourSpace) 1) 1 (fun i => logScaleIncrement (J i))) (hr : 0 < r) :
    HasUniformDerivBounds 13 (fun i => (J i).domain) 1 (fun i => (J i).scaledWidthShiftedCoframe) := by
  refine HasUniformDerivBounds.of_subtype_of_subtype_not (fun i => (J i).bubblingData.widthAt (J i).exponent (J i).center ≤ 10 * (J i).centerHeight) (fun _ => zero_le_one) ?_ ?_
  · exact hasUniformDerivBounds_coframe_of_small_width (J := fun i : {i // (J i).bubblingData.widthAt (J i).exponent (J i).center ≤ 10 * (J i).centerHeight} => J i) hC
      (fun i => hJ i) (fun i => hZ i) (fun i => i.2) (hmu.reindex Subtype.val) (hD.reindex Subtype.val) hr
  · exact hasUniformDerivBounds_coframe_of_large_width (J := fun i : {i // ¬ (J i).bubblingData.widthAt (J i).exponent (J i).center ≤ 10 * (J i).centerHeight} => J i) hC
      (fun i => hJ i) (fun i => hZ i) (fun i => lt_of_not_ge i.2)

theorem inv_mul_norm_le_norm_scaledWidthShiftedCoframe {I : ScaledChart} (h : ChartHypotheses I CB r) (hz : ScaledCoframeHypotheses I) (C : ℝ) (hC : CB ≤ C) (hn : ∀ w ∈ I.domain, ‖I.scaledWidthShiftedCoframe w‖ ≤ C)
    {w : ℝ × RealFourSpace} (hw : w ∈ I.domain) (v : RealFourSpace) : (1 + C + C * C)⁻¹ * ‖v‖ ≤ ‖I.scaledWidthShiftedCoframe w v‖ := by
  have C0 : 0 ≤ C := le_trans (le_trans zero_le_one h.one_le_chartBound) hC
  refine inv_mul_norm_le_norm_apply_of_blockTriangular _ C C0 (fun s => ?_) (hn w hw) (fun v => ?_) v
  · rw [scaledWidthShiftedCoframe_eq, ContinuousLinearMap.add_apply, scaledCoframe_eq_explicitCoframe_of_mem_ball h hw.2, explicitCoframe_complexInl, coframeCorrectionTerm_apply_inl h hz hw.2, add_zero]
  · rw [scaledWidthShiftedCoframe_eq, ContinuousLinearMap.add_apply, map_add, secondComplexCoord_coframeCorrectionTerm, add_zero, scaledCoframe_eq_explicitCoframe_of_mem_ball h hw.2, secondComplexCoord_explicitCoframe]
    exact le_trans (h.adaptedChart.norm_le_fderiv_coord w.1 hw.1 _ (scaledSecondCoord_mem_ball h hw.2) (secondComplexCoord v))
      (mul_le_mul_of_nonneg_right hC (norm_nonneg _))

end ScaledCoframeBounds
end MonopoleEquations
