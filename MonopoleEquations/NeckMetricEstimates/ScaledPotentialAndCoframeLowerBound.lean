import MonopoleEquations.NeckMetricEstimates.ScaledCoframeDerivBounds
open scoped RealInnerProductSpace ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace ScaledCoframeBounds
open HolomorphicMapRealForm BubbleGluing

theorem baseMapLift_apply_zero (ψ : ℂ → ℂ) (x : RealFourSpace) : BubblingData.baseMapLift ψ x 0 = x 0 := by simp [BubblingData.baseMapLift, complexPairToRealFourSpace, realFourSpaceToComplexPair]
theorem height_baseMapLift (ψ : ℂ → ℂ) (x : RealFourSpace) : BubblingData.height (BubblingData.baseMapLift ψ x) = BubblingData.height x := by simp [BubblingData.height, baseMapLift_apply_zero]
theorem realFourSpaceToComplexPair_baseMapLift_snd (ψ : ℂ → ℂ) (x : RealFourSpace) : (realFourSpaceToComplexPair (BubblingData.baseMapLift ψ x)).2 = ψ (realFourSpaceToComplexPair x).2 := by
  rw [BubblingData.baseMapLift, realFourSpaceToComplexPair_complexPairToRealFourSpace]

variable {I : ScaledChart} {CB r : ℝ}

theorem baseDepth_chartMap (ξ : RealFourSpace) : I.bubblingData.baseDepth (I.chartMap ξ) = I.bubblingData.baseData.depth (I.complexChart (scaledSecondCoord I ξ)) := by
  simp only [BubblingData.baseDepth, ScaledChart.chartMap, Function.comp_apply, realFourSpaceToComplexPair_baseMapLift_snd, snd_realFourSpaceToComplexPair_localChart]

theorem height_chartMap (ξ : RealFourSpace) : BubblingData.height (I.chartMap ξ) = BubblingData.height (I.localChart ξ) := by
  simp only [ScaledChart.chartMap, Function.comp_apply, height_baseMapLift]

def chartPotential (I : ScaledChart) (ξ : RealFourSpace) : ℝ := I.bubblingData.potentialPerturbation I.exponent (BubblingData.height (I.chartMap ξ), I.bubblingData.baseDepth (I.chartMap ξ)) + 2 * Real.log I.centerHeight

theorem scaledPotential_eq (h : ChartHypotheses I CB r) (w : ℝ × RealFourSpace) : I.scaledPotential w = I.heightFunction (chartParameterPoint I w) + chartPotential I w.2 + 4 * Real.log r := by
  have e1 : (I.baseChartData w.1).potential I.exponent 0 (I.localChart w.2) = I.heightFunction (w.1, (realFourSpaceToComplexPair (I.localChart w.2)).2) +
      I.bubblingData.potentialPerturbation I.exponent (BubblingData.height (I.localChart w.2), I.bubblingData.baseData.depth (I.complexChart (realFourSpaceToComplexPair (I.localChart w.2)).2)) := rfl
  have hr := h.scale_pos
  have ha := centerHeight_pos h
  simp only [ScaledChart.scaledPotential]
  rw [e1, snd_realFourSpaceToComplexPair_localChart, chartPotential, baseDepth_chartMap, height_chartMap, h.scale_eq, Real.log_mul (pow_ne_zero 2 hr.ne') ha.ne', Real.log_pow]
  simp only [chartParameterPoint]; push_cast; ring

variable {ι : Type} {J : ι → ScaledChart}

theorem hasUniformDerivBounds_scaledPotential (hC : 1 ≤ CB) (hJ : ∀ i, ChartHypotheses (J i) CB r)
    (hQ : HasUniformDerivBounds 14 (fun _ : ι => ball (0 : RealFourSpace) 1) 1 (fun i => chartPotential (J i))) :
    HasUniformDerivBounds 14 (fun i => (J i).domain) 1 (fun i => (J i).scaledPotential) := by
  have C0 : (0 : ℝ) ≤ CB := le_trans zero_le_one hC
  have hU := hasUniformDerivBounds_of_jetBoundedOn 15 (fun i => (J i).parameterWindow ×ˢ ball (0 : ℂ) 1) _ CB C0 (fun i => (hJ i).adaptedChart.jetBound.2.2.1)
  have hA := hasUniformDerivBounds_comp 14 (fun i => (J i).domain) _ _ (fun i => chartParameterPoint (J i)) (prodScaledSecondCoordCLM r) hU
    (fun i w hw => chartParameterPoint_mem (hJ i) hw) (fun i x _ => isSmoothNear_chartParameterPoint (hJ i) x) (fun i => fderiv_chartParameterPoint (hJ i))
  have hA' := HasUniformDerivBounds.mono 1 14 (fun i => (J i).domain) hA (by norm_num) (fun _ => subset_rfl) ⟨1, zero_le_one, fun i _ => by simp⟩
  have hB := hasUniformDerivBounds_comp 13 (fun i => (J i).domain) _ _ (fun _ => Prod.snd) (ContinuousLinearMap.snd ℝ ℝ RealFourSpace) hQ
    (fun i w hw => hw.2) (fun i x _ => isSmoothNear_continuousLinearMap (ContinuousLinearMap.snd ℝ ℝ RealFourSpace) x)
    (fun i => funext fun _ => (ContinuousLinearMap.snd ℝ ℝ RealFourSpace).fderiv)
  have hT := (hA'.add hB).add (hasUniformDerivBounds_const 14 (fun i => (J i).domain) (4 * Real.log r))
  refine hT.congr_eventuallyEq fun i z _ => Filter.Eventually.of_forall fun w => ?_
  rw [scaledPotential_eq (hJ i) w]; rfl

theorem inv_mul_norm_le_norm_apply_of_blockTriangular (T : RealFourSpace →L[ℝ] RealFourSpace) (C : ℝ) (hC : 0 ≤ C) (h1 : ∀ s, T (complexInlCLM s) = complexInlCLM s) (h2 : ‖T‖ ≤ C)
    (h3 : ∀ v, ‖secondComplexCoord v‖ ≤ C * ‖secondComplexCoord (T v)‖) (v : RealFourSpace) : (1 + C + C * C)⁻¹ * ‖v‖ ≤ ‖T v‖ := by
  have hv := eq_complexInlCLM_add_complexInrCLM v
  have hTv : T v = complexInlCLM (firstComplexCoord v) + T (complexInrCLM (secondComplexCoord v)) := by
    conv_lhs => rw [hv]
    rw [map_add, h1]
  have b1 : ‖complexInrCLM (secondComplexCoord v)‖ ≤ C * ‖T v‖ := by
    rw [norm_complexInrCLM]; exact le_trans (h3 v) (mul_le_mul_of_nonneg_left (norm_secondComplexCoord_le _) hC)
  have b2 : ‖T (complexInrCLM (secondComplexCoord v))‖ ≤ C * ‖complexInrCLM (secondComplexCoord v)‖ := le_trans (T.le_opNorm _) (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
  have b3 : ‖complexInlCLM (firstComplexCoord v)‖ ≤ ‖T v‖ + C * (C * ‖T v‖) := by
    have : complexInlCLM (firstComplexCoord v) = T v - T (complexInrCLM (secondComplexCoord v)) := by rw [hTv]; abel
    rw [this]
    exact le_trans (norm_sub_le _ _) (add_le_add le_rfl (le_trans b2 (mul_le_mul_of_nonneg_left b1 hC)))
  have b4 : ‖v‖ ≤ ‖complexInlCLM (firstComplexCoord v)‖ + ‖complexInrCLM (secondComplexCoord v)‖ := by
    conv_lhs => rw [hv]
    exact norm_add_le _ _
  have hpos : 0 < 1 + C + C * C := by positivity
  rw [inv_mul_le_iff₀ hpos]
  nlinarith [norm_nonneg (T v)]

theorem explicitCoframe_complexInl (w : ℝ × RealFourSpace) (s : ℂ) : explicitCoframe I w (complexInlCLM s) = complexInlCLM s := by
  refine ext_complexCoords ?_ ?_ <;> simp [explicitCoframe, firstComplexCoord_ofComplexCoords, secondComplexCoord_ofComplexCoords, firstComplexCoord_complexInlCLM, secondComplexCoord_complexInlCLM]

theorem secondComplexCoord_explicitCoframe (w : ℝ × RealFourSpace) (v : RealFourSpace) : secondComplexCoord (explicitCoframe I w v) = fderivChartCoordinate I w.1 (scaledSecondCoord I w.2) (secondComplexCoord v) := by
  simp [explicitCoframe, secondComplexCoord_ofComplexCoords]

theorem scaledCoframe_eq_explicitCoframe_of_mem_ball (h : ChartHypotheses I CB r) {w : ℝ × RealFourSpace} (hw : w.2 ∈ ball (0 : RealFourSpace) 1) : I.scaledCoframe w = explicitCoframe I w := by
  have ht := scaledSecondCoord_mem_ball h hw
  exact scaledCoframe_eq_explicitCoframe_of_differentiableAt I (h.scale_eq ▸ h.scale_pos) (centerHeight_pos h) (differentiableAt_shiftedPhase h ht (h.adaptedChart.jetBound.2.1 _ (initialParameterPoint_mem h hw)).1)

theorem inv_mul_norm_le_norm_scaledCoframe_apply (h : ChartHypotheses I CB r) (C : ℝ) (hC : CB ≤ C) (hn : ∀ w ∈ I.domain, ‖I.scaledCoframe w‖ ≤ C) {w : ℝ × RealFourSpace}
    (hw : w ∈ I.domain) (v : RealFourSpace) : (1 + C + C * C)⁻¹ * ‖v‖ ≤ ‖I.scaledCoframe w v‖ := by
  have C0 : 0 ≤ C := le_trans (le_trans zero_le_one h.one_le_chartBound) hC
  refine inv_mul_norm_le_norm_apply_of_blockTriangular _ C C0 (fun s => ?_) (hn w hw) (fun v => ?_) v
  · rw [scaledCoframe_eq_explicitCoframe_of_mem_ball h hw.2, explicitCoframe_complexInl]
  · rw [scaledCoframe_eq_explicitCoframe_of_mem_ball h hw.2, secondComplexCoord_explicitCoframe]
    exact le_trans (h.adaptedChart.norm_le_fderiv_coord w.1 hw.1 _ (scaledSecondCoord_mem_ball h hw.2) (secondComplexCoord v))
      (mul_le_mul_of_nonneg_right hC (norm_nonneg _))

theorem scaledCoframe_initialParameter (h : ChartHypotheses I CB r) {ξ : RealFourSpace} (hξ : ξ ∈ ball (0 : RealFourSpace) 1) : I.scaledCoframe (I.initialParameter, ξ) = 1 := by
  rw [scaledCoframe_eq_explicitCoframe_of_mem_ball (w := (I.initialParameter, ξ)) h hξ]
  have hd : fderivChartCoordinate I I.initialParameter (scaledSecondCoord I ξ) = ContinuousLinearMap.id ℝ ℂ := by
    have : (fun y => I.complexCoordinate (I.initialParameter, y)) =ᶠ[𝓝 (scaledSecondCoord I ξ)] id :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (scaledSecondCoord_mem_ball h hξ)) fun y hy => h.adaptedChart.coord_base_eq y hy
    rw [fderivChartCoordinate, this.fderiv_eq, fderiv_id]
  rw [explicitCoframe]; simp only [sub_self, smul_zero, ContinuousLinearMap.zero_comp, add_zero, hd]
  exact ofComplexCoords_complexCoords_eq_one

end ScaledCoframeBounds
end MonopoleEquations
