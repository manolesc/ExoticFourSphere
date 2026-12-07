import MonopoleEquations.ControlledCharts.ScaledExpChartDepthBounds
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.ScaledChartPotentialBounds
open MonopoleEquations MonopoleEquations.BubbleGluing

section
variable [Fact OrthogonalComplexStructureFacts] [Fact UniformDerivBoundsClosedUnderAlgebra] [Fact UniformDerivBoundsClosedUnderComp] [Fact UniformDerivBoundsSpecialFunctions] [Fact ProfileFunctionProperties]
  {c : ConstantChoice} {K K1 : Set ℂ} {β T1 S1 Gmax Bmax : ℝ}

theorem hasFDerivAt_add_smul_secondComplexCoord (p2 : ℂ) (β : ℝ) (x : RealFourSpace) :
    HasFDerivAt (fun y : RealFourSpace => p2 + (β : ℂ) * (realFourSpaceToComplexPair y).2) (β • secondComplexCoord) x := by
  have := (β • secondComplexCoord).hasFDerivAt (x := x) |>.const_add p2
  refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
  simp [secondComplexCoord_apply, Complex.real_smul]

theorem norm_fderiv_log_neighbourDepth_le (h : CompactBoundConstants c K K1 β T1 S1 Gmax Bmax) (i : DeepPointIndex c K T1 S1) (x : RealFourSpace) (hx : x ∈ ball (0 : RealFourSpace) 2)
    (j : Fin 3) (Mlb : ℝ) (hM : ∀ d j, ∀ w ∈ K1, ‖fderiv ℝ (c.neighbourDepth d j) w‖ ≤ Mlb) :
    ‖fderiv ℝ (fun x => Real.log (c.lengthOffset + c.neighbourDepth i.face j (scaledExpChart i.point (c.radius * i.shiftedDepth) β (realFourSpaceToComplexPair x)).2)) x‖ ≤ β * Mlb / c.lengthOffset := by
  have hw := h.add_mul_snd_mem_enlargedSet _ i.point_snd_mem x hx
  have hA := h.admissible.one_le_lengthOffset
  have hlb0 := h.neighbourDepth_nonneg i.face j (i.point.2 + β * (realFourSpaceToComplexPair x).2)
  have hd : HasFDerivAt (c.neighbourDepth i.face j) (fderiv ℝ (c.neighbourDepth i.face j) (i.point.2 + β * (realFourSpaceToComplexPair x).2)) (i.point.2 + β * (realFourSpaceToComplexPair x).2) :=
    ((h.isSmoothNear_neighbourDepth i.face j _ hw).self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have h1 := (hd.comp x (hasFDerivAt_add_smul_secondComplexCoord i.point.2 β x)).const_add c.lengthOffset
  have h2 := h1.log (by simp only [Function.comp_apply]; linarith)
  have e : (fun x => Real.log (c.lengthOffset + c.neighbourDepth i.face j (scaledExpChart i.point (c.radius * i.shiftedDepth) β (realFourSpaceToComplexPair x)).2)) =
      fun x => Real.log (c.lengthOffset + (c.neighbourDepth i.face j ∘ fun y : RealFourSpace => i.point.2 + (β : ℂ) * (realFourSpaceToComplexPair y).2) x) := rfl
  rw [e, h2.fderiv, norm_smul, Real.norm_eq_abs, Function.comp_apply,
    abs_of_pos (inv_pos.2 (by linarith : (0 : ℝ) < c.lengthOffset + c.neighbourDepth i.face j (i.point.2 + β * (realFourSpaceToComplexPair x).2)))]
  have h3 : ‖(fderiv ℝ (c.neighbourDepth i.face j) (i.point.2 + β * (realFourSpaceToComplexPair x).2)).comp (β • secondComplexCoord)‖ ≤ Mlb * β := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hM i.face j _ hw) ?_ (norm_nonneg _)
      ((norm_nonneg _).trans (hM i.face j _ hw)))
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos h.scale_pos]
    calc β * ‖secondComplexCoord‖ ≤ β * 1 := mul_le_mul_of_nonneg_left norm_secondComplexCoord_le_one h.scale_pos.le
      _ = β := mul_one β
  have h4 : (c.lengthOffset + c.neighbourDepth i.face j (i.point.2 + β * (realFourSpaceToComplexPair x).2))⁻¹ ≤ c.lengthOffset⁻¹ := inv_anti₀ (by linarith) (by linarith)
  calc (c.lengthOffset + c.neighbourDepth i.face j (i.point.2 + β * (realFourSpaceToComplexPair x).2))⁻¹ *
        ‖(fderiv ℝ (c.neighbourDepth i.face j) (i.point.2 + β * (realFourSpaceToComplexPair x).2)).comp (β • secondComplexCoord)‖ ≤ c.lengthOffset⁻¹ * (Mlb * β) :=
      mul_le_mul h4 h3 (norm_nonneg _) (inv_nonneg.2 (by linarith))
    _ = β * Mlb / c.lengthOffset := by field_simp

theorem norm_fderiv_log_tubeLogWeight_le (h : CompactBoundConstants c K K1 β T1 S1 Gmax Bmax) (i : DeepPointIndex c K T1 S1) (x : RealFourSpace) (hx : x ∈ ball (0 : RealFourSpace) 2)
    (CG : ℝ) (hCG : 0 ≤ CG) (hG1 : ‖fderiv ℝ (fun y => rampedDepthCorrection c.initialDepth i.face (i.point.2 + β * (realFourSpaceToComplexPair y).2)) x‖ ≤ CG)
    (hsG : IsSmoothNear (fun y => rampedDepthCorrection c.initialDepth i.face (i.point.2 + β * (realFourSpaceToComplexPair y).2)) x) (ha : 10 ^ 6 * CG ≤ i.shiftedDepth) :
    ‖fderiv ℝ (fun x => Real.log (c.lengthOffset + tubeLogWeight c.initialDepth i.face (scaledExpChart i.point (c.radius * i.shiftedDepth) β (realFourSpaceToComplexPair x)))) x‖ ≤ 1 / (2 * 10 ^ 5) := by
  have hapos : 0 < i.shiftedDepth := by linarith [(h.le_shiftedDepth i).2]
  set G := fun y => rampedDepthCorrection c.initialDepth i.face (i.point.2 + β * (realFourSpaceToComplexPair y).2) with hGdef
  have hm := one_le_faceMultiplicity_and_le_two i.face; have hr := h.admissible.radius_pos; have hr1 := h.admissible.radius_le
  have e : (fun x => Real.log (c.lengthOffset + tubeLogWeight c.initialDepth i.face (scaledExpChart i.point (c.radius * i.shiftedDepth) β (realFourSpaceToComplexPair x)))) =ᶠ[𝓝 x]
      fun x => Real.log i.shiftedDepth + Real.log (normalizedScaledDepth c i.face i.point β x) := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    have hy' := abs_le.1 (normalizedScaledDepth_bounds h i y hy)
    rw [tubeLogWeight_scaledExpChart_eq_mul_sub h i y, show c.lengthOffset + (i.shiftedDepth * normalizedScaledDepth c i.face i.point β y - c.lengthOffset) = i.shiftedDepth * normalizedScaledDepth c i.face i.point β y by ring,
      Real.log_mul hapos.ne' (by linarith)]
  rw [e.fderiv_eq]
  have hG : HasFDerivAt G (fderiv ℝ G x) x := (hsG.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have hy : HasFDerivAt (normalizedScaledDepth c i.face i.point β) ((-(faceMultiplicity i.face * c.radius)) • firstCoordinateCLM + (faceMultiplicity i.face / i.shiftedDepth) • fderiv ℝ G x) x := by
    have := ((hasFDerivAt_const (1 : ℝ) x).add ((-(faceMultiplicity i.face * c.radius)) • firstCoordinateCLM).hasFDerivAt).add
      ((hG.sub_const (rampedDepthCorrection c.initialDepth i.face i.point.2)).const_mul (faceMultiplicity i.face / i.shiftedDepth))
    refine (this.congr_fderiv (by rw [zero_add])).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    simp only [normalizedScaledDepth, hGdef, firstCoordinateCLM_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply, Pi.add_apply, smul_eq_mul, DeepPointIndex.shiftedDepth]; ring
  have hyx := abs_le.1 (normalizedScaledDepth_bounds h i x hx)
  have h2 : HasFDerivAt (fun x => Real.log i.shiftedDepth + Real.log (normalizedScaledDepth c i.face i.point β x))
      ((normalizedScaledDepth c i.face i.point β x)⁻¹ • ((-(faceMultiplicity i.face * c.radius)) • firstCoordinateCLM + (faceMultiplicity i.face / i.shiftedDepth) • fderiv ℝ G x)) x :=
    ((hasFDerivAt_const (Real.log i.shiftedDepth) x).add (hy.log (by linarith))).congr_fderiv (zero_add _)
  rw [h2.fderiv, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (by linarith))]
  have hL : ‖(-(faceMultiplicity i.face * c.radius)) • firstCoordinateCLM + (faceMultiplicity i.face / i.shiftedDepth) • fderiv ℝ G x‖ ≤ 4 / 10 ^ 6 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg,
      abs_of_pos (mul_pos (by linarith) hr), abs_of_pos (div_pos (by linarith) hapos)]
    have e1 : faceMultiplicity i.face * c.radius * ‖firstCoordinateCLM‖ ≤ 2 / 10 ^ 6 := by
      calc faceMultiplicity i.face * c.radius * ‖firstCoordinateCLM‖ ≤ 2 * (1 / 10 ^ 6) * 1 :=
            mul_le_mul (mul_le_mul hm.2 hr1 hr.le (by norm_num)) norm_firstCoordinateCLM_le_one (norm_nonneg _) (by norm_num)
        _ = 2 / 10 ^ 6 := by norm_num
    have e2 : faceMultiplicity i.face / i.shiftedDepth * ‖fderiv ℝ G x‖ ≤ 2 / 10 ^ 6 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hapos (by norm_num)]
      have := mul_le_mul hm.2 hG1 (norm_nonneg _) (by norm_num)
      nlinarith
    linarith
  have hinv : (normalizedScaledDepth c i.face i.point β x)⁻¹ ≤ 20 / 19 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  calc (normalizedScaledDepth c i.face i.point β x)⁻¹ * ‖(-(faceMultiplicity i.face * c.radius)) • firstCoordinateCLM + (faceMultiplicity i.face / i.shiftedDepth) • fderiv ℝ G x‖ ≤
      20 / 19 * (4 / 10 ^ 6) := mul_le_mul hinv hL (norm_nonneg _) (by norm_num)
    _ ≤ 1 / (2 * 10 ^ 5) := by norm_num

end
end MonopoleEquations.ScaledChartPotentialBounds
