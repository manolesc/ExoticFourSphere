import MonopoleEquations.ControlledCharts.DepthTermDerivBounds
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.ScaledChartPotentialBounds
open MonopoleEquations MonopoleEquations.BubbleGluing

section
variable [Fact OrthogonalComplexStructureFacts] [Fact UniformDerivBoundsClosedUnderAlgebra] [Fact UniformDerivBoundsClosedUnderComp] [Fact UniformDerivBoundsSpecialFunctions] [Fact ProfileFunctionProperties] [Fact LogAbsDetFDerivPullbackProperties]
  {c : ConstantChoice} {K K1 : Set ℂ} {β T1 S1 Gmax Bmax : ℝ}

theorem CompactBoundConstants.time_mul_lengthOffset_add_neighbourDepth_bounds (h : CompactBoundConstants c K K1 β T1 S1 Gmax Bmax) (i : DeepPointIndex c K T1 S1) (j : Fin 3) (w : ℂ) (hw : w ∈ K1) :
    0 ≤ i.time * (c.lengthOffset + c.neighbourDepth i.face j w) ∧ i.time * (c.lengthOffset + c.neighbourDepth i.face j w) ≤ 1 / 100 := by
  have e1 := h.neighbourDepth_nonneg i.face j w; have e2 := h.neighbourDepth_le i.face j w hw
  have h5 := h.timeBound_mul_le; have h6 := i.time_le; have h7 := i.time_nonneg; have h8 := h.admissible.one_le_lengthOffset; have h9 := h.neighbourBound_nonneg
  refine ⟨mul_nonneg h7 (by linarith), ?_⟩
  calc i.time * (c.lengthOffset + c.neighbourDepth i.face j w) ≤ T1 * (c.lengthOffset + 3 * Bmax) := mul_le_mul h6 (by linarith) (by linarith) h.timeBound_pos.le
    _ ≤ 1 / 100 := h5

theorem CompactBoundConstants.time_mul_lengthOffset_bounds (h : CompactBoundConstants c K K1 β T1 S1 Gmax Bmax) (i : DeepPointIndex c K T1 S1) :
    0 ≤ i.time * c.lengthOffset ∧ i.time * c.lengthOffset ≤ 1 / 100 := by
  have h5 := h.timeBound_mul_le; have h6 := i.time_le; have h7 := i.time_nonneg; have h8 := h.admissible.one_le_lengthOffset; have h9 := h.neighbourBound_nonneg
  refine ⟨mul_nonneg h7 (by linarith), ?_⟩
  calc i.time * c.lengthOffset ≤ T1 * (c.lengthOffset + 3 * Bmax) := mul_le_mul h6 (by linarith) (by linarith) h.timeBound_pos.le
    _ ≤ 1 / 100 := h5

theorem hasUniformDerivBounds_basePotential (h : CompactBoundConstants c K K1 β T1 S1 Gmax Bmax) (k : ℕ) :
    HasUniformDerivBounds k (fun _ : DeepPointIndex c K T1 S1 => ball (0 : RealFourSpace) 2) 1 (fun i x => c.basePotential i.time i.face (i.point.2 + β * (realFourSpaceToComplexPair x).2)) := by
  set SB := fun _ : DeepPointIndex c K T1 S1 => ball (0 : RealFourSpace) 2
  have hg := hasUniformDerivBounds_prod k SB 1 (fun i _ => i.time) (fun i x => i.point.2 + (β : ℂ) * (realFourSpaceToComplexPair x).2)
    (hasUniformDerivBounds_const k SB 1 (fun i => i.time) ⟨1, fun i => by
      have := h.maxTime_le; have := i.time_le; rw [Real.norm_eq_abs, abs_of_nonneg i.time_nonneg]; simp; linarith⟩
      (fun _ => zero_le_one)) (hasUniformDerivBounds_snd_add_smul h k)
  have hF : ∀ d, ∀ z ∈ Icc (0 : ℝ) T1 ×ˢ K1, IsSmoothNear (fun z : ℝ × ℂ => c.basePotential z.1 d z.2) z := by
    intro d z hz
    obtain ⟨⟨h1, h2⟩, h3⟩ := hz
    have := h.admissible.basePotential_of_mul_neighbourDepth_lt_one z.1 d z.2 h1 (h.ne_zero_and_ne_one_of_mem_enlargedSet _ h3).1 (h.ne_zero_and_ne_one_of_mem_enlargedSet _ h3).2 fun j => by
      have e1 := h.neighbourDepth_nonneg d j z.2; have e2 := h.neighbourDepth_le d j z.2 h3
      have h5 := h.timeBound_mul_le; have h8 := h.admissible.one_le_lengthOffset; have h9 := h.neighbourBound_nonneg
      calc z.1 * (c.lengthOffset + c.neighbourDepth d j z.2) ≤ T1 * (c.lengthOffset + 3 * Bmax) :=
            mul_le_mul h2 (by linarith) (by linarith) h.timeBound_pos.le
        _ < 1 := by linarith
    simpa only [Prod.mk.eta] using this
  have := hasUniformDerivBounds_indexedComp_of_isCompact k SB (fun i : DeepPointIndex c K T1 S1 => i.face) (fun d (z : ℝ × ℂ) => c.basePotential z.1 d z.2) _
    (Icc (0 : ℝ) T1 ×ˢ K1) (isCompact_Icc.prod h.isCompact_enlargedSet) hF hg (fun i x hx => ⟨⟨i.time_nonneg, i.time_le⟩, h.add_mul_snd_mem_enlargedSet _ i.point_snd_mem x hx⟩)
  refine hasUniformDerivBounds_congr k SB 1 _ _ this fun i x _ => Filter.Eventually.of_forall fun y => ?_
  simp only [Function.comp_apply]

def pulledBackConstTerm (c : ConstantChoice) (β : ℝ) (i : DeepPointIndex c K T1 S1) : ℝ :=
  2 * Real.log c.radius + 2 * Real.log β + 2 * Real.log c.lengthOffset - regularizedLogSincProfile (i.time * c.lengthOffset) - logSincProfile (1 - i.time * c.lengthOffset)

theorem hasUniformDerivBounds_pulledBackConstTerm (h : CompactBoundConstants c K K1 β T1 S1 Gmax Bmax) (k : ℕ) :
    HasUniformDerivBounds k (fun _ : DeepPointIndex c K T1 S1 => ball (0 : RealFourSpace) 2) 1 (fun i (_ : RealFourSpace) => pulledBackConstTerm c β i) := by
  have hc1 : ContinuousOn regularizedLogSincProfile (Icc 0 (1 / 100)) := fun s hs =>
    ((Fact.out : ProfileFunctionProperties).regularizedProfile_isSmoothNear s ⟨by linarith [hs.1], by linarith [hs.2]⟩).self_of_nhds.continuousAt.continuousWithinAt
  have hc2 : ContinuousOn (fun s => logSincProfile (1 - s)) (Icc 0 (1 / 100)) := fun s hs =>
    (ContinuousAt.comp (g := logSincProfile) (f := fun s : ℝ => 1 - s)
      ((Fact.out : ProfileFunctionProperties).profile_isSmoothNear (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).self_of_nhds.continuousAt
      (continuous_const.sub continuous_id).continuousAt).continuousWithinAt
  obtain ⟨M1, hM1⟩ := isCompact_Icc.exists_bound_of_continuousOn hc1
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hc2
  refine hasUniformDerivBounds_const k _ 1 _ ⟨|2 * Real.log c.radius + 2 * Real.log β + 2 * Real.log c.lengthOffset| + M1 + M₂, fun i => ?_⟩
    (fun _ => zero_le_one)
  have hA := h.time_mul_lengthOffset_bounds i
  have e1 := hM1 _ ⟨hA.1, hA.2⟩; have e2 := hM₂ _ ⟨hA.1, hA.2⟩
  simp only [Real.norm_eq_abs, Pi.one_apply, mul_one] at *
  unfold pulledBackConstTerm
  calc _ ≤ |2 * Real.log c.radius + 2 * Real.log β + 2 * Real.log c.lengthOffset| + |regularizedLogSincProfile (i.time * c.lengthOffset)| + |logSincProfile (1 - i.time * c.lengthOffset)| := by
        have := abs_sub (2 * Real.log c.radius + 2 * Real.log β + 2 * Real.log c.lengthOffset - regularizedLogSincProfile (i.time * c.lengthOffset)) (logSincProfile (1 - i.time * c.lengthOffset))
        have := abs_sub (2 * Real.log c.radius + 2 * Real.log β + 2 * Real.log c.lengthOffset) (regularizedLogSincProfile (i.time * c.lengthOffset))
        linarith
    _ ≤ _ := by linarith

def pulledBackPotentialSum (c : ConstantChoice) (β : ℝ) (i : DeepPointIndex c K T1 S1) (x : RealFourSpace) : ℝ :=
  pulledBackConstTerm c β i + c.basePotential i.time i.face (i.point.2 + β * (realFourSpaceToComplexPair x).2) + (-2) * Real.log (normalizedScaledDepth c i.face i.point β x) +
    regularizedLogSincProfile (i.time * i.shiftedDepth * normalizedScaledDepth c i.face i.point β x) +
    logSincProfile (1 - i.time * i.shiftedDepth * normalizedScaledDepth c i.face i.point β x - i.time * c.triangularEndDepthSum i.face (i.point.2 + β * (realFourSpaceToComplexPair x).2))

theorem pullbackPotential_eq_pulledBackPotentialSum (h : CompactBoundConstants c K K1 β T1 S1 Gmax Bmax) (i : DeepPointIndex c K T1 S1) (x : RealFourSpace) (hx : x ∈ ball (0 : RealFourSpace) 2) :
    volumeFormPullback (c.tubeModelPotential i.time i.face) (scaledExpChart i.point (c.radius * i.shiftedDepth) β) (realFourSpaceToComplexPair x) = pulledBackPotentialSum c β i x := by
  have ha := h.shiftedDepth_pos i; have hr := h.admissible.radius_pos; have hA := h.admissible.one_le_lengthOffset
  have hy : 0 < normalizedScaledDepth c i.face i.point β x := by have := abs_le.1 (normalizedScaledDepth_bounds h i x hx); linarith
  have hl : c.lengthOffset + scaledChartDepth c i.face i.point (c.radius * i.shiftedDepth) β x = i.shiftedDepth * normalizedScaledDepth c i.face i.point β x := lengthOffset_add_scaledChartDepth_eq_mul c i.face i.point β x ha
  rw [pullbackPotential_scaledExpChart_eq_sum c i.time i.face i.point _ β x i.mem_deepLocus.1 (mul_pos hr ha) h.scale_pos,
    selfInteractionTerm_eq_of_add_eq_mul c.lengthOffset i.time _ i.shiftedDepth _ (by linarith) ha hy hl]
  simp only [farInteractionTerm, pulledBackPotentialSum, pulledBackConstTerm, Real.log_mul hr.ne' ha.ne']
  have e : i.time * (c.lengthOffset + (scaledChartDepth c i.face i.point (c.radius * i.shiftedDepth) β x + c.triangularEndDepthSum i.face (i.point.2 + β * (realFourSpaceToComplexPair x).2))) =
      i.time * i.shiftedDepth * normalizedScaledDepth c i.face i.point β x + i.time * c.triangularEndDepthSum i.face (i.point.2 + β * (realFourSpaceToComplexPair x).2) := by
    unfold DeepPointIndex.shiftedDepth at *; rw [← add_assoc, hl]; ring
  rw [e]; ring

theorem hasUniformDerivBounds_pullbackPotential (h : CompactBoundConstants c K K1 β T1 S1 Gmax Bmax) (k : ℕ) :
    HasUniformDerivBounds k (fun _ : DeepPointIndex c K T1 S1 => ball (0 : RealFourSpace) 2) 1
      (fun i => volumeFormPullback (c.tubeModelPotential i.time i.face) (scaledExpChart i.point (c.radius * i.shiftedDepth) β) ∘ realFourSpaceToComplexPair) := by
  set SB := fun _ : DeepPointIndex c K T1 S1 => ball (0 : RealFourSpace) 2
  have h1 := hasUniformDerivBounds_add k SB 1 _ _ (hasUniformDerivBounds_pulledBackConstTerm h k) (hasUniformDerivBounds_basePotential h k)
  have h2 := hasUniformDerivBounds_add k SB 1 _ _ h1 (hasUniformDerivBounds_clm_comp k SB 1 _ ((-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (hasUniformDerivBounds_log_normalizedScaledDepth h k))
  have h3 := hasUniformDerivBounds_add k SB 1 _ _ h2 (hasUniformDerivBounds_regularizedLogSincProfile h k)
  have h4 := hasUniformDerivBounds_add k SB 1 _ _ h3 (hasUniformDerivBounds_logSincProfile h k)
  refine hasUniformDerivBounds_congr k SB 1 _ _ h4 fun i x hx => ?_
  filter_upwards [isOpen_ball.mem_nhds hx] with y hy
  simp only [Function.comp_apply, pullbackPotential_eq_pulledBackPotentialSum h i y hy, pulledBackPotentialSum, ContinuousLinearMap.coe_smul', Pi.smul_apply,
    ContinuousLinearMap.coe_id', id_eq, smul_eq_mul]

end
end MonopoleEquations.ScaledChartPotentialBounds
