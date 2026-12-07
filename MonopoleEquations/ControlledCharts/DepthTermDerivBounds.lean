import MonopoleEquations.ControlledCharts.CompactBoundConstants
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.ScaledChartPotentialBounds
open MonopoleEquations MonopoleEquations.BubbleGluing

theorem isSmoothNear_log {y : ℝ} (hy : 0 < y) : IsSmoothNear Real.log y := by
  filter_upwards [lt_mem_nhds hy] with z hz using Real.contDiffAt_log.2 hz.ne'

theorem isSmoothNear_add {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ} {x : E}
    (hf : IsSmoothNear f x) (hg : IsSmoothNear g x) : IsSmoothNear (fun y => f y + g y) x := by
  filter_upwards [hf, hg] with y h1 h2 using h1.add h2

theorem isSmoothNear_const {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (a : F) (x : E) : IsSmoothNear (fun _ : E => a) x :=
  Filter.Eventually.of_forall fun _ => contDiffAt_const

section
variable [Fact OrthogonalComplexStructureFacts] [Fact UniformDerivBoundsClosedUnderAlgebra] [Fact UniformDerivBoundsClosedUnderComp] [Fact UniformDerivBoundsSpecialFunctions] [Fact ProfileFunctionProperties]
  {c : ConstantChoice} {K K1 : Set ℂ} {β T1 S1 Gmax Bmax : ℝ}

theorem CompactBoundConstants.neighbourDepth_nonneg (h : CompactBoundConstants c K K1 β T1 S1 Gmax Bmax) (d : TubeFace) (j : Fin 3) (w : ℂ) : 0 ≤ c.neighbourDepth d j w :=
  smoothRamp_nonneg (by linarith [h.admissible.one_le_initialDepth]) _

theorem CompactBoundConstants.triangularEndDepthSum_nonneg (h : CompactBoundConstants c K K1 β T1 S1 Gmax Bmax) (d : TubeFace) (w : ℂ) : 0 ≤ c.triangularEndDepthSum d w := by
  unfold ConstantChoice.triangularEndDepthSum
  exact Finset.sum_nonneg fun j _ => by split_ifs <;> simp [h.neighbourDepth_nonneg]

theorem CompactBoundConstants.triangularEndDepthSum_le (h : CompactBoundConstants c K K1 β T1 S1 Gmax Bmax) (d : TubeFace) (w : ℂ) (hw : w ∈ K1) : c.triangularEndDepthSum d w ≤ 3 * Bmax := by
  unfold ConstantChoice.triangularEndDepthSum
  rw [Fin.sum_univ_three]
  have := h.neighbourBound_nonneg
  have e : ∀ j, (if cornerInTriangle d j then c.neighbourDepth d j w else 0) ≤ Bmax := fun j => by
    split_ifs
    · exact h.neighbourDepth_le d j w hw
    · exact this
  linarith [e 0, e 1, e 2]

theorem CompactBoundConstants.maxTime_le (h : CompactBoundConstants c K K1 β T1 S1 Gmax Bmax) : T1 ≤ 1 / 100 := by
  have := h.timeBound_mul_le; have := h.admissible.one_le_lengthOffset; have := h.neighbourBound_nonneg; have := h.timeBound_pos
  nlinarith

theorem CompactBoundConstants.isSmoothNear_triangularEndDepthSum (h : CompactBoundConstants c K K1 β T1 S1 Gmax Bmax) (d : TubeFace) (w : ℂ) (hw : w ∈ K1) : IsSmoothNear (c.triangularEndDepthSum d) w := by
  have e : c.triangularEndDepthSum d = fun w => (if cornerInTriangle d 0 then c.neighbourDepth d 0 w else 0) + (if cornerInTriangle d 1 then c.neighbourDepth d 1 w else 0) +
      (if cornerInTriangle d 2 then c.neighbourDepth d 2 w else 0) := by
    funext w; simp [ConstantChoice.triangularEndDepthSum, Fin.sum_univ_three]
  have hj : ∀ j, IsSmoothNear (fun w => if cornerInTriangle d j then c.neighbourDepth d j w else 0) w := fun j => by
    by_cases ht : cornerInTriangle d j
    · simp only [ht, if_true]; exact h.isSmoothNear_neighbourDepth d j w hw
    · simp only [ht]; exact isSmoothNear_const _ _
  rw [e]; exact isSmoothNear_add (isSmoothNear_add (hj 0) (hj 1)) (hj 2)

theorem hasUniformDerivBounds_triangularEndDepthSum (h : CompactBoundConstants c K K1 β T1 S1 Gmax Bmax) (k : ℕ) :
    HasUniformDerivBounds k (fun _ : DeepPointIndex c K T1 S1 => ball (0 : RealFourSpace) 2) 1 (fun i x => c.triangularEndDepthSum i.face (i.point.2 + β * (realFourSpaceToComplexPair x).2)) :=
  hasUniformDerivBounds_comp_snd_add_smul h k (fun d => c.triangularEndDepthSum d) (fun d w hw => h.isSmoothNear_triangularEndDepthSum d w hw)

theorem hasUniformDerivBounds_rampedDepthCorrection (h : CompactBoundConstants c K K1 β T1 S1 Gmax Bmax) (k : ℕ) :
    HasUniformDerivBounds k (fun _ : DeepPointIndex c K T1 S1 => ball (0 : RealFourSpace) 2) 1 (fun i x => rampedDepthCorrection c.initialDepth i.face (i.point.2 + β * (realFourSpaceToComplexPair x).2)) :=
  hasUniformDerivBounds_comp_snd_add_smul h k (fun d => rampedDepthCorrection c.initialDepth d) (fun d w hw => h.isSmoothNear_rampedDepthCorrection d w hw)

theorem hasUniformDerivBounds_neighbourDepth (h : CompactBoundConstants c K K1 β T1 S1 Gmax Bmax) (k : ℕ) (j : Fin 3) :
    HasUniformDerivBounds k (fun _ : DeepPointIndex c K T1 S1 => ball (0 : RealFourSpace) 2) 1 (fun i x => c.neighbourDepth i.face j (i.point.2 + β * (realFourSpaceToComplexPair x).2)) :=
  hasUniformDerivBounds_comp_snd_add_smul h k (fun d => c.neighbourDepth d j) (fun d w hw => h.isSmoothNear_neighbourDepth d j w hw)

theorem hasUniformDerivBounds_log_neighbourDepth (h : CompactBoundConstants c K K1 β T1 S1 Gmax Bmax) (k : ℕ) (j : Fin 3) :
    HasUniformDerivBounds k (fun _ : DeepPointIndex c K T1 S1 => ball (0 : RealFourSpace) 2) 1
      (fun i x => Real.log (c.lengthOffset + c.neighbourDepth i.face j (i.point.2 + β * (realFourSpaceToComplexPair x).2))) := by
  refine hasUniformDerivBounds_comp_snd_add_smul h k (fun d w => Real.log (c.lengthOffset + c.neighbourDepth d j w)) (fun d w hw => ?_)
  have h1 : IsSmoothNear (fun w => c.lengthOffset + c.neighbourDepth d j w) w := isSmoothNear_add (isSmoothNear_const _ _) (h.isSmoothNear_neighbourDepth d j w hw)
  have h2 : 0 < c.lengthOffset + c.neighbourDepth d j w := by linarith [h.admissible.one_le_lengthOffset, h.neighbourDepth_nonneg d j w]
  exact isSmoothNear_comp (g := Real.log) h1 (isSmoothNear_log h2)

theorem hasUniformDerivBounds_log_normalizedScaledDepth (h : CompactBoundConstants c K K1 β T1 S1 Gmax Bmax) (k : ℕ) :
    HasUniformDerivBounds k (fun _ : DeepPointIndex c K T1 S1 => ball (0 : RealFourSpace) 2) 1 (fun i x => Real.log (normalizedScaledDepth c i.face i.point β x)) :=
  hasUniformDerivBounds_log k _ _ (1 / 2) (by norm_num) (hasUniformDerivBounds_normalizedScaledDepth h k) fun i x hx => by
    have := abs_le.1 (normalizedScaledDepth_bounds h i x hx); linarith

theorem CompactBoundConstants.shiftedDepth_pos (h : CompactBoundConstants c K K1 β T1 S1 Gmax Bmax) (i : DeepPointIndex c K T1 S1) : 0 < i.shiftedDepth := by
  linarith [(h.le_shiftedDepth i).2]

theorem CompactBoundConstants.time_mul_shiftedDepth_bounds (h : CompactBoundConstants c K K1 β T1 S1 Gmax Bmax) (i : DeepPointIndex c K T1 S1) : 0 ≤ i.time * i.shiftedDepth ∧ i.time * i.shiftedDepth < 4 / 5 :=
  ⟨mul_nonneg i.time_nonneg (h.shiftedDepth_pos i).le, i.time_mul_lt⟩

theorem hasUniformDerivBounds_regularizedLogSincProfile (h : CompactBoundConstants c K K1 β T1 S1 Gmax Bmax) (k : ℕ) :
    HasUniformDerivBounds k (fun _ : DeepPointIndex c K T1 S1 => ball (0 : RealFourSpace) 2) 1
      (fun i x => regularizedLogSincProfile (i.time * i.shiftedDepth * normalizedScaledDepth c i.face i.point β x)) := by
  set SB := fun _ : DeepPointIndex c K T1 S1 => ball (0 : RealFourSpace) 2
  have hg := hasUniformDerivBounds_prod k SB 1 (fun i _ => i.time * i.shiftedDepth) (fun i x => normalizedScaledDepth c i.face i.point β x)
    (hasUniformDerivBounds_const k SB 1 (fun i => i.time * i.shiftedDepth) ⟨1, fun i => by
      have := h.time_mul_shiftedDepth_bounds i; rw [Real.norm_eq_abs, abs_of_nonneg this.1]; simp; linarith⟩ (fun _ => zero_le_one))
    (hasUniformDerivBounds_normalizedScaledDepth h k)
  have := hasUniformDerivBounds_comp_of_isCompact k SB (Icc (0 : ℝ) (4 / 5) ×ˢ Icc (19 / 20 : ℝ) (21 / 20)) (fun z : ℝ × ℝ => regularizedLogSincProfile (z.1 * z.2)) _
    (isCompact_Icc.prod isCompact_Icc) (fun z hz => by
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
      have e : (fun z : ℝ × ℝ => regularizedLogSincProfile (z.1 * z.2)) = regularizedLogSincProfile ∘ (fun z : ℝ × ℝ => z.1 * z.2) := rfl
      rw [e]
      have m1 : 0 ≤ z.1 * z.2 := mul_nonneg h1 (by linarith)
      have m2 : z.1 * z.2 ≤ 4 / 5 * (21 / 20) := mul_le_mul h2 h4 (by linarith) (by norm_num)
      refine isSmoothNear_comp (isSmoothNear_of_contDiff (contDiff_fst.mul contDiff_snd) z) ((Fact.out : ProfileFunctionProperties).regularizedProfile_isSmoothNear _ ⟨?_, ?_⟩)
      · linarith
      · linarith) hg (fun i x hx => by
      have hy := abs_le.1 (normalizedScaledDepth_bounds h i x hx); have hta := h.time_mul_shiftedDepth_bounds i
      exact ⟨⟨hta.1, hta.2.le⟩, by linarith, by linarith⟩)
  exact this

theorem hasUniformDerivBounds_time_mul_triangularEndDepthSum (h : CompactBoundConstants c K K1 β T1 S1 Gmax Bmax) (k : ℕ) :
    HasUniformDerivBounds k (fun _ : DeepPointIndex c K T1 S1 => ball (0 : RealFourSpace) 2) 1
      (fun i x => i.time * c.triangularEndDepthSum i.face (i.point.2 + β * (realFourSpaceToComplexPair x).2)) := by
  have := hasUniformDerivBounds_smul k _ 1 _ (fun i : DeepPointIndex c K T1 S1 => i.time) (hasUniformDerivBounds_triangularEndDepthSum h k)
  refine hasUniformDerivBounds_mono k _ _ 1 _ k _ this le_rfl (fun _ => subset_rfl) ⟨1, zero_le_one, fun i _ => ?_⟩
  have := h.maxTime_le; have := i.time_le; have := i.time_nonneg
  rw [abs_of_nonneg i.time_nonneg]; simp; linarith

theorem hasUniformDerivBounds_logSincProfile (h : CompactBoundConstants c K K1 β T1 S1 Gmax Bmax) (k : ℕ) :
    HasUniformDerivBounds k (fun _ : DeepPointIndex c K T1 S1 => ball (0 : RealFourSpace) 2) 1
      (fun i x => logSincProfile (1 - i.time * i.shiftedDepth * normalizedScaledDepth c i.face i.point β x - i.time * c.triangularEndDepthSum i.face (i.point.2 + β * (realFourSpaceToComplexPair x).2))) := by
  set SB := fun _ : DeepPointIndex c K T1 S1 => ball (0 : RealFourSpace) 2
  have hg := hasUniformDerivBounds_prod k SB 1 (fun i _ => i.time * i.shiftedDepth)
    (fun i x => (normalizedScaledDepth c i.face i.point β x, i.time * c.triangularEndDepthSum i.face (i.point.2 + β * (realFourSpaceToComplexPair x).2)))
    (hasUniformDerivBounds_const k SB 1 (fun i => i.time * i.shiftedDepth) ⟨1, fun i => by
      have := h.time_mul_shiftedDepth_bounds i; rw [Real.norm_eq_abs, abs_of_nonneg this.1]; simp; linarith⟩ (fun _ => zero_le_one))
    (hasUniformDerivBounds_prod k SB 1 _ _ (hasUniformDerivBounds_normalizedScaledDepth h k) (hasUniformDerivBounds_time_mul_triangularEndDepthSum h k))
  have := hasUniformDerivBounds_comp_of_isCompact k SB (Icc (0 : ℝ) (4 / 5) ×ˢ (Icc (19 / 20 : ℝ) (21 / 20) ×ˢ Icc (0 : ℝ) (1 / 100)))
    (fun z : ℝ × ℝ × ℝ => logSincProfile (1 - z.1 * z.2.1 - z.2.2)) _
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)) (fun z hz => by
      obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ := hz
      have e : (fun z : ℝ × ℝ × ℝ => logSincProfile (1 - z.1 * z.2.1 - z.2.2)) =
          logSincProfile ∘ (fun z : ℝ × ℝ × ℝ => 1 - z.1 * z.2.1 - z.2.2) := rfl
      rw [e]
      refine isSmoothNear_comp (isSmoothNear_of_contDiff ((contDiff_const.sub (contDiff_fst.mul (contDiff_fst.comp contDiff_snd))).sub
        (contDiff_snd.comp contDiff_snd)) z) ((Fact.out : ProfileFunctionProperties).profile_isSmoothNear _ ⟨?_, ?_⟩)
      · have m2 : z.1 * z.2.1 ≤ 4 / 5 * (21 / 20) := mul_le_mul h2 h4 (by linarith) (by norm_num)
        linarith
      · have m1 : 0 ≤ z.1 * z.2.1 := mul_nonneg h1 (by linarith)
        linarith) hg (fun i x hx => by
      have hy := abs_le.1 (normalizedScaledDepth_bounds h i x hx); have hta := h.time_mul_shiftedDepth_bounds i
      have hw := h.add_mul_snd_mem_enlargedSet _ i.point_snd_mem x hx
      have e1 := h.triangularEndDepthSum_nonneg i.face (i.point.2 + β * (realFourSpaceToComplexPair x).2)
      have e2 := h.triangularEndDepthSum_le i.face _ hw
      have h5 := h.timeBound_mul_le; have h6 := i.time_le; have h7 := i.time_nonneg; have h8 := h.admissible.one_le_lengthOffset; have h9 := h.neighbourBound_nonneg
      refine ⟨⟨hta.1, hta.2.le⟩, ⟨by linarith, by linarith⟩, mul_nonneg i.time_nonneg e1, ?_⟩
      calc i.time * c.triangularEndDepthSum i.face (i.point.2 + β * (realFourSpaceToComplexPair x).2) ≤ T1 * (3 * Bmax) := mul_le_mul h6 e2 e1 h.timeBound_pos.le
        _ ≤ T1 * (c.lengthOffset + 3 * Bmax) := mul_le_mul_of_nonneg_left (by linarith) h.timeBound_pos.le
        _ ≤ 1 / 100 := h5)
  exact this

end
end MonopoleEquations.ScaledChartPotentialBounds
