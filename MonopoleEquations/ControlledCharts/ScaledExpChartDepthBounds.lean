import MonopoleEquations.ControlledCharts.PullbackPotentialLowerBound
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.ScaledChartPotentialBounds
open MonopoleEquations MonopoleEquations.BubbleGluing

theorem neighborFace_ne : ∀ (D : TubeFace) (j : Fin 3), neighborFace D j ≠ D := by decide

theorem tubeLogWeight_sub_le_tubeLogWeight_depthThreshold (c : ConstantChoice) (D : TubeFace) (q : ComplexTwoSpace) :
    tubeLogWeight c.initialDepth D q - (|depthThreshold c.parameters| + |c.initialDepth| + 1) ≤ tubeLogWeight (depthThreshold c.parameters) D q := by
  have hm := one_le_faceMultiplicity_and_le_two D
  have ht := abs_le.1 (abs_smoothRamp_sub_le c.initialDepth (depthThreshold c.parameters) (endDepth D (if isVertical D then 2 else 1) q.2))
  have e : tubeLogWeight (depthThreshold c.parameters) D q - tubeLogWeight c.initialDepth D q =
      faceMultiplicity D * (smoothRamp c.initialDepth (endDepth D (if isVertical D then 2 else 1) q.2) - smoothRamp (depthThreshold c.parameters) (endDepth D (if isVertical D then 2 else 1) q.2)) / 2 := by
    simp only [tubeLogWeight, rampedDepthCorrection]; ring
  have h1 : faceMultiplicity D * (-(|c.initialDepth| + |depthThreshold c.parameters| + 1)) ≤
      faceMultiplicity D * (smoothRamp c.initialDepth (endDepth D (if isVertical D then 2 else 1) q.2) - smoothRamp (depthThreshold c.parameters) (endDepth D (if isVertical D then 2 else 1) q.2)) :=
    mul_le_mul_of_nonneg_left ht.1 (by linarith)
  have h2 : 0 ≤ |c.initialDepth| + |depthThreshold c.parameters| + 1 := by positivity
  nlinarith

theorem norm_firstCoordinateCLM_le_one : ‖firstCoordinateCLM‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [firstCoordinateCLM_apply, Real.norm_eq_abs, one_mul]; exact abs_apply_zero_le_norm x

section
variable [Fact OrthogonalComplexStructureFacts] [Fact UniformDerivBoundsClosedUnderAlgebra] [Fact UniformDerivBoundsClosedUnderComp] [Fact UniformDerivBoundsSpecialFunctions] [Fact ProfileFunctionProperties] {c : ConstantChoice} {K K1 : Set ℂ} {β T1 S1 Gmax Bmax : ℝ}

theorem norm_secondComplexCoord_le_one : ‖secondComplexCoord‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [secondComplexCoord_apply, one_mul]; exact norm_snd_realFourSpaceToComplexPair_le x

theorem tubeLogWeight_scaledExpChart_eq_mul_sub (h : CompactBoundConstants c K K1 β T1 S1 Gmax Bmax) (i : DeepPointIndex c K T1 S1) (x : RealFourSpace) :
    tubeLogWeight c.initialDepth i.face (scaledExpChart i.point (c.radius * i.shiftedDepth) β (realFourSpaceToComplexPair x)) = i.shiftedDepth * normalizedScaledDepth c i.face i.point β x - c.lengthOffset := by
  have ha : 0 < i.shiftedDepth := by linarith [(h.le_shiftedDepth i).2]
  have := lengthOffset_add_scaledChartDepth_eq_mul c i.face i.point β x ha
  rw [tubeLogWeight_scaledExpChart c i.face i.point _ β x i.mem_deepLocus.1]
  unfold DeepPointIndex.shiftedDepth at *; linarith

theorem tubeLogWeight_scaledExpChart_bounds (h : CompactBoundConstants c K K1 β T1 S1 Gmax Bmax) (i : DeepPointIndex c K T1 S1) (x : RealFourSpace) (hx : x ∈ ball (0 : RealFourSpace) 2) :
    19 / 20 * i.shiftedDepth - c.lengthOffset ≤ tubeLogWeight c.initialDepth i.face (scaledExpChart i.point (c.radius * i.shiftedDepth) β (realFourSpaceToComplexPair x)) ∧
      tubeLogWeight c.initialDepth i.face (scaledExpChart i.point (c.radius * i.shiftedDepth) β (realFourSpaceToComplexPair x)) ≤ 21 / 20 * i.shiftedDepth - c.lengthOffset := by
  have ha : 0 < i.shiftedDepth := by linarith [(h.le_shiftedDepth i).2]
  have hy := abs_le.1 (normalizedScaledDepth_bounds h i x hx)
  rw [tubeLogWeight_scaledExpChart_eq_mul_sub h i x]
  constructor <;> nlinarith

theorem scaledExpChart_mem_deepLocus (h : CompactBoundConstants c K K1 β T1 S1 Gmax Bmax) (i : DeepPointIndex c K T1 S1) (x : RealFourSpace) (hx : x ∈ ball (0 : RealFourSpace) 2)
    (hS : 4 * (c.lengthOffset + |depthThreshold c.parameters| + 2 * |c.initialDepth| + 4) ≤ i.shiftedDepth) :
    scaledExpChart i.point (c.radius * i.shiftedDepth) β (realFourSpaceToComplexPair x) ∈ c.deepLocus i.face := by
  have hw := h.ne_zero_and_ne_one_of_mem_enlargedSet _ (h.add_mul_snd_mem_enlargedSet _ i.point_snd_mem x hx)
  have hl := (tubeLogWeight_scaledExpChart_bounds h i x hx).1
  have h0 := tubeLogWeight_sub_le_tubeLogWeight_depthThreshold c i.face (scaledExpChart i.point (c.radius * i.shiftedDepth) β (realFourSpaceToComplexPair x))
  refine ⟨?_, hw.1, hw.2, ?_⟩
  · simp only [scaledExpChart_apply]; exact mul_ne_zero i.mem_deepLocus.1 (Complex.exp_ne_zero _)
  · have := le_abs_self c.initialDepth; have := abs_nonneg (depthThreshold c.parameters); have := abs_nonneg c.initialDepth
    have := h.admissible.one_le_lengthOffset; linarith

theorem CompactBoundConstants.time_mul_maxNeighbourDepth_le (h : CompactBoundConstants c K K1 β T1 S1 Gmax Bmax) (i : DeepPointIndex c K T1 S1) : i.time * Bmax ≤ 1 / 300 := by
  have h5 := h.timeBound_mul_le; have h6 := i.time_le; have h7 := i.time_nonneg; have h8 := h.admissible.one_le_lengthOffset; have h9 := h.neighbourBound_nonneg
  have : i.time * Bmax ≤ T1 * Bmax := mul_le_mul_of_nonneg_right h6 h9
  nlinarith [h.timeBound_pos]

theorem tubeChart_scaledExpChart_mem_enlargedRegion (h : CompactBoundConstants c K K1 β T1 S1 Gmax Bmax) (i : DeepPointIndex c K T1 S1) (x : RealFourSpace) (hx : x ∈ ball (0 : RealFourSpace) 2)
    (hS : 4 * (c.lengthOffset + |depthThreshold c.parameters| + 2 * |c.initialDepth| + 4) ≤ i.shiftedDepth) :
    tubeChart c.parameters i.face (scaledExpChart i.point (c.radius * i.shiftedDepth) β (realFourSpaceToComplexPair x)) ∈ c.enlargedRegion i.time := by
  set q := scaledExpChart i.point (c.radius * i.shiftedDepth) β (realFourSpaceToComplexPair x) with hqdef
  have hq := scaledExpChart_mem_deepLocus h i x hx hS
  have hdom := h.admissible.mem_tubeDomain i.face q hq.1 hq.2.1 hq.2.2.1 (by linarith [hq.2.2.2])
  have hMp := (h.admissible.tubeAtlas.tubesAreOpenCharts i.face).2.1 hdom
  obtain ⟨h1, h2, h3⟩ := h.admissible.depth_tubeChart_eq i.face q hq
  have hw : q.2 ∈ K1 := h.add_mul_snd_mem_enlargedSet _ i.point_snd_mem x hx
  set u := tubeChart c.parameters i.face q
  set l := tubeLogWeight c.initialDepth i.face q
  have hl := tubeLogWeight_scaledExpChart_bounds h i x hx
  have hA := h.admissible.one_le_lengthOffset; have hB := h.neighbourBound_nonneg
  have habs := abs_nonneg (depthThreshold c.parameters); have habs1 := abs_nonneg c.initialDepth
  have hl0 : 0 ≤ l := by linarith [hl.1]
  have hlam : ∀ E, (E = i.face ∧ c.depth E u = l) ∨ (E ≠ i.face ∧ 0 ≤ c.depth E u ∧ c.depth E u ≤ Bmax) := by
    intro E
    by_cases hE : E = i.face
    · left; subst hE; exact ⟨rfl, h1⟩
    · right; refine ⟨hE, ?_⟩
      by_cases hn : ∃ j, E = neighborFace i.face j
      · obtain ⟨j, rfl⟩ := hn; rw [h2 j]; exact ⟨h.neighbourDepth_nonneg _ _ _, h.neighbourDepth_le _ _ _ hw⟩
      · push Not at hn; rw [h3 E hE hn]; exact ⟨le_refl _, hB⟩
  have hone : ∀ E, 0 ≤ c.depth E u ∧ c.depth E u ≤ l + Bmax := fun E => by
    rcases hlam E with ⟨-, e⟩ | ⟨-, e1, e2⟩
    · rw [e]; exact ⟨hl0, by linarith⟩
    · exact ⟨e1, by linarith⟩
  have htwo : ∀ E E', E ≠ E' → c.depth E u + c.depth E' u ≤ l + 2 * Bmax := fun E E' hne => by
    rcases hlam E with ⟨rfl, e⟩ | ⟨-, e1, e2⟩
    · rcases hlam E' with ⟨rfl, -⟩ | ⟨-, e1', e2'⟩
      · exact absurd rfl hne
      · rw [e]; linarith
    · linarith [(hone E').2]
  have ht0 := i.time_nonneg
  have hta : i.time * (c.lengthOffset + l) ≤ 21 / 20 * (i.time * i.shiftedDepth) := by
    have : c.lengthOffset + l ≤ 21 / 20 * i.shiftedDepth := by linarith [hl.2]
    nlinarith
  have hreg := i.time_mul_lt
  have htB := h.time_mul_maxNeighbourDepth_le i
  refine ⟨hMp, fun D' => ⟨?_, fun j _ => ?_⟩⟩
  · have := (hone D').2
    have : i.time * (c.lengthOffset + c.depth D' u) ≤ i.time * (c.lengthOffset + l) + i.time * Bmax := by nlinarith
    unfold DeepPointIndex.shiftedDepth at hta; linarith
  · have := htwo D' (neighborFace D' j) (neighborFace_ne D' j).symm
    have : i.time * (c.lengthOffset + c.depth D' u + c.depth (neighborFace D' j) u) ≤ i.time * (c.lengthOffset + l) + 2 * (i.time * Bmax) := by nlinarith
    unfold DeepPointIndex.shiftedDepth at hta; linarith

end
end MonopoleEquations.ScaledChartPotentialBounds
