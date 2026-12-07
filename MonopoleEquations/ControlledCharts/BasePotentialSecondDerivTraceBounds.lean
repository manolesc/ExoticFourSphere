import MonopoleEquations.ControlledCharts.ScaledExpChartPotential
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.ScaledChartPotentialBounds
open MonopoleEquations MonopoleEquations.BubbleGluing

structure AdmissibleConstants (c : ConstantChoice) : Prop where
  one_le_lengthOffset : 1 ≤ c.lengthOffset
  radius_pos : 0 < c.radius
  radius_le : c.radius ≤ 1 / 10 ^ 6
  one_le_initialDepth : 1 ≤ c.initialDepth
  tubeAtlas : TubeAtlas c.parameters
  isSmoothNear_rampedDepthCorrection : ∀ D : TubeFace, ∀ a : ℝ, 1 ≤ a → ∀ w : ℂ, w ≠ 0 → w ≠ 1 → IsSmoothNear (rampedDepthCorrection a D) w ∧
    ∀ j, IsSmoothNear (fun w => smoothRamp a (endDepth D j w)) w
  mem_tubeDomain : ∀ D : TubeFace, ∀ p : ComplexTwoSpace, p.1 ≠ 0 → p.2 ≠ 0 → p.2 ≠ 1 → c.initialDepth - 1 ≤ tubeLogWeight (depthThreshold c.parameters) D p → p ∈ tubeDomain c.parameters D
  depth_tubeChart_eq : ∀ D : TubeFace, ∀ p ∈ c.deepLocus D, c.depth D (tubeChart c.parameters D p) = tubeLogWeight c.initialDepth D p ∧
    (∀ j, c.depth (neighborFace D j) (tubeChart c.parameters D p) = c.neighbourDepth D j p.2) ∧
    ∀ E, E ≠ D → (∀ j, E ≠ neighborFace D j) → c.depth E (tubeChart c.parameters D p) = 0
  basePotential_of_mul_neighbourDepth_lt_one : ∀ (t : ℝ) (D : TubeFace) (w : ℂ), 0 ≤ t → w ≠ 0 → w ≠ 1 → (∀ j, t * (c.lengthOffset + c.neighbourDepth D j w) < 1) →
    IsSmoothNear (fun z : ℝ × ℂ => c.basePotential z.1 D z.2) (t, w)
  sum_second_deriv_basePotential_zero_pos : ∀ (D : TubeFace) (w : ℂ), w ≠ 0 → w ≠ 1 → 0 < Laplacian.laplacian (fun w : ℂ => c.basePotential 0 D w) w

theorem smoothRamp_nonneg {a : ℝ} (ha : 0 ≤ a) (s : ℝ) : 0 ≤ smoothRamp a s := by
  simp only [smoothRamp, smoothStep]
  rcases le_or_gt s a with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; simp
  · exact mul_nonneg (by linarith) (Real.smoothTransition.nonneg _)

theorem exists_abs_le_of_isCompact_of_continuousAt {κ : Type} [Fintype κ] (K1 : Set ℂ) (hK : IsCompact K1) (f : κ → ℂ → ℝ)
    (hf : ∀ d, ∀ w ∈ K1, ContinuousAt (f d) w) : ∃ M, 0 ≤ M ∧ ∀ d, ∀ w ∈ K1, |f d w| ≤ M := by
  have : ∀ d, ∃ M, ∀ w ∈ K1, ‖f d w‖ ≤ M := fun d =>
    hK.exists_bound_of_continuousOn (fun w hw => (hf d w hw).continuousWithinAt)
  choose M hM using this
  refine ⟨∑ d, max (M d) 0, Finset.sum_nonneg fun d _ => le_max_right _ _, fun d w hw => ?_⟩
  calc |f d w| = ‖f d w‖ := (Real.norm_eq_abs _).symm
    _ ≤ max (M d) 0 := (hM d w hw).trans (le_max_left _ _)
    _ ≤ ∑ d, max (M d) 0 :=
        Finset.single_le_sum (f := fun d => max (M d) 0) (fun d _ => le_max_right _ _) (Finset.mem_univ d)

theorem exists_pos_le_secondDerivTrace_of_isCompact [Fact OrthogonalComplexStructureFacts] [Fact ComplexSecondDerivCalculus] [Fact HolomorphicMapCalculus] (K1 U : Set ℂ) (hK : IsCompact K1)
    (hU : IsOpen U) (hKU : K1 ⊆ U) (h : ℂ → ℝ) (hs : ∀ w ∈ U, IsSmoothNear h w)
    (hpos : ∀ w ∈ K1, 0 < Laplacian.laplacian h w) :
    ∃ c0 : ℝ, 0 < c0 ∧ ∀ w ∈ K1, c0 ≤ Laplacian.laplacian h w := by
  set u : RealFourSpace → ℝ := fun y => h (realFourSpaceToComplexPair y).2 with hu_def
  set e : RealFourSpace := complexPairToRealFourSpace (0, 1) with he_def
  have he : ‖(realFourSpaceToComplexPair e).2‖ = 1 := by simp [he_def, realFourSpaceToComplexPair_complexPairToRealFourSpace]
  have key : ∀ w ∈ U, Laplacian.laplacian h w = 2 * ⟪complexSecondDeriv u (complexPairToRealFourSpace (0, w)) e, e⟫ := by
    intro w hw
    have h1 : IsSmoothNear h (realFourSpaceToComplexPair (complexPairToRealFourSpace ((0 : ℂ), w))).2 := by rw [realFourSpaceToComplexPair_complexPairToRealFourSpace]; exact hs w hw
    rw [((Fact.out : HolomorphicMapCalculus).inner_complexSecondDeriv_coord_eq_traceSecondDeriv (g := h) (x := complexPairToRealFourSpace (0, w))).2 h1 e, he, realFourSpaceToComplexPair_complexPairToRealFourSpace]; ring
  have cont : ∀ w ∈ U, ContinuousAt (fun w => 2 * ⟪complexSecondDeriv u (complexPairToRealFourSpace (0, w)) e, e⟫) w := by
    intro w hw
    have hu : IsSmoothNear u (complexPairToRealFourSpace (0, w)) := by
      have : u = h ∘ secondComplexCoord := by funext y; simp [hu_def, secondComplexCoord_apply]
      rw [this]; refine isSmoothNear_comp (isSmoothNear_of_contDiff secondComplexCoord.contDiff _) ?_
      rw [secondComplexCoord_apply, realFourSpaceToComplexPair_complexPairToRealFourSpace]; exact hs w hw
    have hl := ((Fact.out : ComplexSecondDerivCalculus).isSmoothNear_complexSecondDeriv hu).self_of_nhds.continuousAt
    have hc : Continuous fun w : ℂ => complexPairToRealFourSpace ((0 : ℂ), w) :=
      continuous_complexPairToRealFourSpace.comp (continuous_const.prodMk continuous_id)
    have h2 : ContinuousAt (fun w : ℂ => complexSecondDeriv u (complexPairToRealFourSpace (0, w))) w :=
      ContinuousAt.comp (f := fun w : ℂ => complexPairToRealFourSpace ((0 : ℂ), w)) (x := w) hl hc.continuousAt
    have h3 : ContinuousAt (fun w : ℂ => complexSecondDeriv u (complexPairToRealFourSpace (0, w)) e) w :=
      (ContinuousLinearMap.apply ℝ RealFourSpace e).continuous.continuousAt.comp h2
    exact continuousAt_const.mul (h3.inner continuousAt_const)
  have hcon : ContinuousOn (Laplacian.laplacian h) K1 := by
    intro w hw
    refine ((cont w (hKU hw)).congr ?_).continuousWithinAt
    filter_upwards [hU.mem_nhds (hKU hw)] with w' hw' using (key w' hw').symm
  rcases K1.eq_empty_or_nonempty with hE | hne
  · exact ⟨1, one_pos, by simp [hE]⟩
  obtain ⟨w0, hw0, hmin⟩ := hK.exists_isMinOn hne hcon
  exact ⟨_, hpos w0 hw0, fun w hw => hmin hw⟩

end MonopoleEquations.ScaledChartPotentialBounds
