import MonopoleEquations.ControlledCharts.BasePotentialSmoothness
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.ScaledChartPotentialBounds
open MonopoleEquations MonopoleEquations.BubbleGluing

section
variable [Fact OrthogonalComplexStructureFacts] [Fact ComplexSecondDerivCalculus] [Fact HolomorphicMapCalculus] [Fact LogAbsDetFDerivPullbackProperties] [Fact UniformDerivBoundsClosedUnderAlgebra] [Fact UniformDerivBoundsClosedUnderComp] [Fact UniformDerivBoundsSpecialFunctions]
  [Fact ProfileFunctionProperties]

set_option maxHeartbeats 1600000 in
theorem exists_uniform_bounds_pullbackPotential (c : ConstantChoice) (hc : AdmissibleConstants c) (K K1 : Set ℂ) (hK : IsCompact K) (hK1 : IsCompact K1)
    (hK1U : ∀ w ∈ K1, w ≠ 0 ∧ w ≠ 1) (β : ℝ) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hmaps : ∀ w0 ∈ K, ∀ x ∈ ball (0 : RealFourSpace) 2, w0 + β * (realFourSpaceToComplexPair x).2 ∈ K1) (Mlb : ℝ)
    (hMlb : ∀ d j, ∀ w ∈ K1, ‖fderiv ℝ (c.neighbourDepth d j) w‖ ≤ Mlb) (hβM : β * Mlb / c.lengthOffset ≤ 1 / (2 * 10 ^ 5)) :
    ∃ S C t₀ : ℝ, 1 ≤ C ∧ 0 < t₀ ∧ ∀ (D : TubeFace) (t : ℝ) (p : ComplexTwoSpace), 0 ≤ t → t ≤ t₀ → p ∈ c.deepLocus D → p.2 ∈ K →
      S ≤ tubeLogWeight c.initialDepth D p → tubeChart c.parameters D p ∈ c.potentialDomain t →
      let Φ := scaledExpChart p (c.radius * (c.lengthOffset + tubeLogWeight c.initialDepth D p)) β
      IsSmoothWithDerivBound 18 (ball 0 2) (volumeFormPullback (c.tubeModelPotential t D) Φ ∘ realFourSpaceToComplexPair) C ∧
      IsSmoothWithDerivBound 13 (ball 0 2) (fun x => Real.log (c.lengthOffset + tubeLogWeight c.initialDepth D (Φ (realFourSpaceToComplexPair x))) - Real.log (c.lengthOffset + tubeLogWeight c.initialDepth D p)) C ∧
      (∀ j, IsSmoothWithDerivBound 13 (ball 0 2) (fun x => Real.log (c.lengthOffset + c.neighbourDepth D j (Φ (realFourSpaceToComplexPair x)).2)) C) ∧
      ∀ x ∈ ball (0 : RealFourSpace) 2, (∀ v, C⁻¹ * ‖v‖ ^ 2 ≤ ⟪complexSecondDeriv (volumeFormPullback (c.tubeModelPotential t D) Φ ∘ realFourSpaceToComplexPair) x v, v⟫) ∧
        Φ (realFourSpaceToComplexPair x) ∈ c.deepLocus D ∧ tubeChart c.parameters D (Φ (realFourSpaceToComplexPair x)) ∈ c.enlargedRegion t ∧ c.terminalDepth + 1 ≤ tubeLogWeight c.initialDepth D (Φ (realFourSpaceToComplexPair x)) ∧
        ‖fderiv ℝ (fun x => Real.log (c.lengthOffset + tubeLogWeight c.initialDepth D (Φ (realFourSpaceToComplexPair x)))) x‖ ≤ 1 / (2 * 10 ^ 5) ∧
        ∀ j, ‖fderiv ℝ (fun x => Real.log (c.lengthOffset + c.neighbourDepth D j (Φ (realFourSpaceToComplexPair x)).2)) x‖ ≤ 1 / (2 * 10 ^ 5) := by
  obtain ⟨Gmax, Bmax, c0, hG0, hB0, hc0, hG, hB, hlap⟩ := exists_bounds_and_pos_second_deriv_trace_basePotential c hc K1 hK1 hK1U
  have hA := hc.one_le_lengthOffset
  set T1 := 1 / (100 * (c.lengthOffset + 3 * Bmax + 1)) with hT1def
  have hT0 : 0 < T1 := by positivity
  have hT1 : T1 * (c.lengthOffset + 3 * Bmax) ≤ 1 / 100 := by
    rw [hT1def, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  set S1 := 100 * (Gmax + 1)
  have hSt : CompactBoundConstants c K K1 β T1 S1 Gmax Bmax := ⟨hc, hK, hK1, hK1U, hmaps, hβ, hβ1, hG0, hG, hB0, hB, hT0, hT1, le_rfl⟩
  set SB := fun _ : DeepPointIndex c K T1 S1 => ball (0 : RealFourSpace) 2
  have hlr : HasUniformDerivBounds 13 SB 1 (fun i x => Real.log (c.lengthOffset + tubeLogWeight c.initialDepth i.face (scaledExpChart i.point (c.radius * i.shiftedDepth) β (realFourSpaceToComplexPair x))) -
      Real.log (c.lengthOffset + tubeLogWeight c.initialDepth i.face i.point)) := by
    refine hasUniformDerivBounds_congr 13 SB 1 _ _ (hasUniformDerivBounds_log_normalizedScaledDepth hSt 13) fun i x hx => ?_
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    have hy' := abs_le.1 (normalizedScaledDepth_bounds hSt i y hy)
    have ha : 0 < i.shiftedDepth := hSt.shiftedDepth_pos i
    rw [tubeLogWeight_scaledExpChart_eq_mul_sub hSt i y, show c.lengthOffset + (i.shiftedDepth * normalizedScaledDepth c i.face i.point β y - c.lengthOffset) = i.shiftedDepth * normalizedScaledDepth c i.face i.point β y by ring,
      Real.log_mul ha.ne' (by linarith)]
    unfold DeepPointIndex.shiftedDepth; ring
  obtain ⟨Cf, hCf0, hCf⟩ := exists_norm_iteratedFDeriv_le_of_hasUniformDerivBounds (hasUniformDerivBounds_pullbackPotential hSt 18)
  obtain ⟨Cr, hCr0, hCr⟩ := exists_norm_iteratedFDeriv_le_of_hasUniformDerivBounds hlr
  choose Clb hClb0 hClb using fun j => exists_norm_iteratedFDeriv_le_of_hasUniformDerivBounds (hasUniformDerivBounds_log_neighbourDepth hSt 13 j)
  obtain ⟨CG, hCG0, hCG⟩ := exists_norm_iteratedFDeriv_le_of_hasUniformDerivBounds (hasUniformDerivBounds_rampedDepthCorrection hSt 2)
  obtain ⟨CL, hCL0, hCL⟩ := exists_norm_iteratedFDeriv_le_of_hasUniformDerivBounds (hasUniformDerivBounds_triangularEndDepthSum hSt 2)
  obtain ⟨CE, hCE0, hCE⟩ := exists_norm_iteratedFDeriv_le_of_hasUniformDerivBounds (hasUniformDerivBounds_basePotentialIncrement hSt 2)
  obtain ⟨Cd, hCd⟩ := (Fact.out : ProfileFunctionProperties).exists_abs_deriv_le
  set Cd' := max Cd 0
  have hCd'0 : 0 ≤ Cd' := le_max_right _ _
  have hCd' : ∀ A t l : ℝ, 0 < A → 0 ≤ t → 0 < A + l → t * (A + l) ≤ 9 / 10 →
      |deriv (selfInteractionTerm A t) l| ≤ Cd' / (A + l) ∧ |deriv (farInteractionTerm A t) l| ≤ Cd' * t := fun A t l h1 h2 h3 h4 => by
    obtain ⟨e1, e2⟩ := hCd A t l h1 h2 h3 h4
    exact ⟨e1.trans (div_le_div_of_nonneg_right (le_max_left _ _) h3.le),
      e2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h2)⟩
  set μ := min (c0 / 2 * β ^ 2) (c.radius ^ 2 / 5)
  have hμ : 0 < μ := lt_min (by positivity) (by have := hc.radius_pos; positivity)
  set X := Cd' * (2 * CG + CL) + CE
  have hX : 0 ≤ X := by positivity
  set t₀ := min T1 (μ / (4 * (X + 1)))
  set S := S1 + 4 * (c.lengthOffset + |depthThreshold c.parameters| + 2 * |c.initialDepth| + |c.terminalDepth| + 4) + 10 ^ 6 * CG + 40 * (CG + 1) ^ 2 / μ +
    24 * (Cd' + 1) * (CG + 1) / μ with hSdef
  set C := Cf + Cr + ∑ j, Clb j + 2 / μ + 1 with hCdef
  have hClbs : ∀ j, Clb j ≤ ∑ j, Clb j := fun j =>
    Finset.single_le_sum (f := Clb) (fun j _ => hClb0 j) (Finset.mem_univ j)
  have hsum0 : 0 ≤ ∑ j, Clb j := Finset.sum_nonneg fun j _ => hClb0 j
  have h2μ : 0 ≤ 2 / μ := by positivity
  have hC1 : 1 ≤ C := by linarith
  have hCinv : C⁻¹ ≤ μ / 2 := by
    rw [inv_le_comm₀ (by linarith) (by positivity)]
    have : (μ / 2)⁻¹ = 2 / μ := by field_simp
    linarith
  refine ⟨S, C, t₀, hC1, lt_min hT0 (by positivity), ?_⟩
  intro D t p ht0 ht1 hp hpK hS hreg Φ
  have hlamD := (hc.depth_tubeChart_eq D p hp).1
  have hraw : t * (c.lengthOffset + tubeLogWeight c.initialDepth D p) < 4 / 5 := by have := (hreg.2 D).1; rwa [hlamD] at this
  have hpos : 0 ≤ 4 * (c.lengthOffset + |depthThreshold c.parameters| + 2 * |c.initialDepth| + |c.terminalDepth| + 4) := by positivity
  have hp1 : 0 ≤ 10 ^ 6 * CG := by positivity
  have hp2 : 0 ≤ 40 * (CG + 1) ^ 2 / μ := by positivity
  have hp3 : 0 ≤ 24 * (Cd' + 1) * (CG + 1) / μ := by positivity
  have hS1 : S1 ≤ tubeLogWeight c.initialDepth D p := by linarith
  let i : DeepPointIndex c K T1 S1 := ⟨D, t, p, ht0, ht1.trans (min_le_left _ _), hp, hpK, hS1, hraw⟩
  have hia : i.shiftedDepth = c.lengthOffset + tubeLogWeight c.initialDepth D p := rfl
  have haS : S + 1 ≤ i.shiftedDepth := by rw [hia]; linarith
  have hs3 := abs_nonneg c.terminalDepth; have hs0 := abs_nonneg (depthThreshold c.parameters); have hs1 := abs_nonneg c.initialDepth
  have ha4 : 4 * (c.lengthOffset + |depthThreshold c.parameters| + 2 * |c.initialDepth| + 4) ≤ i.shiftedDepth := by linarith
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun j x hx => ?_, fun x hx => ?_⟩
  · have := hCf i x hx
    exact ⟨this.1, fun j hj => by
      have h1 := this.2 j hj; simp only [Pi.one_apply, mul_one] at h1
      exact h1.trans (by linarith [hCdef])⟩
  · have := hCr i x hx
    exact ⟨this.1, fun j hj => by
      have h1 := this.2 j hj; simp only [Pi.one_apply, mul_one] at h1
      exact h1.trans (by linarith [hClbs 0, hCdef])⟩
  · have := hClb j i x hx
    exact ⟨this.1, fun k hk => by
      have h1 := this.2 k hk; simp only [Pi.one_apply, mul_one] at h1
      exact h1.trans (by linarith [hClbs j, hCdef])⟩
  have hw := hmaps _ hpK x hx
  have hGx := hCG i x hx
  have hLx := hCL i x hx
  have hEx := hCE i x hx
  have hG1 : ‖fderiv ℝ (fun y => rampedDepthCorrection c.initialDepth D (p.2 + β * (realFourSpaceToComplexPair y).2)) x‖ ≤ CG := by
    rw [← norm_iteratedFDeriv_one]; simpa using hGx.2 1 (by norm_num)
  refine ⟨fun v => ?_, scaledExpChart_mem_deepLocus hSt i x hx ha4, tubeChart_scaledExpChart_mem_enlargedRegion hSt i x hx ha4, ?_,
    norm_fderiv_log_tubeLogWeight_le hSt i x hx CG hCG0 hG1 hGx.1 (by linarith), fun j => (norm_fderiv_log_neighbourDepth_le hSt i x hx j Mlb hMlb).trans hβM⟩
  · have htlt : t * c.triangularEndDepthSum D (p.2 + β * (realFourSpaceToComplexPair x).2) ≤ 1 / 100 := by
      have e1 := hSt.triangularEndDepthSum_nonneg D (p.2 + β * (realFourSpaceToComplexPair x).2)
      have e2 := hSt.triangularEndDepthSum_le D _ hw
      calc t * c.triangularEndDepthSum D (p.2 + β * (realFourSpaceToComplexPair x).2) ≤ T1 * (3 * Bmax) :=
            mul_le_mul (ht1.trans (min_le_left _ _)) e2 e1 hT0.le
        _ ≤ T1 * (c.lengthOffset + 3 * Bmax) := mul_le_mul_of_nonneg_left (by linarith) hT0.le
        _ ≤ 1 / 100 := hT1
    have hc0' : 2 * (c0 / 2) ≤ Laplacian.laplacian (fun w => c.basePotential 0 D w) (p.2 + β * (realFourSpaceToComplexPair x).2) := by
      have := hlap D _ hw; linarith
    have key := sub_le_inner_complexSecondDeriv_pullbackPotential c hA hc.radius_pos t D p β x hp.1 hβ ht0 (by rw [← hia]; exact hSt.shiftedDepth_pos i) (normalizedScaledDepth_bounds hSt i x hx) hraw
      (hSt.triangularEndDepthSum_nonneg _ _) htlt (isSmoothNear_basePotential_zero c hc D _ (hK1U _ hw).1 (hK1U _ hw).2) hGx.1 hLx.1 hEx.1 Cd' CG CL (CE * t)
      (c0 / 2) hCd'0 hCG0 hCd' hG1 (by simpa using hGx.2 2 le_rfl) (by simpa using hLx.2 2 le_rfl)
      (hEx.2 2 le_rfl) hc0' v
    have hE1 := sq_div_sq_add_mul_div_le_div_four (c.lengthOffset + tubeLogWeight c.initialDepth D p) μ CG Cd' hμ (by rw [← hia]; linarith) hCG0 hCd'0
      (by rw [← hia]; linarith) (by rw [← hia]; linarith)
    have hE2 := mul_le_div_four_of_le t t₀ μ X hμ hX ht0 ht1 (min_le_right _ _)
    have hv := sq_nonneg ‖v‖
    have hE : (5 * CG ^ 2 / (c.lengthOffset + tubeLogWeight c.initialDepth D p) ^ 2 + 3 * Cd' * CG / (c.lengthOffset + tubeLogWeight c.initialDepth D p) +
        Cd' * t * (2 * CG + CL) + CE * t) ≤ μ / 2 := by
      have : Cd' * t * (2 * CG + CL) + CE * t = t * X := by ring
      linarith
    have h1 : C⁻¹ * ‖v‖ ^ 2 ≤ μ / 2 * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hCinv hv
    have h2 : (5 * CG ^ 2 / (c.lengthOffset + tubeLogWeight c.initialDepth D p) ^ 2 + 3 * Cd' * CG / (c.lengthOffset + tubeLogWeight c.initialDepth D p) +
        Cd' * t * (2 * CG + CL) + CE * t) * ‖v‖ ^ 2 ≤ μ / 2 * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hE hv
    exact le_trans (by linarith) key
  · have := (tubeLogWeight_scaledExpChart_bounds hSt i x hx).1
    refine le_trans ?_ this
    have := le_abs_self c.terminalDepth
    have hSS : 4 * (c.lengthOffset + |depthThreshold c.parameters| + 2 * |c.initialDepth| + |c.terminalDepth| + 4) ≤ i.shiftedDepth := by linarith [hSdef]
    linarith

end
end MonopoleEquations.ScaledChartPotentialBounds
