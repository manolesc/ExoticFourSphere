import MonopoleEquations.ControlledCharts.FaceSecondOrderFormBound
open scoped ContDiff Topology Real RealInnerProductSpace Manifold
open Set Metric Filter FourManifoldQuotient MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.FaceOverlapCorrection

theorem eventually_mul_exp_neg_half_mul_sq_le (A C : ℝ) : ∀ᶠ s in atTop, ∀ l ≥ s, C * Real.exp (-(l / 2)) * (A + l) ^ 2 ≤ 7 / 16 := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
    (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
  set ε : ℝ := 7 / (256 * (|C| + 1)) with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (h.eventually (gt_mem_nhds hε0))
  filter_upwards [eventually_ge_atTop (max N (max |A| 0))] with s hs l hl
  have hlN : N ≤ l := le_trans (le_max_left _ _) (le_trans hs hl)
  have hlA : |A| ≤ l := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans hs hl))
  have hl0 : 0 ≤ l := le_trans (abs_nonneg A) hlA
  have h1 := hN l hlN
  simp only [Function.comp_apply, id] at h1
  have hA2 : (A + l) ^ 2 ≤ 16 * (l / 2) ^ 2 := by
    have : |A + l| ≤ 2 * l := by
      calc |A + l| ≤ |A| + |l| := abs_add_le _ _
        _ ≤ 2 * l := by rw [abs_of_nonneg hl0]; linarith
    have := pow_le_pow_left₀ (abs_nonneg _) this 2
    rw [sq_abs] at this; nlinarith
  have he : 0 < Real.exp (-(l / 2)) := Real.exp_pos _
  have hC : C ≤ |C| := le_abs_self C
  calc C * Real.exp (-(l / 2)) * (A + l) ^ 2 ≤ |C| * Real.exp (-(l / 2)) * (16 * (l / 2) ^ 2) := by
        have h3 : 0 ≤ (A + l) ^ 2 := sq_nonneg _
        have h4 := mul_le_mul_of_nonneg_right hC (mul_nonneg he.le h3)
        have h5 := mul_le_mul_of_nonneg_left hA2 (mul_nonneg (abs_nonneg C) he.le)
        linear_combination h4 + h5
    _ = 16 * |C| * ((l / 2) ^ 2 * Real.exp (-(l / 2))) := by ring
    _ ≤ 16 * |C| * ε := by gcongr
    _ ≤ 7 / 16 := by
        rw [hε]; field_simp; nlinarith [abs_nonneg C]

section
variable [Fact OrthogonalComplexStructureFacts]
theorem isSmoothNear_comp_realFourSpaceToComplexPair {f : ComplexTwoSpace → ℝ} {y : RealFourSpace} (h : IsSmoothNear f (realFourSpaceToComplexPair y)) : IsSmoothNear (f ∘ realFourSpaceToComplexPair) y := by
  have := (continuous_realFourSpaceToComplexPair.continuousAt (x := y)).tendsto.eventually h
  filter_upwards [this] with x hx using contDiffAt_comp_realFourSpaceToComplexPair hx
end
end MonopoleEquations.FaceOverlapCorrection

namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.FaceOverlapCorrection

theorem overlapCorrectionBoundShallowNeighbors_holds [Fact OrthogonalComplexStructureFacts] [Fact ComplexSecondDerivCalculus] [Fact HolomorphicMapCalculus] [Fact TubeChartProperties] [Fact LogSumSqExtendsAcrossDivisor] [Fact TubeLogDensityRatioExtends]
    [Fact TubeDepthProperties] [Fact DepthFunctionProperties] [Fact PotentialsSmooth] [Fact FaceSymmetryProperties] : OverlapCorrectionBoundShallowNeighbors := by
  have hQ := ((Fact.out : TubeDepthProperties).and (Fact.out : DepthFunctionProperties)).and (Fact.out : PotentialsSmooth)
  choose uh huh using (Fact.out : LogSumSqExtendsAcrossDivisor)
  have hSI := (Fact.out : FaceSymmetryProperties).isOpen_genericLocus_and_potentials_smooth
  unfold OverlapCorrectionBoundShallowNeighbors
  rw [eventually_constantChoiceFilter_iff] at hQ ⊢
  filter_upwards [hQ, (Fact.out : TubeChartProperties), (Fact.out : TubeLogDensityRatioExtends)] with k hk hTC hER
  choose R hR using hER
  filter_upwards [hk, eventually_ge_atTop 1] with s1 hk1 hs1
  filter_upwards [hk1] with A hk2
  filter_upwards [hk2] with r hk3
  filter_upwards [hk3, eventually_ge_atTop (s1 + 1), eventually_ge_atTop 0] with S2 hk4 hS2a hS2b
  have hgam : ∀ D, ∀ w : ℂ, w ≠ 0 → w ≠ 1 → IsSmoothNear (rampedDepthCorrection s1 D) w := by
    obtain ⟨r1, hr1⟩ := hk4.exists
    obtain ⟨s3, hs3⟩ := hr1.exists
    intro D w hw0 hw1
    exact ((hs3.1.2.2.2.2.2.2.2.2.2.2 D).1 s1 hs1 w hw0 hw1).1
  have hU : ∀ D, ∃ η > 0, ∃ Cst : ℝ, ∀ c : ConstantChoice, c.parameters = k → c.initialDepth = s1 → ConstantsCompatible c D → ∀ p, DeepPointRegularity c D p →
      p.2 ∈ punctureAvoidingAnnulus S2 → ‖p.1‖ < η → SecondOrderFormBound c D (tubeChart c.parameters D p) Cst := fun D =>
    exists_uniform_secondOrderFormBound_of_isCompact k D s1 (fun w hw0 hw1 => (hTC D).1 w hw0 hw1) (R D) (hR D) (uh D) (huh D) (hgam D)
      (isCompact_punctureAvoidingAnnulus S2) (fun w hw => ne_zero_and_ne_one_of_mem_punctureAvoidingAnnulus hw)
  choose η hη Cst hP using hU
  filter_upwards [hk4] with r1 hk5
  have hdec : ∀ᶠ s3 in atTop, ∀ D, Real.exp (-(s3 / 2)) < η D ∧
      ∀ l ≥ s3, Cst D * Real.exp (-(l / 2)) * (A + l) ^ 2 ≤ 7 / 16 := by
    rw [Filter.eventually_all]; intro D
    have ht : Tendsto (fun s : ℝ => Real.exp (-(s / 2))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    exact (ht.eventually (gt_mem_nhds (hη D))).and (eventually_mul_exp_neg_half_mul_sq_le A (Cst D))
  filter_upwards [hk5, hdec, eventually_ge_atTop 0] with s3 hgood hdec hs30
  obtain ⟨⟨hLam, hDB⟩, hPS⟩ := hgood
  set c : ConstantChoice := ⟨k, s1, A, r, S2, r1, s3⟩ with hc
  obtain ⟨-, -, hA1, -, -, hS2, -, -, hs3S, hDBD⟩ := hDB
  intro D u hu hlam hnb v
  obtain ⟨hL1, hL2, -⟩ := hLam D
  obtain ⟨hsm, hl0, hdeep, -⟩ := hL1 u hu
  have hS2pos : 0 < S2 := by linarith
  have h23 : 2 * s1 + 3 ≤ c.depth D u := by
    have : c.terminalDepth ≤ c.depth D u := hlam
    simp only [hc] at this ⊢; linarith
  obtain ⟨p, hp, rfl⟩ := hdeep h23
  obtain ⟨hlamp, hnbp, hoth⟩ := hL2 p hp
  obtain ⟨-, -, -, hDeepO, -, hextD⟩ := hDBD D
  have hbd : ∀ j, endDepth D j p.2 ≤ S2 := by
    intro j
    have h1 := hnb j; rw [hnbp j] at h1
    exact le_of_smoothRamp_le h1 hS2a
  have hK : p.2 ∈ punctureAvoidingAnnulus S2 := mem_punctureAvoidingAnnulus_of_endDepth_le hS2b D hp.2.1 hp.2.2.1 hbd
  have hp1 : ‖p.1‖ < η D :=
    lt_of_le_of_lt (norm_fst_le_exp_neg_half_of_le_tubeLogWeight (a := s1) (by linarith) hs30 hp.1 (by rw [← hlamp]; exact hlam)) (hdec D).1
  have hbe : ∀ E, E ≠ D → ∀ᶠ u' in 𝓝 (tubeChart c.parameters D p), c.depthCutoff E u' = 0 := by
    intro E hE
    obtain ⟨hsmE, hlE, -, -⟩ := (hLam E).1 (tubeChart c.parameters D p) hu
    have hle : c.depth E (tubeChart c.parameters D p) ≤ S2 := by
      by_cases h : ∃ j, E = neighborFace D j
      · obtain ⟨j, rfl⟩ := h; exact hnb j
      · push Not at h; rw [hoth E hE h]; exact hS2b
    exact depthCutoff_eventually_zero_of_depth_lt c E hsmE.self_of_nhds.continuousAt (by simp only [hc] at hle ⊢; linarith)
  have hPt : DeepPointRegularity c D p := by
    refine ⟨hp, overlapCorrection_eventuallyEq_of_depthCutoff_eventually_zero c D _ hbe, ?_, ?_, ?_, hl0⟩
    · exact isSmoothNear_comp_realFourSpaceToComplexPair (by rw [realFourSpaceToComplexPair_complexPairToRealFourSpace]; exact (hPS.1 _ hu).1)
    · exact isSmoothNear_comp_realFourSpaceToComplexPair (by rw [realFourSpaceToComplexPair_complexPairToRealFourSpace]; exact (hSI.2 _ hu).1)
    · have : ContDiffAt ℝ ∞ (c.depth D) (realFourSpaceToComplexPair (complexPairToRealFourSpace (tubeChart c.parameters D p))) := by rw [realFourSpaceToComplexPair_complexPairToRealFourSpace]; exact hsm.self_of_nhds
      exact (contDiffAt_comp_realFourSpaceToComplexPair this).differentiableAt (by simp)
  have hCH : ConstantsCompatible c D := ⟨hA1, fun q hq => hextD (tubeLogDensityRatio k D) q hq, fun q hq => (hL2 q hq).1, hDeepO⟩
  obtain ⟨h0, h1⟩ := hP D c rfl rfl hCH p hPt hK hp1 v
  have hsmall := (hdec D).2 (c.depth D (tubeChart c.parameters D p)) hlam
  set F := ⟪complexSecondDeriv (logSumSqTwoForms ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (tubeChart c.parameters D p)) v, v⟫
  set M := ⟪complexSymmProduct (fderiv ℝ (c.depth D ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (tubeChart c.parameters D p))) (fderiv ℝ (c.depth D ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (tubeChart c.parameters D p))) v, v⟫
    / (c.lengthOffset + c.depth D (tubeChart c.parameters D p)) ^ 2 with hM
  have hM0 : 0 ≤ M := by
    have := inner_complexSymmProduct_self_nonneg (fderiv ℝ (c.depth D ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (tubeChart c.parameters D p))) v; rw [hM]; positivity
  have hsum : M ≤ ∑ E, ⟪complexSymmProduct (fderiv ℝ (c.depth E ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (tubeChart c.parameters D p)))
      (fderiv ℝ (c.depth E ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (tubeChart c.parameters D p))) v, v⟫ / (c.lengthOffset + c.depth E (tubeChart c.parameters D p)) ^ 2 := by
    rw [hM]
    refine Finset.single_le_sum (f := fun E => ⟪complexSymmProduct (fderiv ℝ (c.depth E ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (tubeChart c.parameters D p)))
      (fderiv ℝ (c.depth E ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (tubeChart c.parameters D p))) v, v⟫ / (c.lengthOffset + c.depth E (tubeChart c.parameters D p)) ^ 2)
      (fun E _ => ?_) (Finset.mem_univ D)
    have := inner_complexSymmProduct_self_nonneg (fderiv ℝ (c.depth E ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (tubeChart c.parameters D p))) v; positivity
  have hQf : c.lowerQuadraticForm (tubeChart c.parameters D p) v = 7 / 8 * F + ∑ E, ⟪complexSymmProduct (fderiv ℝ (c.depth E ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (tubeChart c.parameters D p)))
      (fderiv ℝ (c.depth E ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (tubeChart c.parameters D p))) v, v⟫ / (c.lengthOffset + c.depth E (tubeChart c.parameters D p)) ^ 2 := rfl
  rw [hQf]
  have hW : 0 ≤ F + M := by linarith
  have := mul_le_mul_of_nonneg_right hsmall hW
  have hA : (c.lengthOffset + c.depth D (tubeChart c.parameters D p)) = A + c.depth D (tubeChart c.parameters D p) := rfl
  rw [hA] at h1
  linarith

instance instFactOverlapCorrectionBoundShallowNeighbors
    [Fact OrthogonalComplexStructureFacts] [Fact ComplexSecondDerivCalculus] [Fact HolomorphicMapCalculus] [Fact TubeChartProperties] [Fact LogSumSqExtendsAcrossDivisor] [Fact TubeLogDensityRatioExtends]
    [Fact TubeDepthProperties] [Fact DepthFunctionProperties] [Fact PotentialsSmooth] [Fact FaceSymmetryProperties] : Fact OverlapCorrectionBoundShallowNeighbors := ⟨overlapCorrectionBoundShallowNeighbors_holds⟩

end MonopoleEquations.BubbleGluing
