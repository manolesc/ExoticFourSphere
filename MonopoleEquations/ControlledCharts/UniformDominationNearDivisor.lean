import MonopoleEquations.ControlledCharts.DominationNearDivisor
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.DepthFunctionDomination
open MonopoleEquations MonopoleEquations.BubbleGluing

theorem exists_uniform_dominates_depth_near_divisor [Fact OrthogonalComplexStructureFacts] [Fact ComplexSecondDerivCalculus] [Fact HolomorphicMapCalculus] [Fact LogAbsDetFDerivPullbackProperties] [Fact FaceSymmetryProperties] [Fact LogSumSqExtendsAcrossDivisor]
    {c : ConstantChoice} (hL : TubeDepthPropertiesFor c) (hDB : DepthFunctionPropertiesFor c) (hC : CornerChartPropertiesFor c) (hT : TubeChartPropertiesFor c.parameters) (hs1 : 1 ≤ c.initialDepth) (D : TubeFace) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, ∀ p ∈ c.deepLocus D, (∀ j, endDepth D j p.2 ≤ c.initialDepth + 1) → ‖p.1‖ < δ → ∀ E,
      Dominates C (complexSecondDeriv (logSumSqTwoForms ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (tubeChart c.parameters D p))) (complexSecondDeriv (c.depth E ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (tubeChart c.parameters D p))) := by
  obtain ⟨ρ, R, hρ, -, hbb⟩ := exists_norm_bounds_of_endDepth_le (c.initialDepth + 1) D
  set K := {w : ℂ | ρ ≤ ‖w‖ ∧ ‖w‖ ≤ R ∧ ρ ≤ ‖w - 1‖}
  have hK0 : IsCompact (({0} : Set ℂ) ×ˢ K) := isCompact_singleton.prod (isCompact_setOf_norm_bounds ρ R)
  obtain ⟨C, U, hU, hQ⟩ := exists_nhdsSet_uniform_of_locally_monotone hK0 (fun C p => p ∈ c.deepLocus D → ∀ E,
      Dominates C (complexSecondDeriv (logSumSqTwoForms ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (tubeChart c.parameters D p))) (complexSecondDeriv (c.depth E ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (tubeChart c.parameters D p))))
    (fun C C' x hle h hx E => (h hx E).mono hle) (by
      rintro x ⟨hx1, hx2⟩
      have hx : x = (0, x.2) := Prod.ext hx1 rfl
      have hw0 : x.2 ≠ 0 := by intro e; have := hx2.1; rw [e, norm_zero] at this; linarith
      have hw1 : x.2 ≠ 1 := by intro e; have := hx2.2.2; rw [e, sub_self, norm_zero] at this; linarith
      rw [hx]
      exact eventually_dominates_depth_near_divisor hL hDB hC hT hs1 D hw0 hw1)
  obtain ⟨U', hU'o, hsub, hU'U⟩ := mem_nhdsSet_iff_exists.1 hU
  obtain ⟨δ, hδ, hth⟩ := hK0.exists_thickening_subset_open hU'o hsub
  refine ⟨δ, hδ, C, fun p hp hbd hp1 E => ?_⟩
  have hpK : p.2 ∈ K := hbb p.2 hp.2.1 hp.2.2.1 hbd
  have hpU : p ∈ U := by
    refine hU'U (hth (mem_thickening_iff.2 ⟨(0, p.2), ⟨rfl, hpK⟩, ?_⟩))
    rw [Prod.dist_eq, dist_self, dist_zero_right]
    exact max_lt hp1 hδ
  exact hQ p hpU hp E

theorem exists_dominates_depth_of_depth_le [Fact OrthogonalComplexStructureFacts] [Fact ComplexSecondDerivCalculus] [Fact FaceSymmetryProperties] {c : ConstantChoice} (hL : TubeDepthPropertiesFor c) (S : ℝ) :
    ∃ C : ℝ, ∀ u ∈ genericLocus, (∀ D, c.depth D u ≤ S) → ∀ E,
      Dominates C (complexSecondDeriv (logSumSqTwoForms ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u)) (complexSecondDeriv (c.depth E ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u)) := by
  obtain ⟨C, hC⟩ := exists_uniform_of_locally_monotone ((hL .vertical).2.2 S) (fun C u => ∀ E,
      Dominates C (complexSecondDeriv (logSumSqTwoForms ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u)) (complexSecondDeriv (c.depth E ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u)))
    (fun C C' x hle h E => (h E).mono hle) (by
      rintro u0 ⟨hu0, -⟩
      obtain ⟨hsF, -, -, hpos⟩ := (Fact.out : FaceSymmetryProperties).isOpen_genericLocus_and_potentials_smooth.2 u0 hu0
      have hcH : ContinuousAt (complexSecondDeriv (logSumSqTwoForms ∘ realFourSpaceToComplexPair)) (complexPairToRealFourSpace u0) :=
        ((Fact.out : ComplexSecondDerivCalculus).isSmoothNear_complexSecondDeriv (isSmoothNear_comp_realFourSpaceToComplexPair_apply hsF)).self_of_nhds.continuousAt
      have hcL : ∀ E, ContinuousAt (complexSecondDeriv (c.depth E ∘ realFourSpaceToComplexPair)) (complexPairToRealFourSpace u0) := fun E =>
        ((Fact.out : ComplexSecondDerivCalculus).isSmoothNear_complexSecondDeriv (isSmoothNear_comp_realFourSpaceToComplexPair_apply ((hL E).1 u0 hu0).1)).self_of_nhds.continuousAt
      obtain ⟨C, -, hev⟩ := exists_eventually_dominates_of_inner_pos hcH (fun v hv => hpos.1.2 v hv) hcL
      exact ⟨C, eventually_nhds_comp_complexPairToRealFourSpace_of_image (P := fun x => ∀ E, Dominates C (complexSecondDeriv (logSumSqTwoForms ∘ realFourSpaceToComplexPair) x) (complexSecondDeriv (c.depth E ∘ realFourSpaceToComplexPair) x)) hev⟩)
  exact ⟨C, fun u hu hS E => hC u ⟨hu, hS⟩ E⟩

theorem smoothRamp_nonneg {a s : ℝ} (ha : 0 ≤ a) : 0 ≤ smoothRamp a s := by
  unfold smoothRamp
  rcases le_or_gt s a with h | h
  · simp [smoothStep, Real.smoothTransition.zero_of_nonpos (by linarith : s - a ≤ 0)]
  · exact mul_nonneg (by linarith) (Real.smoothTransition.nonneg _)

theorem one_le_faceMultiplicity_and_le_two (D : TubeFace) : 1 ≤ faceMultiplicity D ∧ faceMultiplicity D ≤ 2 := by
  unfold faceMultiplicity; split_ifs <;> norm_num

theorem norm_fst_lt_of_lt_tubeLogWeight {c : ConstantChoice} (hs1 : 1 ≤ c.initialDepth) {D : TubeFace} {p : ComplexTwoSpace} (hp : p.1 ≠ 0) {δ S : ℝ} (hδ : 0 < δ)
    (hS : -(2 * Real.log δ) ≤ S) (hS0 : 0 ≤ S) (h : S < tubeLogWeight c.initialDepth D p) : ‖p.1‖ < δ := by
  have hg : rampedDepthCorrection c.initialDepth D p.2 ≤ 0 := by
    unfold rampedDepthCorrection; have := smoothRamp_nonneg (a := c.initialDepth) (s := endDepth D (if isVertical D then 2 else 1) p.2) (by linarith)
    linarith
  obtain ⟨hm1, hm2⟩ := one_le_faceMultiplicity_and_le_two D
  unfold tubeLogWeight at h
  have h1 : S < faceMultiplicity D * (-logNorm p.1) := by nlinarith
  have h2 : -logNorm p.1 > -Real.log δ := by
    by_contra hc; push Not at hc
    have h3 : 0 ≤ -logNorm p.1 ∨ -logNorm p.1 < 0 := le_or_gt 0 _
    rcases h3 with h3 | h3
    · nlinarith
    · nlinarith
  have h4 : Real.log ‖p.1‖ < Real.log δ := by unfold logNorm at h2; linarith
  exact (Real.log_lt_log_iff (norm_pos_iff.2 hp) hδ).1 h4

end MonopoleEquations.DepthFunctionDomination
