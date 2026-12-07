import MonopoleEquations.NeckMetricEstimates.BaseCoordinateNumericalBounds
open scoped ContDiff Topology ComplexConjugate Real
open Set Filter Metric FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BaseCoordinateInvertibility
open MonopoleEquations.BubbleGluing

theorem baseGeometry {K : BubblingData} {D : ℝ × ℝ → ℂ} {CB : ℝ} (h : K.StandingHypotheses D CB) : BaseGeometry K.constants K.gluing D K.baseData CB :=
  h.2.2.2.2.2.2.2

theorem mem_cuspComplement_of_mem_latticeDiskRegion {g : GluingData} {z : ℂ} {j k : ℤ} (h : z ∈ g.latticeDiskRegion j k) : z ∈ g.cuspComplement ∧ ‖z - g.torusLattice j k‖ < 1 := by
  simp only [GluingData.latticeDiskRegion, Set.mem_setOf_eq] at h
  exact ⟨h.1, h.2.1⟩

theorem depth_eq_of_mem_latticeDiskRegion {K : BubblingData} {D : ℝ × ℝ → ℂ} {CB : ℝ} (h : K.StandingHypotheses D CB) {z : ℂ} {j k : ℤ}
    (hz : z ∈ K.gluing.latticeDiskRegion j k) : K.baseData.depth z = smoothRamp K.constants.initialDepth (-2 * logNorm (K.gluing.normalizedBaseCoord (z - K.gluing.torusLattice j k))) +
      smoothRamp K.constants.initialDepth (2 * logNorm (K.gluing.normalizedBaseCoord (z - K.gluing.torusLattice j k))) := by
  rw [(baseGeometry h).depth_eq_triangularEndDepthSum_of_mem j k z hz, triangularEndDepthSum_horizontalNeg, logNorm_twistedBaseCoord]

theorem depth_nonneg_and_le {K : BubblingData} {D : ℝ × ℝ → ℂ} {CB : ℝ} (h : K.StandingHypotheses D CB) {z : ℂ} (hz : z ∈ K.gluing.cuspComplement) :
    0 ≤ K.baseData.depth z ∧ K.baseData.depth z ≤ K.gluing.depth / 2 := by
  obtain ⟨hL6, hs1, -, -, -, -⟩ := numerical_bounds_of_standingHypotheses h
  rcases (baseGeometry h).mem_sheet_or_mem_latticeDisk z hz with ⟨j, hj⟩ | ⟨j, k, hjk⟩
  · rw [((baseGeometry h).depth_eq_zero_of_mem_deckBase j z hj).2]; constructor <;> linarith
  · have hl := abs_logNorm_normalizedBaseCoord_lt (by linarith) hz (mem_cuspComplement_of_mem_latticeDiskRegion hjk).2
    rw [depth_eq_of_mem_latticeDiskRegion h hjk]
    have t1 := smoothRamp_nonneg hs1 (-2 * logNorm (K.gluing.normalizedBaseCoord (z - K.gluing.torusLattice j k)))
    have t2 := smoothRamp_nonneg hs1 (2 * logNorm (K.gluing.normalizedBaseCoord (z - K.gluing.torusLattice j k)))
    have t3 := smoothRamp_le_max hs1 (-2 * logNorm (K.gluing.normalizedBaseCoord (z - K.gluing.torusLattice j k)))
    have hramp := smoothRamp_le_max hs1 (2 * logNorm (K.gluing.normalizedBaseCoord (z - K.gluing.torusLattice j k)))
    rw [abs_lt] at hl
    refine ⟨by linarith, ?_⟩
    rcases le_total 0 (logNorm (K.gluing.normalizedBaseCoord (z - K.gluing.torusLattice j k))) with h0 | h0
    · rw [max_eq_right (by linarith)] at t3; rw [max_eq_left (by linarith)] at hramp; linarith
    · rw [max_eq_left (by linarith)] at t3; rw [max_eq_right (by linarith)] at hramp; linarith

theorem mem_latticeDiskRegion_of_scaledLogNorm_gt {K : BubblingData} {D : ℝ × ℝ → ℂ} {CB : ℝ} (h : K.StandingHypotheses D CB) {z : ℂ} (hz : z ∈ K.gluing.cuspComplement) {j k : ℤ}
    (hjk : ‖z - K.gluing.torusLattice j k‖ < 1) (h240 : 240 < |K.gluing.scaledLogNorm (K.gluing.normalizedBaseCoord (z - K.gluing.torusLattice j k))|) :
    z ∈ K.gluing.latticeDiskRegion j k ∧ 12 / 25 * K.gluing.depth < K.baseData.depth z ∧ 2 < |logNorm (K.gluing.normalizedBaseCoord (z - K.gluing.torusLattice j k))| := by
  obtain ⟨hL6, hs1, hs1A, hAL, -, -⟩ := numerical_bounds_of_standingHypotheses h
  have hl := abs_logNorm_gt_of_scaledLogNorm_gt (by linarith) h240
  have hX := logNorm_localCoordAtOne_nonneg (w := K.gluing.normalizedBaseCoord (z - K.gluing.torusLattice j k)) (by linarith)
  have hB : z ∈ K.gluing.latticeDiskRegion j k := by
    simp only [GluingData.latticeDiskRegion, Set.mem_setOf_eq]
    refine ⟨hz, hjk, by linarith [hX.1], ?_⟩
    intro h1; rw [h1] at hl; norm_num [logNorm] at hl; linarith
  refine ⟨hB, ?_, by linarith⟩
  rw [depth_eq_of_mem_latticeDiskRegion h hB]
  have t1 := smoothRamp_nonneg hs1 (-2 * logNorm (K.gluing.normalizedBaseCoord (z - K.gluing.torusLattice j k)))
  have t2 := smoothRamp_nonneg hs1 (2 * logNorm (K.gluing.normalizedBaseCoord (z - K.gluing.torusLattice j k)))
  rcases lt_abs.1 hl with h0 | h0
  · rw [smoothRamp_eq_self_of_le (a := K.constants.initialDepth) (s := 2 * logNorm (K.gluing.normalizedBaseCoord (z - K.gluing.torusLattice j k))) (by linarith)]; linarith
  · rw [smoothRamp_eq_self_of_le (a := K.constants.initialDepth) (s := -2 * logNorm (K.gluing.normalizedBaseCoord (z - K.gluing.torusLattice j k))) (by linarith)]; linarith

theorem hasInjectiveFDerivAt_normalizedBaseCoord_sub (g : GluingData) (l x : ℂ) (hq : (g.expNegDepth : ℂ) ≠ 0) (h1 : Complex.exp (x - l) + 1 ≠ 0)
    (h2 : 2 * localCoordAtOne (Complex.exp (x - l)) ≠ -(g.expNegDepth : ℂ) ^ 2) : HasInjectiveFDerivAt (fun y => g.normalizedBaseCoord (y - l)) x := by
  have e : (fun y => g.normalizedBaseCoord (y - l)) =
      bubbleLinearFractional ((g.expNegDepth : ℂ) ^ 2) ∘ (fun y => conj y) ∘ localCoordAtOne ∘ Complex.exp ∘ (fun y => y - l) := by
    funext y; simp [GluingData.normalizedBaseCoord, GluingData.horizontalNegBaseCoord, bubbleLinearFractional]
  rw [e]
  refine HasInjectiveFDerivAt.comp ?_ (HasInjectiveFDerivAt.comp (HasInjectiveFDerivAt.conj _) (HasInjectiveFDerivAt.comp (HasInjectiveFDerivAt.localCoordAtOne_of_add_one_ne_zero _ h1) (HasInjectiveFDerivAt.comp (HasInjectiveFDerivAt.exp _) (HasInjectiveFDerivAt.sub_const x l))))
  apply HasInjectiveFDerivAt.bubbleLinearFractional_of_ne_zero _ _ (pow_ne_zero 2 hq)
  simp only [Function.comp]
  intro h; apply h2
  have := congrArg conj h
  simp at this
  have h22 : (starRingEnd ℂ) (2 : ℂ) = 2 := map_ofNat _ 2
  rw [h22] at this
  linear_combination this

theorem hasInjectiveFDerivAt_conj_twistedBaseCoord (g : GluingData) (l z : ℂ) (b : ℝ) (hF : HasInjectiveFDerivAt (fun y => g.normalizedBaseCoord (y - l)) z)
    (hb : ∀ᶠ y in 𝓝 z, g.twists.radialTwist (logNorm (g.normalizedBaseCoord (y - l))) = b) : HasInjectiveFDerivAt (fun y => conj (g.twistedBaseCoord (y - l))) z := by
  have h : HasInjectiveFDerivAt ((fun y => conj y) ∘ (fun y => y * Complex.exp (-(b : ℂ) * Complex.I)) ∘
      (fun y => g.normalizedBaseCoord (y - l))) z :=
    HasInjectiveFDerivAt.comp (HasInjectiveFDerivAt.conj _) (HasInjectiveFDerivAt.comp (HasInjectiveFDerivAt.mul_const _ _ (Complex.exp_ne_zero _)) hF)
  refine h.congr_of_eventuallyEq (hb.mono fun y hy => ?_)
  simp only [Function.comp, GluingData.twistedBaseCoord, hy]

theorem logNorm_conj_twistedBaseCoord (g : GluingData) (u : ℂ) : logNorm (conj (g.twistedBaseCoord u)) = logNorm (g.normalizedBaseCoord u) := by
  rw [← logNorm_twistedBaseCoord]; simp [logNorm]

theorem logNorm_exp (a : ℂ) : logNorm (Complex.exp a) = a.re := by
  simp [logNorm, Complex.norm_exp]

end MonopoleEquations.BaseCoordinateInvertibility
