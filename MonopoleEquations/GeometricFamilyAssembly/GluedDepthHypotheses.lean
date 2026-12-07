import MonopoleEquations.GeometricFamilyAssembly.BubbleGluingConditions
open scoped ContDiff Topology Real ComplexConjugate Manifold
open Set Metric Filter FourManifoldQuotient Complex
noncomputable section
namespace MonopoleEquations.GluedDepthEstimates
open MonopoleEquations.BubbleGluing

structure ConstantGluingHypotheses (c : ConstantChoice) (g : GluingData) : Prop where
  params_eq : g.params = c.parameters
  tubeAtlas : TubeAtlas c.parameters
  two_mul_depthThreshold_add_two_le : 2 * depthThreshold c.parameters + 2 ≤ c.initialDepth
  one_le_lengthOffset : 1 ≤ c.lengthOffset
  two_mul_initialDepth_add_four_le : 2 * c.initialDepth + 4 ≤ c.depthBound
  four_mul_depthBound_le : 4 * c.depthBound ≤ c.terminalDepth
  mem_tubeDomain_of_tubeLogWeight_ge : ∀ D : TubeFace, ∀ p : ComplexTwoSpace, p.1 ≠ 0 → p.2 ≠ 0 → p.2 ≠ 1 → c.initialDepth - 1 ≤ tubeLogWeight (depthThreshold c.parameters) D p →
    p ∈ BubbleGluing.tubeDomain c.parameters D ∧ relativeNormalSize c.parameters D p ≤ tubeRadius c.parameters / 2
  tubeLogWeight_le : ∀ D : TubeFace, ∀ p : ComplexTwoSpace, tubeLogWeight (depthThreshold c.parameters) D p ≤ tubeLogWeight c.initialDepth D p
  endDepth_le_two_of_depthThreshold_le : ∀ D : TubeFace, ∀ (w : ℂ) (j j' : Fin 3), j ≠ j' → depthThreshold c.parameters ≤ endDepth D j w → endDepth D j' w ≤ 2
  extendByZero_tubeChart : ∀ D : TubeFace, ∀ f : ComplexTwoSpace → ℝ, ∀ p ∈ BubbleGluing.tubeDomain c.parameters D, BubbleGluing.extendByZero c.parameters D f (tubeChart c.parameters D p) = f p
  depth_of_mem_genericLocus : ∀ D : TubeFace, ∀ u ∈ genericLocus, IsSmoothNear (c.depth D) u ∧ 0 ≤ c.depth D u ∧
    (2 * c.initialDepth + 3 ≤ c.depth D u → ∃ p ∈ c.deepLocus D, tubeChart c.parameters D p = u) ∧
    (c.depth D u ≠ 0 → ∃ p ∈ BubbleGluing.tubeDomain c.parameters D, tubeChart c.parameters D p = u ∧ c.initialDepth < tubeLogWeight (depthThreshold c.parameters) D p)
  depth_tubeChart_of_mem_deepLocus : ∀ D : TubeFace, ∀ p ∈ c.deepLocus D, c.depth D (tubeChart c.parameters D p) = tubeLogWeight c.initialDepth D p ∧
    (∀ j, c.depth (neighborFace D j) (tubeChart c.parameters D p) = c.neighbourDepth D j p.2) ∧
    ∀ E, E ≠ D → (∀ j, E ≠ neighborFace D j) → c.depth E (tubeChart c.parameters D p) = 0
  cutoffProfileProperties : g.CutoffProfileProperties
  fromNormalizedProperties : g.FromNormalizedProperties
  normalizedTubeChartProperties : g.NormalizedTubeChartProperties
  tubeNeighborProperties : g.TubeNeighborProperties
  middleDomainProperties : g.MiddleDomainProperties
  topologicalProperties : g.TopologicalProperties
  normalizedTubeChart_mem_middleDomain_iff : ∀ D, ∀ p ∈ g.normalizedTubeDomain D, (g.normalizedTubeChart D p ∈ g.middleDomain ↔ -1 < g.scaledLogNorm p.1 ∧
    ∀ j, -1 < neighborLogRadius D j (g.scaledLogNorm p.1) (g.neighborOffset D j p.2) ∧ 30 < ‖logCellCoords D j (g.scaledLogNorm p.1) (g.neighborOffset D j p.2)‖)
  hundredThousand_le_depth : 100000 ≤ g.depth
  constants_le_sixteenthRoot : 1000 * (c.lengthOffset + c.initialDepth + c.terminalDepth + 10) ≤ sixteenthRoot g.depth
  sixteenthRoot_le_depth : 1000 * sixteenthRoot g.depth ≤ g.depth

theorem smoothRamp_le_max_zero (a s : ℝ) : smoothRamp a s ≤ max s 0 := by
  unfold smoothRamp smoothStep
  have h0 := Real.smoothTransition.nonneg (s - a)
  have h1 := Real.smoothTransition.le_one (s - a)
  rcases le_total 0 s with hs | hs
  · have : s * smoothStep (s - a) ≤ s * 1 := mul_le_mul_of_nonneg_left h1 hs
    linarith [le_max_left s 0]
  · have : s * smoothStep (s - a) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hs h0
    linarith [le_max_right s 0]

theorem smoothRamp_nonneg (a s : ℝ) (ha : 0 ≤ a) : 0 ≤ smoothRamp a s := by
  unfold smoothRamp smoothStep
  rcases le_total s a with hs | hs
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; simp
  · exact mul_nonneg (by linarith) (Real.smoothTransition.nonneg _)

theorem smoothRamp_eq_self_of_add_one_le (a s : ℝ) (h : a + 1 ≤ s) : smoothRamp a s = s := by
  unfold smoothRamp smoothStep; rw [Real.smoothTransition.one_of_one_le (by linarith)]; simp

theorem smoothRamp_eq_zero_of_le (a s : ℝ) (h : s ≤ a) : smoothRamp a s = 0 := by
  unfold smoothRamp smoothStep; rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; simp

theorem logNorm_mul {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) : logNorm (a * b) = logNorm a + logNorm b := by
  simp only [logNorm, norm_mul]; exact Real.log_mul (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hb)

theorem logNorm_div {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) : logNorm (a / b) = logNorm a - logNorm b := by
  simp only [logNorm, norm_div]; exact Real.log_div (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hb)

theorem logNorm_inv (a : ℂ) : logNorm a⁻¹ = -logNorm a := by simp [logNorm, Real.log_inv]

theorem logNorm_conj (a : ℂ) : logNorm (conj a) = logNorm a := by simp [logNorm]

theorem logNorm_neg (a : ℂ) : logNorm (-a) = logNorm a := by simp [logNorm]

theorem logNorm_exp_mul_I (r : ℝ) : logNorm (exp (r * I)) = 0 := by
  simp [logNorm, Complex.norm_exp_ofReal_mul_I]

theorem logNorm_ofReal_exp (r : ℝ) : logNorm ((Real.exp r : ℝ) : ℂ) = r := by
  simp [logNorm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

theorem logNorm_expNegDepth (g : GluingData) : logNorm (g.expNegDepth : ℂ) = -g.depth := by
  simp [logNorm, GluingData.expNegDepth, Complex.norm_exp]

theorem logNorm_eq_scaledLogNorm_mul (g : GluingData) (hL : 0 < g.depth) (z : ℂ) : logNorm z = g.scaledLogNorm z * (g.depth / 1000) := by
  simp only [GluingData.scaledLogNorm, GluingData.heightUnit]; field_simp

theorem ofReal_exp_ne_zero (r : ℝ) : ((Real.exp r : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (Real.exp_pos r).ne'

theorem expNegDepth_ne_zero (g : GluingData) : (g.expNegDepth : ℂ) ≠ 0 := by
  simp only [GluingData.expNegDepth]; exact ofReal_exp_ne_zero _

end MonopoleEquations.GluedDepthEstimates
