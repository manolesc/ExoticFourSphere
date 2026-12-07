import MonopoleEquations.ControlledCharts.CornerChartConditions
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.CornerOverlapCorrection

section
variable [Fact OrthogonalComplexStructureFacts] [Fact ComplexSecondDerivCalculus] [Fact HolomorphicMapCalculus] [Fact LogAbsDetFDerivPullbackProperties] [Fact FaceSymmetryProperties]

theorem realFourSpaceToComplexPair_zero : realFourSpaceToComplexPair (0 : RealFourSpace) = 0 := by rw [← complexPairEquivRealFourSpace_symm_apply, map_zero]

theorem logNormCoordinate_fstCLM (z : ComplexTwoSpace) : logNormCoordinate fstCLM (complexPairToRealFourSpace z) = logNorm z.1 := by simp only [logNormCoordinate, realFourSpaceToComplexPair_complexPairToRealFourSpace]; rfl
theorem logNormCoordinate_sndCLM (z : ComplexTwoSpace) : logNormCoordinate sndCLM (complexPairToRealFourSpace z) = logNorm z.2 := by simp only [logNormCoordinate, realFourSpaceToComplexPair_complexPairToRealFourSpace]; rfl

theorem analyticAt_of_isHolomorphicWithSignAt_one {Φ : ComplexTwoSpace → ComplexTwoSpace} {z : ComplexTwoSpace} (h : IsHolomorphicWithSignAt Φ 1 z) : AnalyticAt ℂ Φ z := by
  rcases h with ⟨-, ha, -⟩ | ⟨h, -⟩
  · exact ha
  · norm_num at h

theorem div_mul_sq_div_two_le_mul_sq {m n t a : ℝ} (hm : 1 ≤ m) (ht : 0 < t) (ha : 0 < a) :
    (n / (t * a)) ^ 2 / 2 ≤ m ^ 2 * (n ^ 2 / t ^ 2) / 2 / a ^ 2 := by
  have e : m ^ 2 * (n ^ 2 / t ^ 2) / 2 / a ^ 2 = m ^ 2 * ((n / (t * a)) ^ 2 / 2) := by
    field_simp
  rw [e]
  have : 1 ≤ m ^ 2 := by nlinarith
  nlinarith [sq_nonneg (n / (t * a))]

set_option maxHeartbeats 1600000 in
theorem overlapCorrection_bound_of_terminalDepth_le_depth (c : ConstantChoice) (hCor : CornerChartConditions c) (hLam : TubeDepthConditions c) (hDep : DepthFunctionConditions c) (hHh : ∀ u ∈ genericLocus, IsSmoothNear c.overlapCorrection u)
    (hs1 : 0 ≤ c.initialDepth) (D : TubeFace) (j : Fin 3) {Rc : ComplexTwoSpace → ℝ} (hRc0 : Rc 0 = 0) {δ C K : ℝ} (hC : 0 ≤ C)
    (hK : ∀ t, |deriv smoothStep t| ≤ K ∧ |deriv (deriv smoothStep) t| ≤ K) (hK0 : 0 ≤ K)
    (bD : ThirdOrderDerivBoundedOnBall (fun y => Rc (realFourSpaceToComplexPair y) - Rc (realFourSpaceToComplexPair (projSecondComplexCoord y))) δ C)
    (bE : ThirdOrderDerivBoundedOnBall (fun y => Rc (realFourSpaceToComplexPair y) - Rc (realFourSpaceToComplexPair (projFirstComplexCoord y))) δ C)
    (bS : ThirdOrderDerivBoundedOnBall (fun y => Rc (realFourSpaceToComplexPair y) - Rc (realFourSpaceToComplexPair (projFirstComplexCoord y)) - Rc (realFourSpaceToComplexPair (projSecondComplexCoord y))) δ C)
    (hId : ∀ z : ComplexTwoSpace, ‖z‖ < δ → CornerDensityDecompositionAt c.parameters D j Rc z) (hS2 : Real.exp (-c.depthBound / 2) < δ / 2)
    (hs3a : 2 * c.lengthOffset + 3 ≤ c.terminalDepth) (hs3b : 3072 * (4 * (2 * K + 1) * C + 16 * (2 * K + 1) ^ 2 * C) ≤ c.terminalDepth)
    (u : ComplexTwoSpace) (hu : u ∈ genericLocus) (h1 : c.terminalDepth ≤ c.depth D u) (h2 : c.depthBound < c.depth (neighborFace D j) u) (v : RealFourSpace) :
    |⟪complexSecondDeriv (c.overlapCorrection ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u) v, v⟫| ≤ c.lowerQuadraticForm u v / 2 := by
  obtain ⟨z, hz1, hz2, hco, hlD, hlE, cnd1, cnd2⟩ := exists_cornerChart_eq_of_terminalDepth_le_depth c hCor hLam hDep hs1 D j u hu h1 h2
  have hDep' := hDep
  obtain ⟨-, -, hA, -, -, hS2s, -, -, hs3S, -⟩ := hDep'
  obtain ⟨hc1, -, -, hneDj, -, -⟩ := hCor D j
  obtain ⟨-, -, hHol, -, -, -, -, -, -, -⟩ := hc1 z hz1 hz2 cnd1 cnd2
  obtain ⟨m1a, m1b⟩ := one_le_faceMultiplicity_and_le_two D
  obtain ⟨m2a, m2b⟩ := one_le_faceMultiplicity_and_le_two (neighborFace D j)
  set x := complexPairToRealFourSpace z with hx
  have hxz : realFourSpaceToComplexPair x = z := realFourSpaceToComplexPair_complexPairToRealFourSpace z
  have eD : c.depth D u = -faceMultiplicity D * logNormCoordinate fstCLM x := by rw [hlD, logNormCoordinate_fstCLM, neg_mul]
  have eE : c.depth (neighborFace D j) u = -neighborFaceMultiplicity D j * logNormCoordinate sndCLM x := by rw [hlE, logNormCoordinate_sndCLM, neg_mul]
  have z1p : 0 < ‖z.1‖ := norm_pos_iff.mpr hz1
  have z2p : 0 < ‖z.2‖ := norm_pos_iff.mpr hz2
  have n1 : ‖z.1‖ < δ / 2 := by
    have := (le_exp_neg_half_of_eq_neg_mul_log z1p m1a m1b (l := c.depth D u) (by rw [hlD, neg_mul]; rfl) (by linarith)).1
    have e : Real.exp (-c.depth D u / 2) ≤ Real.exp (-c.depthBound / 2) := Real.exp_le_exp.mpr (by linarith)
    linarith
  have n2 : ‖z.2‖ < δ / 2 := by
    have := (le_exp_neg_half_of_eq_neg_mul_log z2p m2a m2b (l := c.depth (neighborFace D j) u) (by rw [hlE, neg_mul]; rfl) (by linarith)).1
    have e : Real.exp (-c.depth (neighborFace D j) u / 2) ≤ Real.exp (-c.depthBound / 2) := Real.exp_le_exp.mpr (by linarith)
    linarith
  have hzn : ‖z‖ < δ := by rw [Prod.norm_def]; exact max_lt (by linarith) (by linarith)
  have hxb : x ∈ ball (0 : RealFourSpace) δ := by
    rw [mem_ball, dist_zero_right]
    have := norm_le_norm_fst_add_norm_snd x; rw [hxz] at this; linarith
  have evU := eventually_ne_zero_and_lt_neg_mul_logNorm hz1 hz2 cnd1 cnd2 hzn
  set Ht : RealFourSpace → ℝ := fun y => complexCoordCutoff fstCLM (faceMultiplicity D) c.terminalDepth y * (Rc (realFourSpaceToComplexPair y) - Rc (realFourSpaceToComplexPair (projSecondComplexCoord y))) +
    complexCoordCutoff sndCLM (neighborFaceMultiplicity D j) c.terminalDepth y * (Rc (realFourSpaceToComplexPair y) - Rc (realFourSpaceToComplexPair (projFirstComplexCoord y))) -
    complexCoordCutoff fstCLM (faceMultiplicity D) c.terminalDepth y * (complexCoordCutoff sndCLM (neighborFaceMultiplicity D j) c.terminalDepth y * (Rc (realFourSpaceToComplexPair y) - Rc (realFourSpaceToComplexPair (projFirstComplexCoord y)) - Rc (realFourSpaceToComplexPair (projSecondComplexCoord y)))) with hHt
  have evE : (c.overlapCorrection ∘ cornerChart c.parameters D j ∘ realFourSpaceToComplexPair) =ᶠ[𝓝 x] Ht := by
    filter_upwards [eventually_nhds_complexPairToRealFourSpace evU] with y hy
    obtain ⟨a1, a2, a3, a4, a5⟩ := hy
    simp only [Function.comp, hHt]
    rw [overlapCorrection_cornerChart_eq c hCor hDep hs1 D j hId (realFourSpaceToComplexPair y) a1 a2 a3 a4 a5, realFourSpaceToComplexPair_projFirstComplexCoord, complexPair_projSecondCoord]
    simp only [complexCoordCutoff, logNormCoordinate, neg_mul]
    rfl
  obtain ⟨-, t1, t2, -⟩ := (Fact.out : LogAbsDetFDerivPullbackProperties).complexSecondDeriv_pullbackPotential c.overlapCorrection (cornerChart c.parameters D j) 1 z hHol (by rw [hco]; exact hHh u hu)
  have hinv := ((Fact.out : LogAbsDetFDerivPullbackProperties).isSmoothNear_of_isSmoothLocalDiffeomorphAt _ z ((Fact.out : LogAbsDetFDerivPullbackProperties).isSmoothLocalDiffeomorphAt_of_isHolomorphicWithSignAt _ 1 z hHol).1).2.2
  obtain ⟨e, he⟩ := hinv
  set w := e.symm v with hw
  have hv : fderiv ℝ (realMapOfComplexPairMap (cornerChart c.parameters D j)) x w = v := by rw [← he, hw]; simp
  have hlev : ⟪complexSecondDeriv (c.overlapCorrection ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u) v, v⟫ = ⟪complexSecondDeriv Ht x w, w⟫ := by
    rw [← ((Fact.out : ComplexSecondDerivCalculus).complexSecondDeriv_congr_eventuallyEq evE).self_of_nhds, t2, t1, hco, adjointConj]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
    rw [hv]
  have hcomb := jet_estimate_product_cutoffs_two_coords (x := x) (by rw [hxz]; exact hz1) (by rw [hxz]; exact hz2) (m1 := faceMultiplicity D) (m2 := neighborFaceMultiplicity D j)
    (s3 := c.terminalDepth) (A := c.lengthOffset) hK hK0 m1a m1b m2a m2b hA hC bD bE bS
    (fun y _ h => by simp only [h, sub_self])
    (fun y _ h => by
      have : projFirstComplexCoord y = 0 := by rw [projFirstComplexCoord_eq_sub, h, sub_self]
      simp only [h, this, realFourSpaceToComplexPair_zero, hRc0]; ring)
    (fun y _ h => by simp only [h, sub_self]) hxb (by rw [← eD]; exact h1) (by rw [← eE]; linarith)
    hs3a hs3b w
  rw [hlev]
  refine le_trans hcomb ?_
  rw [← eD, ← eE, hxz]
  have han := analyticAt_of_isHolomorphicWithSignAt_one hHol
  have evD : ∀ᶠ z' in 𝓝 z, c.depth D (cornerChart c.parameters D j z') = -faceMultiplicity D * Real.log ‖fstCLM z'‖ := by
    filter_upwards [evU] with z' hz'
    obtain ⟨a1, a2, a3, a4, -⟩ := hz'
    rw [(hc1 z' a1 a2 a3 a4).2.2.2.2.2.2.1, neg_mul]; rfl
  have evEE : ∀ᶠ z' in 𝓝 z, c.depth (neighborFace D j) (cornerChart c.parameters D j z') = -neighborFaceMultiplicity D j * Real.log ‖sndCLM z'‖ := by
    filter_upwards [evU] with z' hz'
    obtain ⟨a1, a2, a3, a4, -⟩ := hz'
    rw [(hc1 z' a1 a2 a3 a4).2.2.2.2.2.2.2.1, neg_mul]; rfl
  have mD' := inner_complexSymmProduct_fderiv_of_eq_neg_mul_log_norm han (lam := c.depth D) (by rw [hco]; exact ((hLam D).1 u hu).1) fstCLM hz1 (faceMultiplicity D) evD w
  have mE' := inner_complexSymmProduct_fderiv_of_eq_neg_mul_log_norm han (lam := c.depth (neighborFace D j)) (by rw [hco]; exact ((hLam (neighborFace D j)).1 u hu).1) sndCLM hz2
    (neighborFaceMultiplicity D j) evEE w
  rw [hco, ← hx, hv] at mD' mE'
  have aD : 0 < c.lengthOffset + c.depth D u := by linarith
  have aE : 0 < c.lengthOffset + c.depth (neighborFace D j) u := by linarith
  have hF0 : 0 ≤ ⟪complexSecondDeriv (logSumSqTwoForms ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u) v, v⟫ := by
    have hp := ((Fact.out : FaceSymmetryProperties).isOpen_genericLocus_and_potentials_smooth.2 u hu).2.2.2
    by_cases hv0 : v = 0
    · rw [hv0]; simp
    · exact (hp.1.2 v hv0).le
  set f : TubeFace → ℝ := fun D' => ⟪complexSymmProduct (fderiv ℝ (c.depth D' ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u)) (fderiv ℝ (c.depth D' ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u)) v, v⟫ /
    (c.lengthOffset + c.depth D' u) ^ 2 with hf
  have fnn : ∀ D', 0 ≤ f D' := by
    intro D'
    apply div_nonneg _ (sq_nonneg _)
    rw [(Fact.out : ComplexSecondDerivCalculus).inner_complexSymmProduct_apply]
    apply div_nonneg _ (by norm_num)
    nlinarith [mul_self_nonneg (fderiv ℝ (c.depth D' ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u) v),
      mul_self_nonneg (fderiv ℝ (c.depth D' ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u) (complexStructure v))]
  have hsum : f D + f (neighborFace D j) ≤ ∑ D', f D' := by
    calc f D + f (neighborFace D j) = ∑ D' ∈ {D, neighborFace D j}, f D' := (Finset.sum_pair hneDj.symm).symm
      _ ≤ ∑ D', f D' := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => fnn i)
  have fD : (‖(realFourSpaceToComplexPair w).1‖ / (‖z.1‖ * (c.lengthOffset + c.depth D u))) ^ 2 / 2 ≤ f D := by
    rw [hf]; simp only; rw [mD']; exact div_mul_sq_div_two_le_mul_sq m1a z1p aD
  have fE : (‖(realFourSpaceToComplexPair w).2‖ / (‖z.2‖ * (c.lengthOffset + c.depth (neighborFace D j) u))) ^ 2 / 2 ≤ f (neighborFace D j) := by
    rw [hf]; simp only; rw [mE']; exact div_mul_sq_div_two_le_mul_sq m2a z2p aE
  have hQ : c.lowerQuadraticForm u v = 7 / 8 * ⟪complexSecondDeriv (logSumSqTwoForms ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u) v, v⟫ + ∑ D', f D' := rfl
  rw [hQ, weightedNorm]
  nlinarith [sq_nonneg (‖(realFourSpaceToComplexPair w).1‖ / (‖z.1‖ * (c.lengthOffset + c.depth D u)) -
    ‖(realFourSpaceToComplexPair w).2‖ / (‖z.2‖ * (c.lengthOffset + c.depth (neighborFace D j) u)))]
end

end MonopoleEquations.CornerOverlapCorrection
