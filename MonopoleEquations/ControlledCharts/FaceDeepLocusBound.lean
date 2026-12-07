import MonopoleEquations.ControlledCharts.FaceChartDataExistence
open scoped ContDiff Topology Real RealInnerProductSpace Manifold
open Set Metric Filter FourManifoldQuotient MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.FaceOverlapCorrection
section
variable [Fact OrthogonalComplexStructureFacts] [Fact ComplexSecondDerivCalculus] [Fact HolomorphicMapCalculus]

theorem inner_complexSymmProduct_self_nonneg (α : RealFourSpace →L[ℝ] ℝ) (v : RealFourSpace) : 0 ≤ ⟪complexSymmProduct α α v, v⟫ := by
  rw [(Fact.out : ComplexSecondDerivCalculus).inner_complexSymmProduct_apply]
  have := mul_self_nonneg (α v); have := mul_self_nonneg (α (complexStructure v)); linarith

theorem le_exp_mul_exp_neg_half_of_depth_eq {s lam gy m C : ℝ} (hs : 0 < s) (hm : 1 ≤ m) (hm2 : m ≤ 2) (hl : 0 ≤ lam) (hC : 0 ≤ C)
    (hg : |gy| ≤ C) (e : lam = -m * Real.log s + gy) : s ≤ Real.exp C * Real.exp (-(lam / 2)) := by
  rw [← Real.exp_add]
  have hls : Real.log s = (gy - lam) / m := by field_simp; linarith
  rw [← Real.exp_log hs, hls]
  apply Real.exp_le_exp.2
  have h1 : gy / m ≤ C := by
    rw [div_le_iff₀ (by linarith)]; nlinarith [le_abs_self gy]
  have h2 : lam / 2 ≤ lam / m := div_le_div_of_nonneg_left hl (by linarith) hm2
  have : (gy - lam) / m = gy / m - lam / m := by ring
  linarith

end

section
variable [Fact OrthogonalComplexStructureFacts] [Fact ComplexSecondDerivCalculus] [Fact HolomorphicMapCalculus]

theorem abs_inner_complexSecondDeriv_overlapCorrection_le_of_mem_deepLocus {D : TubeFace} {w0 : ℂ} {Ps : ComplexTwoSpace → ComplexTwoSpace} {ρ g U : RealFourSpace → ℝ} {δ η C cp K : ℝ} {c : ConstantChoice}
    (hcd : FaceChartData c.parameters D c.initialDepth w0 Ps ρ g U δ η C cp) (hK0 : 0 ≤ K)
    (hK : ∀ x, |deriv smoothStep x| ≤ K ∧ |deriv (deriv smoothStep) x| ≤ K) (hA : 1 ≤ c.lengthOffset)
    (hext : ∀ p ∈ tubeDomain c.parameters D, extendByZero c.parameters D (tubeLogDensityRatio c.parameters D) (tubeChart c.parameters D p) = tubeLogDensityRatio c.parameters D p)
    (hlamT : ∀ p ∈ c.deepLocus D, c.depth D (tubeChart c.parameters D p) = tubeLogWeight c.initialDepth D p) (hDeep : IsOpen (c.deepLocus D))
    {p : ComplexTwoSpace} (hp : p ∈ c.deepLocus D) (hp1 : ‖p.1‖ < η) (hp2 : ‖p.2 - w0‖ < η)
    (hHloc : c.overlapCorrection =ᶠ[𝓝 (tubeChart c.parameters D p)] fun u => c.depthCutoff D u * extendByZero c.parameters D (tubeLogDensityRatio c.parameters D) u)
    (sH : IsSmoothNear (c.overlapCorrection ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (tubeChart c.parameters D p))) (sF : IsSmoothNear (logSumSqTwoForms ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (tubeChart c.parameters D p)))
    (dL : DifferentiableAt ℝ (c.depth D ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (tubeChart c.parameters D p))) (hl0 : 0 ≤ c.depth D (tubeChart c.parameters D p))
    (v : RealFourSpace) :
    0 ≤ ⟪complexSecondDeriv (logSumSqTwoForms ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (tubeChart c.parameters D p)) v, v⟫ ∧ |⟪complexSecondDeriv (c.overlapCorrection ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (tubeChart c.parameters D p)) v, v⟫| ≤
      (20 * (1 + K) * (1 + C) ^ 2 * Real.exp C * (1 + cp⁻¹)) * Real.exp (-(c.depth D (tubeChart c.parameters D p) / 2)) *
        (c.lengthOffset + c.depth D (tubeChart c.parameters D p)) ^ 2 * (⟪complexSecondDeriv (logSumSqTwoForms ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (tubeChart c.parameters D p)) v, v⟫ +
          ⟪complexSymmProduct (fderiv ℝ (c.depth D ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (tubeChart c.parameters D p))) (fderiv ℝ (c.depth D ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (tubeChart c.parameters D p)))
            v, v⟫ / (c.lengthOffset + c.depth D (tubeChart c.parameters D p)) ^ 2) := by
  obtain ⟨hy, hPs, hq1⟩ := hcd.tubeCoordChange_mem_ball p hp1 hp2 hp.1
  set y := complexPairToRealFourSpace (tubeCoordChange c.parameters D p) with hyd
  have hty : realFourSpaceToComplexPair y = tubeCoordChange c.parameters D p := realFourSpaceToComplexPair_complexPairToRealFourSpace _
  rw [← hty] at hPs hq1
  obtain ⟨hhol, htub, hdom, hRT, hlevU, hraw⟩ := hcd.faceChart_compat_of_fst_ne_zero y hy hq1
  rw [hPs] at htub hdom hRT hraw
  obtain ⟨han, hJ⟩ := analyticAt_and_complexDerivDet_ne_zero_of_isHolomorphicWithSignAt hhol
  have hlamv : c.depth D (tubeChart c.parameters D p) = -faceMultiplicity D * logNorm (realFourSpaceToComplexPair y).1 + g y := by rw [hlamT p hp, hraw]
  rw [htub] at sH sF dL hl0 hHloc hlamv ⊢
  have hys : (realFourSpaceToComplexPair (complexPairToRealFourSpace ((0, w0) : ComplexTwoSpace))).1 = 0 := by rw [realFourSpaceToComplexPair_complexPairToRealFourSpace]
  have N1 : ∀ᶠ x in 𝓝 y, x ∈ ball (complexPairToRealFourSpace ((0, w0) : ComplexTwoSpace)) δ := isOpen_ball.mem_nhds hy
  have N2 : ∀ᶠ x in 𝓝 y, (realFourSpaceToComplexPair x).1 ≠ 0 :=
    (continuous_fst.comp continuous_realFourSpaceToComplexPair).continuousAt.eventually_ne hq1
  have N3 : ∀ᶠ x in 𝓝 y, Ps (realFourSpaceToComplexPair x) ∈ c.deepLocus D :=
    (hcd.continuousAt_comp y hy).preimage_mem_nhds (hDeep.mem_nhds (by simpa [hPs] using hp))
  have N4 : ∀ᶠ x in 𝓝 y, c.overlapCorrection (faceChart D (realFourSpaceToComplexPair x)) = c.depthCutoff D (faceChart D (realFourSpaceToComplexPair x)) * extendByZero c.parameters D (tubeLogDensityRatio c.parameters D) (faceChart D (realFourSpaceToComplexPair x)) := by
    have hc : ContinuousAt (fun x => faceChart D (realFourSpaceToComplexPair x)) y :=
      han.continuousAt.comp continuous_realFourSpaceToComplexPair.continuousAt
    exact hc.eventually hHloc
  have eH : c.overlapCorrection ∘ faceChart D ∘ realFourSpaceToComplexPair =ᶠ[𝓝 y] fun x => smoothStep (shiftedFacePotential (faceMultiplicity D) c.terminalDepth g x) * ρ x := by
    filter_upwards [N1, N2, N3, N4] with x h1 h2 h3 h4
    obtain ⟨-, htub', hdom', hRT', -, hraw'⟩ := hcd.faceChart_compat_of_fst_ne_zero x h1 h2
    show c.overlapCorrection (faceChart D (realFourSpaceToComplexPair x)) = _
    rw [h4, ← htub', hext _ hdom', hRT']
    congr 1
    show smoothStep (c.depth D (tubeChart c.parameters D (Ps (realFourSpaceToComplexPair x))) - c.terminalDepth) = _
    rw [hlamT _ h3, hraw']; rfl
  have eL : fderiv ℝ (shiftedFacePotential (faceMultiplicity D) c.terminalDepth g) y = fderiv ℝ (c.depth D ∘ faceChart D ∘ realFourSpaceToComplexPair) y := by
    have : c.depth D ∘ faceChart D ∘ realFourSpaceToComplexPair =ᶠ[𝓝 y] fun x => shiftedFacePotential (faceMultiplicity D) c.terminalDepth g x + c.terminalDepth := by
      filter_upwards [N1, N2, N3] with x h1 h2 h3
      obtain ⟨-, htub', -, -, -, hraw'⟩ := hcd.faceChart_compat_of_fst_ne_zero x h1 h2
      show c.depth D (faceChart D (realFourSpaceToComplexPair x)) = _
      rw [← htub', hlamT _ h3, hraw']; simp only [shiftedFacePotential, logNormFst, logNorm]; ring
    rw [this.fderiv_eq, fderiv_add_const]
  set al := c.lengthOffset + c.depth D (faceChart D (realFourSpaceToComplexPair y)) with hald
  have hal : 1 ≤ al := by rw [hald]; linarith
  have hal0 : 0 < al := by linarith
  have hρs : IsSmoothNear ρ y := by filter_upwards [N1] with x hx using hcd.contDiffAt_densityRatio x hx
  have hgs : IsSmoothNear g y := by filter_upwards [N1] with x hx using hcd.contDiffAt_remainder x hx
  have hs1 : ‖(realFourSpaceToComplexPair y).1‖ ≤ 1 := le_trans (norm_fst_realFourSpaceToComplexPair_lt_of_mem_ball hys hy).le hcd.radius_le_one
  obtain ⟨b0, b1, b2⟩ := deriv_bounds_of_eq_zero_on_fst_eq_zero hys (fun x hx => (hcd.contDiffAt_densityRatio x hx).contDiffWithinAt) hcd.densityRatio_eq_zero_of_fst_eq_zero
    (fun x hx => (hcd.norm_fderiv_densityRatio_le x hx).1) (fun x hx => (hcd.norm_fderiv_densityRatio_le x hx).2.1) (fun x hx => (hcd.norm_fderiv_densityRatio_le x hx).2.2) hy
  have hC := hcd.bound_nonneg
  set B := 20 * (1 + K) * (1 + C) ^ 2 with hB
  have hB0 : 0 ≤ B := by positivity
  have est : ∀ w, |⟪complexSecondDeriv (fun x => smoothStep (shiftedFacePotential (faceMultiplicity D) c.terminalDepth g x) * ρ x) y w, w⟫| ≤
      (B * (‖(realFourSpaceToComplexPair y).1‖ * al ^ 2)) * ((fderiv ℝ (shiftedFacePotential (faceMultiplicity D) c.terminalDepth g) y w ^ 2 +
        fderiv ℝ (shiftedFacePotential (faceMultiplicity D) c.terminalDepth g) y (complexStructure w) ^ 2) / 2 / al ^ 2 + ‖w‖ ^ 2) := fun w =>
    (abs_inner_complexSecondDeriv_smoothStep_mul_le (one_le_faceMultiplicity_and_le_two D).1 hq1 hs1 hρs hgs hK0 hK hC b0 b1 (hcd.norm_fderiv_densityRatio_le y hy).1 b2 (hcd.norm_fderiv_densityRatio_le y hy).2.1
      (hcd.norm_fderiv_remainder_le y hy).2.1 (hcd.norm_fderiv_remainder_le y hy).2.2 hal w).trans_eq (by ring)
  obtain ⟨h0, h1⟩ := complexSecondDeriv_estimate_of_holomorphic_chart han hJ (M := B * (‖(realFourSpaceToComplexPair y).1‖ * al ^ 2)) (by positivity) hcd.coercivity_pos hal0 sH sF dL
    eH hlevU eL (hcd.inner_complexSecondDeriv_ge y hy) est v
  refine ⟨h0, h1.trans ?_⟩
  have hsb : ‖(realFourSpaceToComplexPair y).1‖ ≤ Real.exp C * Real.exp (-(c.depth D (faceChart D (realFourSpaceToComplexPair y)) / 2)) :=
    le_exp_mul_exp_neg_half_of_depth_eq (norm_pos_iff.2 hq1) (one_le_faceMultiplicity_and_le_two D).1 (one_le_faceMultiplicity_and_le_two D).2 hl0 hC (hcd.norm_fderiv_remainder_le y hy).1 (by rw [hlamv]; rfl)
  have hW : 0 ≤ ⟪complexSecondDeriv (logSumSqTwoForms ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (faceChart D (realFourSpaceToComplexPair y))) v, v⟫ + ⟪complexSymmProduct (fderiv ℝ (c.depth D ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (faceChart D (realFourSpaceToComplexPair y))))
      (fderiv ℝ (c.depth D ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (faceChart D (realFourSpaceToComplexPair y)))) v, v⟫ / al ^ 2 := by
    have := inner_complexSymmProduct_self_nonneg (fderiv ℝ (c.depth D ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (faceChart D (realFourSpaceToComplexPair y)))) v
    positivity
  have hcp1 : 0 ≤ 1 + cp⁻¹ := by have := hcd.coercivity_pos; positivity
  have : B * (‖(realFourSpaceToComplexPair y).1‖ * al ^ 2) * (1 + cp⁻¹) ≤
      B * Real.exp C * (1 + cp⁻¹) * Real.exp (-(c.depth D (faceChart D (realFourSpaceToComplexPair y)) / 2)) * al ^ 2 := by
    have := mul_le_mul_of_nonneg_left hsb (by positivity : 0 ≤ B * al ^ 2 * (1 + cp⁻¹))
    linear_combination this
  exact mul_le_mul_of_nonneg_right this hW
end
end MonopoleEquations.FaceOverlapCorrection
