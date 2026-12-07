import MonopoleEquations.NeckMetricEstimates.CuspBubblingData
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter
noncomputable section
namespace MonopoleEquations.CuspRegionPositivity
open MonopoleEquations MonopoleEquations.BubbleGluing

theorem coframe_comparisonForm_neckMetricMatrix_formulas (hLC : CoframeComplexSecondDerivCalculus) (hTh : CoframeSpec) (hPB : ProfileJetBounds) (K : BubblingData) (hN : K.NumericalHypotheses) (ζ : ℂ → ℂ) (b : ℂ → ℝ)
    (p : ℝ) (x : RealFourSpace) (hPt : (cuspBubblingData K ζ b).IsRegularPoint p 0 x) (hb : ∀ᶠ y in 𝓝 (realFourSpaceToComplexPair x).2, b y = -2 * (ζ y).re) (m : ℝ)
    (hm : m = (cuspBubblingData K ζ b).widthCutoff p x * deriv (fun b' => (cuspBubblingData K ζ b).widthOfDepth p b') ((cuspBubblingData K ζ b).baseDepth x)) :
    (m = 0 → (cuspBubblingData K ζ b).widthShiftedCoframe p 0 x = (cuspBubblingData K ζ b).coframe 0 x) ∧
    (∀ v, (cuspBubblingData K ζ b).comparisonForm p 0 x v = ((-v 0 + (1 - 2 * m) * v 2) ^ 2 + (v 1 - (1 - 2 * m) * v 3) ^ 2) / 2 /
      BubblingData.height x ^ 2 + Real.exp (selfInteractionTerm K.constants.lengthOffset K.fullWidth⁻¹ (b (realFourSpaceToComplexPair x).2)) * (v 2 ^ 2 + v 3 ^ 2)) ∧
    (∀ v, ⟪(cuspBubblingData K ζ b).neckMetricMatrix p 0 x v, v⟫ = ((cuspBubblingData K ζ b).widthAt p x ^ 2)⁻¹ * ((v 0 ^ 2 + v 1 ^ 2) / 2) +
      ((K.constants.lengthOffset + b (realFourSpaceToComplexPair x).2) ^ 2)⁻¹ * (2 * (v 2 ^ 2 + v 3 ^ 2))) := by
  obtain ⟨Φ, hprim, -, dA, -, dB⟩ := exists_isCoordinatePrimitive_coframeDeriv_height_baseDepth hLC hTh hPB K hN ζ b p x hPt hb
  have hηinv := (hTh (cuspBubblingData K ζ b) p 0 x hN hPt).2.1
  set T := (cuspBubblingData K ζ b).coframe 0 x with hTdef
  have hT : T.IsInvertible := hprim.2.2
  have dah : fderiv ℝ BubblingData.height x = negFirstAddThirdCoord ∘L T := by rw [← dA]; exact (comp_inverse_comp hT _).symm
  have dbe : fderiv ℝ (cuspBubblingData K ζ b).baseDepth x = negTwoThirdCoord ∘L T := by rw [← dB]; exact (comp_inverse_comp hT _).symm
  have hbe_sm : IsSmoothNear (cuspBubblingData K ζ b).baseDepth x := isSmoothNear_comp_snd_realFourSpaceToComplexPair hPt.2.1
  have hbe_d : DifferentiableAt ℝ (cuspBubblingData K ζ b).baseDepth x := hbe_sm.self_of_nhds.differentiableAt (by simp)
  have hah_d : DifferentiableAt ℝ (BubblingData.height : RealFourSpace → ℝ) x := (isSmoothNear_height x).self_of_nhds.differentiableAt (by simp)
  have hdM := (differentiableAt_widthOfDepth_and_continuousAt hPB (cuspBubblingData K ζ b) hN p x hPt.2.2.2 hbe_d.continuousAt).1
  have dMM : fderiv ℝ ((cuspBubblingData K ζ b).widthAt p) x =
      deriv (fun b' => (cuspBubblingData K ζ b).widthOfDepth p b') ((cuspBubblingData K ζ b).baseDepth x) • (negTwoThirdCoord ∘L T) := by
    rw [← dbe]; exact (hdM.hasDerivAt.comp_hasFDerivAt x hbe_d.hasFDerivAt).fderiv
  have dXX : fderiv ℝ (cuspBubblingData K ζ b).shiftedHeight x = negFirstAddThirdCoord ∘L T + (1 / 2 : ℝ) • (negTwoThirdCoord ∘L T) := by
    have e : (cuspBubblingData K ζ b).shiftedHeight = fun y => BubblingData.height y + (1 / 2 : ℝ) * (cuspBubblingData K ζ b).baseDepth y := by
      funext y; unfold BubblingData.shiftedHeight; ring
    rw [e, ← dah, ← dbe]
    exact (hah_d.hasFDerivAt.add (hbe_d.hasFDerivAt.const_mul (1 / 2 : ℝ))).fderiv
  have hη : (cuspBubblingData K ζ b).widthShiftedCoframe p 0 x = T + (m • (negTwoThirdCoord ∘L T)).smulRight firstBasisVector := by
    unfold BubblingData.widthShiftedCoframe; rw [ofComplexCoords_ofReal_comp_zero, dMM, smul_smul, ← hm]
  obtain ⟨fa, fb, fl⟩ := comp_inverse_of_eq_add_smulRight T _ hηinv m hη
  refine ⟨fun h0 => ?_, fun v => ?_, fun v => ?_⟩
  · rw [hη, h0]; ext w i; simp
  · unfold BubblingData.comparisonForm; rw [dah, fa, inner_complexSymmProduct_add_smul, norm_secondComplexCoord_sq]; rfl
  · simp only [BubblingData.neckMetricMatrix]
    rw [dMM, dXX, dbe, smul_smul, ← hm, fl, fb]
    simp only [add_apply, smul_apply, inner_add_left, real_inner_smul_left, inner_complexSymmProduct_firstCoordProj, inner_complexSymmProduct_negTwoThirdCoord]
    rfl

theorem complexSecondDerivMatrix_symm_comm_complexStructure_lower_bound (hLC : CoframeComplexSecondDerivCalculus) (hTh : CoframeSpec) (hPB : ProfileJetBounds) (K : BubblingData) (hN : K.NumericalHypotheses) (ζ : ℂ → ℂ) (b : ℂ → ℝ)
    (p : ℝ) (x : RealFourSpace) (hPt : (cuspBubblingData K ζ b).IsRegularPoint p 0 x) (hb : ∀ᶠ y in 𝓝 (realFourSpaceToComplexPair x).2, b y = -2 * (ζ y).re)
    (c0 : ℝ) (hq : ∀ s t : ℝ, c0 * (s ^ 2 / BubblingData.height x ^ 2 + t ^ 2 / (K.constants.lengthOffset + b (realFourSpaceToComplexPair x).2) ^ 2) ≤
      fderiv ℝ (fderiv ℝ fun q : ℝ × ℝ => (cuspBubblingData K ζ b).interpolatedPotential p q.1 q.2) (BubblingData.height x, b (realFourSpaceToComplexPair x).2) (s, t) (s, t)) :
    (∀ v w, ⟪(cuspBubblingData K ζ b).complexSecondDerivMatrix p 0 x v, w⟫ = ⟪v, (cuspBubblingData K ζ b).complexSecondDerivMatrix p 0 x w⟫) ∧
    (∀ v, (cuspBubblingData K ζ b).complexSecondDerivMatrix p 0 x (complexStructure v) = complexStructure ((cuspBubblingData K ζ b).complexSecondDerivMatrix p 0 x v)) ∧
    ∀ v, c0 / BubblingData.height x ^ 2 * (((-v 0 + v 2) ^ 2 + (v 1 - v 3) ^ 2) / 2) +
      c0 / (K.constants.lengthOffset + b (realFourSpaceToComplexPair x).2) ^ 2 * (2 * (v 2 ^ 2 + v 3 ^ 2)) ≤ ⟪(cuspBubblingData K ζ b).complexSecondDerivMatrix p 0 x v, v⟫ := by
  obtain ⟨Φ, hprim, lA, dA, lB, dB⟩ := exists_isCoordinatePrimitive_coframeDeriv_height_baseDepth hLC hTh hPB K hN ζ b p x hPt hb
  have hu := (hTh (cuspBubblingData K ζ b) p 0 x hN hPt).2.2.2.1
  have hh := hLC.selfAdjoint_and_comm_complexStructure hprim hu
  refine ⟨hh.1, hh.2, fun v => ?_⟩
  have hP := isSmoothNear_interpolatedPotential hPB (cuspBubblingData K ζ b) hN p _ _ hPt.2.2.2
  have hue : (cuspBubblingData K ζ b).potential p 0 = fun y => (fun q : ℝ × ℝ => (cuspBubblingData K ζ b).interpolatedPotential p q.1 q.2)
      (BubblingData.height y, (cuspBubblingData K ζ b).baseDepth y) := by
    funext y; simp only [BubblingData.potential, BubblingData.potentialPerturbation]
    show selfInteractionTerm K.constants.lengthOffset K.fullWidth⁻¹ (b (realFourSpaceToComplexPair y).2) + ((cuspBubblingData K ζ b).interpolatedPotential p (BubblingData.height y) (b (realFourSpaceToComplexPair y).2) -
      selfInteractionTerm K.constants.lengthOffset K.fullWidth⁻¹ (b (realFourSpaceToComplexPair y).2)) = (cuspBubblingData K ζ b).interpolatedPotential p (BubblingData.height y) (b (realFourSpaceToComplexPair y).2)
    ring
  have hc2 := hLC.comp_binary_eq (a := BubblingData.height) (b := (cuspBubblingData K ζ b).baseDepth)
    (P := fun q : ℝ × ℝ => (cuspBubblingData K ζ b).interpolatedPotential p q.1 q.2) hprim (isSmoothNear_height x) (isSmoothNear_comp_snd_realFourSpaceToComplexPair hPt.2.1) hP
  rw [lA, lB, dA, dB, smul_zero, smul_zero, zero_add, zero_add] at hc2
  have hHl : (cuspBubblingData K ζ b).complexSecondDerivMatrix p 0 x = coframeComplexSecondDeriv ((cuspBubblingData K ζ b).coframe 0) (fun y => (fun q : ℝ × ℝ => (cuspBubblingData K ζ b).interpolatedPotential p q.1 q.2)
      (BubblingData.height y, (cuspBubblingData K ζ b).baseDepth y)) x := by unfold BubblingData.complexSecondDerivMatrix; rw [hue]
  rw [hHl, hc2]
  have hquad := complexSymmProductProperties_holds.quadratic_form_le negFirstAddThirdCoord negTwoThirdCoord
    (fderiv ℝ (fderiv ℝ fun q : ℝ × ℝ => (cuspBubblingData K ζ b).interpolatedPotential p q.1 q.2) (BubblingData.height x, (cuspBubblingData K ζ b).baseDepth x) (1, 0) (1, 0))
    (fderiv ℝ (fderiv ℝ fun q : ℝ × ℝ => (cuspBubblingData K ζ b).interpolatedPotential p q.1 q.2) (BubblingData.height x, (cuspBubblingData K ζ b).baseDepth x) (1, 0) (0, 1))
    (fderiv ℝ (fderiv ℝ fun q : ℝ × ℝ => (cuspBubblingData K ζ b).interpolatedPotential p q.1 q.2) (BubblingData.height x, (cuspBubblingData K ζ b).baseDepth x) (0, 1) (0, 1))
    (c0 / BubblingData.height x ^ 2) (c0 / (K.constants.lengthOffset + b (realFourSpaceToComplexPair x).2) ^ 2)
    (fun s t => by
      have h1 : c0 * (s ^ 2 / BubblingData.height x ^ 2 + t ^ 2 / (K.constants.lengthOffset + b (realFourSpaceToComplexPair x).2) ^ 2) ≤
        fderiv ℝ (fderiv ℝ fun q : ℝ × ℝ => (cuspBubblingData K ζ b).interpolatedPotential p q.1 q.2) (BubblingData.height x, (cuspBubblingData K ζ b).baseDepth x)
          (s, t) (s, t) := hq s t
      rw [fderiv_fderiv_apply_diag_eq_quadratic hP.self_of_nhds s t] at h1
      have e : c0 / BubblingData.height x ^ 2 * s ^ 2 + c0 / (K.constants.lengthOffset + b (realFourSpaceToComplexPair x).2) ^ 2 * t ^ 2 =
        c0 * (s ^ 2 / BubblingData.height x ^ 2 + t ^ 2 / (K.constants.lengthOffset + b (realFourSpaceToComplexPair x).2) ^ 2) := by ring
      rw [e]; exact h1) v
  have e0' := inner_complexSymmProduct_add_smul 0 v
  simp only [zero_smul, add_zero, mul_zero, sub_zero, one_mul] at e0'
  rw [e0', inner_complexSymmProduct_negTwoThirdCoord] at hquad
  exact hquad
end MonopoleEquations.CuspRegionPositivity
