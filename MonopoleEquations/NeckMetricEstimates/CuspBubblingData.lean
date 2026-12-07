import MonopoleEquations.NeckMetricEstimates.CuspQuadraticComparison
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter
noncomputable section
namespace MonopoleEquations.CuspRegionPositivity
open MonopoleEquations MonopoleEquations.BubbleGluing

abbrev cuspBubblingData (K : BubblingData) (ζ : ℂ → ℂ) (b : ℂ → ℝ) : BubblingData := K.withBaseData (cuspBaseData K ζ b) b

theorem isSmoothNear_height (x : RealFourSpace) : IsSmoothNear (BubblingData.height : RealFourSpace → ℝ) x := by
  have : (BubblingData.height : RealFourSpace → ℝ) = fun y => -(piLpProj ℝ (0 : Fin 4) y) := rfl
  rw [this]; exact isSmoothNear_of_contDiff (piLpProj ℝ (0 : Fin 4)).contDiff.neg x

theorem isSmoothNear_comp_snd_realFourSpaceToComplexPair {b : ℂ → ℝ} {x : RealFourSpace} (hb : IsSmoothNear b (realFourSpaceToComplexPair x).2) : IsSmoothNear (fun y : RealFourSpace => b (realFourSpaceToComplexPair y).2) x := by
  have e : (fun y : RealFourSpace => (realFourSpaceToComplexPair y).2) = secondComplexCoord := funext realFourSpaceToComplexPair_snd
  exact isSmoothNear_comp (g := b) (f := fun y : RealFourSpace => (realFourSpaceToComplexPair y).2) hb (by rw [e]; exact isSmoothNear_of_contDiff secondComplexCoord.contDiff x)

theorem fullWidth_inv_pos_and_mul_le_half (K : BubblingData) (hN : K.NumericalHypotheses) (l : ℝ) (h0 : 0 ≤ l) (h1 : l ≤ K.gluing.depth / 2) :
    0 < K.fullWidth⁻¹ ∧ K.fullWidth⁻¹ * (K.constants.lengthOffset + l) ≤ 1 / 2 ∧ K.fullWidth⁻¹ * K.constants.lengthOffset ≤ 1 / 2 := by
  have hA := hN.1
  have hL := (depth_bounds_of_numericalHypotheses K hN).2.1
  have hML : 0 < K.fullWidth := by have := two_mul_depth_add_two_le_fullWidth K hN; linarith
  have e : K.fullWidth = 2 * K.gluing.depth + 2 * K.constants.lengthOffset := rfl
  refine ⟨by positivity, ?_, ?_⟩
  · rw [inv_mul_le_iff₀ hML]; linarith
  · rw [inv_mul_le_iff₀ hML]; linarith

theorem isSmoothNear_interpolatedPotential (hPB : ProfileJetBounds) (K : BubblingData) (hN : K.NumericalHypotheses) (p a l : ℝ) (hRg : K.IsAdmissibleHeightDepth p a l) :
    IsSmoothNear (fun q : ℝ × ℝ => K.interpolatedPotential p q.1 q.2) (a, l) := by
  have hA := hN.1
  obtain ⟨t0, t1, -⟩ := fullWidth_inv_pos_and_mul_le_half K hN l hRg.2.1 hRg.2.2.1
  have h1 : IsSmoothNear (fun q : ℝ × ℝ => K.potentialPerturbation p q) (a, l) :=
    isSmoothNear_comp (g := fun z : ℝ × ℝ × ℝ => K.potentialPerturbation z.1 z.2) (f := fun q : ℝ × ℝ => (p, q))
      (hPB.1 K hN p a l hRg).1 (isSmoothNear_of_contDiff (contDiff_const.prodMk contDiff_id) _)
  have h2 : IsSmoothNear (fun q : ℝ × ℝ => selfInteractionTerm K.constants.lengthOffset K.fullWidth⁻¹ q.2) (a, l) :=
    isSmoothNear_comp (g := selfInteractionTerm K.constants.lengthOffset K.fullWidth⁻¹) (f := Prod.snd)
      (isSmoothNear_selfInteractionTerm _ _ _ (by linarith) t0 (by have := hRg.2.1; linarith) (by linarith)) (isSmoothNear_of_contDiff contDiff_snd _)
  have e : (fun q : ℝ × ℝ => K.interpolatedPotential p q.1 q.2) = fun q => K.potentialPerturbation p q + selfInteractionTerm K.constants.lengthOffset K.fullWidth⁻¹ q.2 := by
    funext q; simp [BubblingData.potentialPerturbation]
  rw [e]
  filter_upwards [h1, h2] with q a1 a2
  exact a1.add a2

theorem differentiableAt_widthOfDepth_and_continuousAt (hPB : ProfileJetBounds) (K : BubblingData) (hN : K.NumericalHypotheses) (p : ℝ) (x : RealFourSpace) (hRg : K.IsAdmissibleHeightDepth p (BubblingData.height x) (K.baseDepth x))
    (hcb : ContinuousAt K.baseDepth x) : DifferentiableAt ℝ (fun b' => K.widthOfDepth p b') (K.baseDepth x) ∧
    ContinuousAt (fun q : ℝ × RealFourSpace => K.widthOfDepth q.1 (K.baseDepth q.2)) (p, x) := by
  have hsmM := ((hPB.1 K hN p _ _ hRg).2.1).self_of_nhds
  refine ⟨(hsmM.differentiableAt (by simp)).comp (K.baseDepth x)
    (differentiableAt_const p |>.prodMk differentiableAt_id), ?_⟩
  have hb2 : ContinuousAt (fun q : ℝ × RealFourSpace => K.baseDepth q.2) (p, x) :=
    ContinuousAt.comp (g := K.baseDepth) (f := Prod.snd) (x := (p, x)) hcb continuousAt_snd
  exact ContinuousAt.comp (g := fun z : ℝ × ℝ => K.widthOfDepth z.1 z.2) (f := fun q : ℝ × RealFourSpace => (q.1, K.baseDepth q.2))
    (x := (p, x)) hsmM.continuousAt (continuousAt_fst.prodMk hb2)

theorem exists_isCoordinatePrimitive_coframeDeriv_height_baseDepth (hLC : CoframeComplexSecondDerivCalculus) (hTh : CoframeSpec) (hPB : ProfileJetBounds) (K : BubblingData) (hN : K.NumericalHypotheses) (ζ : ℂ → ℂ) (b : ℂ → ℝ)
    (p : ℝ) (x : RealFourSpace) (hPt : (cuspBubblingData K ζ b).IsRegularPoint p 0 x) (hb : ∀ᶠ y in 𝓝 (realFourSpaceToComplexPair x).2, b y = -2 * (ζ y).re) :
    ∃ Φ, IsCoordinatePrimitive ((cuspBubblingData K ζ b).coframe 0) Φ x ∧ coframeComplexSecondDeriv ((cuspBubblingData K ζ b).coframe 0) BubblingData.height x = 0 ∧
      coframeDeriv ((cuspBubblingData K ζ b).coframe 0) BubblingData.height x = negFirstAddThirdCoord ∧ coframeComplexSecondDeriv ((cuspBubblingData K ζ b).coframe 0) (cuspBubblingData K ζ b).baseDepth x = 0 ∧
      coframeDeriv ((cuspBubblingData K ζ b).coframe 0) (cuspBubblingData K ζ b).baseDepth x = negTwoThirdCoord := by
  obtain ⟨⟨ph, hph, hαph, hprim⟩, -⟩ := hTh (cuspBubblingData K ζ b) p 0 x hN hPt
  have hre := eventually_re_eq_re_add_const (ζ := ζ) (b := b) hph hPt.1.1 hαph hb
  exact ⟨_, hprim, coframeDeriv_height_baseDepth_of_isCoordinatePrimitive (ζ := ζ) (b := b) hLC hprim hre hb⟩
end MonopoleEquations.CuspRegionPositivity
