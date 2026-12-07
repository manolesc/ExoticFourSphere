import MonopoleEquations.ControlledCharts.FaceComplexSecondDerivEstimates
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.FaceOverlapCorrection
section
variable [Fact OrthogonalComplexStructureFacts] [Fact ComplexSecondDerivCalculus] [Fact HolomorphicMapCalculus]

theorem analyticAt_and_complexDerivDet_ne_zero_of_isHolomorphicWithSignAt {Φ : ComplexTwoSpace → ComplexTwoSpace} {q : ComplexTwoSpace} (h : IsHolomorphicWithSignAt Φ 1 q) : AnalyticAt ℂ Φ q ∧ complexDerivDet Φ q ≠ 0 := by
  rcases h with ⟨-, h1, h2⟩ | ⟨h, -⟩
  · exact ⟨h1, h2⟩
  · norm_num at h

theorem realMapOfComplexPairMap_apply (Φ : ComplexTwoSpace → ComplexTwoSpace) (y : RealFourSpace) : realMapOfComplexPairMap Φ y = complexPairToRealFourSpace (Φ (realFourSpaceToComplexPair y)) := rfl

theorem isSmoothNear_realMapOfComplexPairMap_and_surjective_fderiv {Φ : ComplexTwoSpace → ComplexTwoSpace} {y : RealFourSpace} (hΦ : AnalyticAt ℂ Φ (realFourSpaceToComplexPair y)) (hJ : complexDerivDet Φ (realFourSpaceToComplexPair y) ≠ 0) :
    IsSmoothNear (realMapOfComplexPairMap Φ) y ∧ (∀ᶠ y' in 𝓝 y, NormalizesComplexStructure (fderiv ℝ (realMapOfComplexPairMap Φ) y')) ∧
    (∀ v, fderiv ℝ (realMapOfComplexPairMap Φ) y (complexStructure v) = complexStructure (fderiv ℝ (realMapOfComplexPairMap Φ) y v)) ∧
    Function.Surjective (fderiv ℝ (realMapOfComplexPairMap Φ) y) := by
  obtain ⟨h1, h2, -, h4, -⟩ := (Fact.out : HolomorphicMapCalculus).smooth_complexLinear_realMap_of_analyticAt hΦ
  refine ⟨h1, ?_, h2.self_of_nhds, ?_⟩
  · filter_upwards [h2] with y' hy' using Or.inl hy'
  · have hd : (fderiv ℝ (realMapOfComplexPairMap Φ) y).det ≠ 0 := by rw [h4]; positivity
    let M := (fderiv ℝ (realMapOfComplexPairMap Φ) y).toContinuousLinearEquivOfDetNeZero hd
    intro w; refine ⟨M.symm w, ?_⟩
    have : (M : RealFourSpace →L[ℝ] RealFourSpace) = fderiv ℝ (realMapOfComplexPairMap Φ) y :=
      (fderiv ℝ (realMapOfComplexPairMap Φ) y).coe_toContinuousLinearEquivOfDetNeZero hd
    rw [← this]; exact M.apply_symm_apply w

theorem inner_complexSecondDeriv_comp_holomorphic {Φ : ComplexTwoSpace → ComplexTwoSpace} {y : RealFourSpace} (hΦ : AnalyticAt ℂ Φ (realFourSpaceToComplexPair y)) (hJ : complexDerivDet Φ (realFourSpaceToComplexPair y) ≠ 0)
    {f : ComplexTwoSpace → ℝ} (hf : IsSmoothNear (f ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (Φ (realFourSpaceToComplexPair y)))) (v w : RealFourSpace) :
    ⟪complexSecondDeriv (f ∘ Φ ∘ realFourSpaceToComplexPair) y v, w⟫ = ⟪complexSecondDeriv (f ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (Φ (realFourSpaceToComplexPair y))) (fderiv ℝ (realMapOfComplexPairMap Φ) y v),
      fderiv ℝ (realMapOfComplexPairMap Φ) y w⟫ := by
  obtain ⟨h1, h2, -, -⟩ := isSmoothNear_realMapOfComplexPairMap_and_surjective_fderiv hΦ hJ
  have e : f ∘ Φ ∘ realFourSpaceToComplexPair = (f ∘ realFourSpaceToComplexPair) ∘ realMapOfComplexPairMap Φ := by
    funext x; simp [realMapOfComplexPairMap_apply, realFourSpaceToComplexPair_complexPairToRealFourSpace]
  rw [e]; exact (Fact.out : ComplexSecondDerivCalculus).inner_complexSecondDeriv_comp_of_normalizes h1 hf h2 v w

theorem fderiv_comp_holomorphic {Φ : ComplexTwoSpace → ComplexTwoSpace} {y : RealFourSpace} (hΦ : AnalyticAt ℂ Φ (realFourSpaceToComplexPair y)) (hJ : complexDerivDet Φ (realFourSpaceToComplexPair y) ≠ 0)
    {f : ComplexTwoSpace → ℝ} (hf : DifferentiableAt ℝ (f ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (Φ (realFourSpaceToComplexPair y)))) :
    fderiv ℝ (f ∘ Φ ∘ realFourSpaceToComplexPair) y = fderiv ℝ (f ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (Φ (realFourSpaceToComplexPair y))) ∘L fderiv ℝ (realMapOfComplexPairMap Φ) y := by
  obtain ⟨h1, -, -, -⟩ := isSmoothNear_realMapOfComplexPairMap_and_surjective_fderiv hΦ hJ
  have e : f ∘ Φ ∘ realFourSpaceToComplexPair = (f ∘ realFourSpaceToComplexPair) ∘ realMapOfComplexPairMap Φ := by
    funext x; simp [realMapOfComplexPairMap_apply, realFourSpaceToComplexPair_complexPairToRealFourSpace]
  rw [e]
  exact fderiv_comp y hf (h1.self_of_nhds.differentiableAt (by simp))

theorem complexSecondDeriv_estimate_of_holomorphic_chart {Φ : ComplexTwoSpace → ComplexTwoSpace} {y : RealFourSpace} (hΦ : AnalyticAt ℂ Φ (realFourSpaceToComplexPair y)) (hJ : complexDerivDet Φ (realFourSpaceToComplexPair y) ≠ 0)
    {Hh uF lam : ComplexTwoSpace → ℝ} {H U Λ : RealFourSpace → ℝ} {M cp al : ℝ} (hM : 0 ≤ M) (hcp : 0 < cp) (hal : 0 < al)
    (sH : IsSmoothNear (Hh ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (Φ (realFourSpaceToComplexPair y)))) (sF : IsSmoothNear (uF ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (Φ (realFourSpaceToComplexPair y))))
    (dL : DifferentiableAt ℝ (lam ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (Φ (realFourSpaceToComplexPair y))))
    (eH : Hh ∘ Φ ∘ realFourSpaceToComplexPair =ᶠ[𝓝 y] H) (eU : complexSecondDeriv (uF ∘ Φ ∘ realFourSpaceToComplexPair) y = complexSecondDeriv U y)
    (eL : fderiv ℝ Λ y = fderiv ℝ (lam ∘ Φ ∘ realFourSpaceToComplexPair) y)
    (pos : ∀ v, cp * ‖v‖ ^ 2 ≤ ⟪complexSecondDeriv U y v, v⟫)
    (est : ∀ v, |⟪complexSecondDeriv H y v, v⟫| ≤ M * ((fderiv ℝ Λ y v ^ 2 + fderiv ℝ Λ y (complexStructure v) ^ 2) / 2 / al ^ 2 + ‖v‖ ^ 2))
    (v' : RealFourSpace) :
    0 ≤ ⟪complexSecondDeriv (uF ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (Φ (realFourSpaceToComplexPair y))) v', v'⟫ ∧
    |⟪complexSecondDeriv (Hh ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (Φ (realFourSpaceToComplexPair y))) v', v'⟫| ≤ M * (1 + cp⁻¹) *
      (⟪complexSecondDeriv (uF ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (Φ (realFourSpaceToComplexPair y))) v', v'⟫ + ⟪complexSymmProduct (fderiv ℝ (lam ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (Φ (realFourSpaceToComplexPair y))))
        (fderiv ℝ (lam ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (Φ (realFourSpaceToComplexPair y)))) v', v'⟫ / al ^ 2) := by
  obtain ⟨-, -, hJv, hsurj⟩ := isSmoothNear_realMapOfComplexPairMap_and_surjective_fderiv hΦ hJ
  obtain ⟨v, rfl⟩ := hsurj v'
  set A := fderiv ℝ (realMapOfComplexPairMap Φ) y
  have eF : ⟪complexSecondDeriv (uF ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (Φ (realFourSpaceToComplexPair y))) (A v), A v⟫ = ⟪complexSecondDeriv U y v, v⟫ := by
    rw [← inner_complexSecondDeriv_comp_holomorphic hΦ hJ sF, eU]
  have eHH : ⟪complexSecondDeriv (Hh ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (Φ (realFourSpaceToComplexPair y))) (A v), A v⟫ = ⟪complexSecondDeriv H y v, v⟫ := by
    rw [← inner_complexSecondDeriv_comp_holomorphic hΦ hJ sH, (Fact.out : ComplexSecondDerivCalculus).complexSecondDeriv_congr_eventuallyEq eH |>.self_of_nhds]
  have eM : ⟪complexSymmProduct (fderiv ℝ (lam ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (Φ (realFourSpaceToComplexPair y)))) (fderiv ℝ (lam ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (Φ (realFourSpaceToComplexPair y)))) (A v), A v⟫
      = (fderiv ℝ Λ y v ^ 2 + fderiv ℝ Λ y (complexStructure v) ^ 2) / 2 := by
    rw [(Fact.out : ComplexSecondDerivCalculus).inner_complexSymmProduct_apply, eL, fderiv_comp_holomorphic hΦ hJ dL]
    simp only [ContinuousLinearMap.comp_apply, ← hJv]
    ring
  rw [eF, eHH, eM]
  have p := pos v
  refine ⟨le_trans (by positivity) p, le_trans (est v) ?_⟩
  have hN : ‖v‖ ^ 2 ≤ cp⁻¹ * ⟪complexSecondDeriv U y v, v⟫ := by
    rw [← div_eq_inv_mul, le_div_iff₀ hcp]; linarith
  have hX : 0 ≤ (fderiv ℝ Λ y v ^ 2 + fderiv ℝ Λ y (complexStructure v) ^ 2) / 2 / al ^ 2 := by positivity
  have hU0 : 0 ≤ ⟪complexSecondDeriv U y v, v⟫ := le_trans (by positivity) p
  have hc0 : 0 ≤ cp⁻¹ := by positivity
  have : (fderiv ℝ Λ y v ^ 2 + fderiv ℝ Λ y (complexStructure v) ^ 2) / 2 / al ^ 2 + ‖v‖ ^ 2 ≤
      (1 + cp⁻¹) * (⟪complexSecondDeriv U y v, v⟫ + (fderiv ℝ Λ y v ^ 2 + fderiv ℝ Λ y (complexStructure v) ^ 2) / 2 / al ^ 2) := by
    nlinarith [mul_nonneg hc0 hX]
  calc M * ((fderiv ℝ Λ y v ^ 2 + fderiv ℝ Λ y (complexStructure v) ^ 2) / 2 / al ^ 2 + ‖v‖ ^ 2)
      ≤ M * ((1 + cp⁻¹) * (⟪complexSecondDeriv U y v, v⟫ + (fderiv ℝ Λ y v ^ 2 + fderiv ℝ Λ y (complexStructure v) ^ 2) / 2 / al ^ 2)) :=
        mul_le_mul_of_nonneg_left this hM
    _ = _ := by ring
end
end MonopoleEquations.FaceOverlapCorrection
