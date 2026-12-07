import MonopoleEquations.NeckMetricEstimates.CuspNeckCutoffEstimates
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter
noncomputable section
namespace MonopoleEquations.CuspRegionPositivity
open MonopoleEquations MonopoleEquations.BubbleGluing

theorem isSmoothNear_comp {A B C : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
    [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C] {g : B → C} {f : A → B} {x : A}
    (hg : IsSmoothNear g (f x)) (hf : IsSmoothNear f x) : IsSmoothNear (fun y => g (f y)) x := by
  have hc : ContinuousAt f x := hf.self_of_nhds.continuousAt
  filter_upwards [hc.eventually hg, hf] with y h1 h2
  exact h1.comp y h2

theorem isSmoothNear_of_contDiff {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
    [NormedSpace ℝ B] {f : A → B} (hf : ContDiff ℝ ∞ f) (x : A) : IsSmoothNear f x :=
  Filter.Eventually.of_forall fun _ => hf.contDiffAt

theorem eventually_re_eq_re_add_const {ph ζ : ℂ → ℂ} {b : ℂ → ℝ} {z : ℂ} (hph : IsSmoothNear ph z) (hζ : IsSmoothNear ζ z)
    (hα : ∀ᶠ y in 𝓝 z, fderiv ℝ (fun y => ((-(b y) / 2 : ℝ) : ℂ)) y = fderiv ℝ ph y)
    (hb : ∀ᶠ y in 𝓝 z, b y = -2 * (ζ y).re) :
    ∀ᶠ w in 𝓝 z, (ph w).re = (ζ w).re + ((ph z).re - (ζ z).re) := by
  obtain ⟨U, hU, hUo, hzU⟩ := _root_.eventually_nhds_iff.mp (hph.and (hζ.and (hα.and hb)))
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hUo z hzU
  set g : ℂ → ℝ := fun w => (ph w).re - (ζ w).re with hg
  have hd : ∀ w ∈ U, HasFDerivAt g (0 : ℂ →L[ℝ] ℝ) w := by
    intro w hw
    obtain ⟨h1, h2, h3, h4⟩ := hU w hw
    have d1 := (h1.differentiableAt (by simp)).hasFDerivAt
    have d2 := (h2.differentiableAt (by simp)).hasFDerivAt
    have e : (fun y => ((-(b y) / 2 : ℝ) : ℂ)) =ᶠ[𝓝 w] fun y => (((ζ y).re : ℝ) : ℂ) := by
      filter_upwards [hUo.mem_nhds hw] with y hy
      have : -(b y) / 2 = (ζ y).re := by rw [(hU y hy).2.2.2]; ring
      rw [this]
    have d3 : HasFDerivAt (fun y => (((ζ y).re : ℝ) : ℂ))
        ((Complex.ofRealCLM ∘L Complex.reCLM) ∘L fderiv ℝ ζ w) w :=
      (Complex.ofRealCLM ∘L Complex.reCLM).hasFDerivAt.comp w d2
    have e2 : fderiv ℝ ph w = (Complex.ofRealCLM ∘L Complex.reCLM) ∘L fderiv ℝ ζ w := by
      rw [← h3, e.fderiv_eq, d3.fderiv]
    have d4 : HasFDerivAt g (Complex.reCLM ∘L fderiv ℝ ph w - Complex.reCLM ∘L fderiv ℝ ζ w) w :=
      (Complex.reCLM.hasFDerivAt.comp w d1).sub (Complex.reCLM.hasFDerivAt.comp w d2)
    have e3 : Complex.reCLM ∘L fderiv ℝ ph w - Complex.reCLM ∘L fderiv ℝ ζ w = 0 := by
      rw [e2]; ext v; simp
    rwa [e3] at d4
  have hconst : ∀ w ∈ ball z r, g w = g z := fun w hw =>
    isOpen_ball.is_const_of_fderiv_eq_zero (𝕜 := ℝ) (convex_ball z r).isPreconnected
      (fun y hy => (hd y (hball hy)).differentiableAt.differentiableWithinAt)
      (fun y hy => (hd y (hball hy)).fderiv) hw (mem_ball_self hr)
  filter_upwards [ball_mem_nhds z hr] with w hw
  have := hconst w hw
  simp only [hg] at this
  linarith

theorem tendsto_realFourSpaceToComplexPair_snd (x : RealFourSpace) : Tendsto (fun y : RealFourSpace => (realFourSpaceToComplexPair y).2) (𝓝 x) (𝓝 (realFourSpaceToComplexPair x).2) := by
  have : (fun y : RealFourSpace => (realFourSpaceToComplexPair y).2) = secondComplexCoord := funext realFourSpaceToComplexPair_snd
  rw [this, realFourSpaceToComplexPair_snd]; exact secondComplexCoord.continuous.tendsto x

theorem fderiv_const_add_continuousLinearMap (c : ℝ) (L : RealFourSpace →L[ℝ] ℝ) (w : RealFourSpace) : fderiv ℝ (fun y => c + L y) w = L := by
  rw [fderiv_const_add]; exact L.fderiv

theorem coframeDeriv_height_baseDepth_of_isCoordinatePrimitive (hLC : CoframeComplexSecondDerivCalculus) {θ : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)} {ph ζ : ℂ → ℂ} {b : ℂ → ℝ} {x : RealFourSpace} {cst : ℝ}
    (hprim : IsCoordinatePrimitive θ (fun y => complexPairToRealFourSpace ((realFourSpaceToComplexPair y).1 + ph (realFourSpaceToComplexPair y).2, ζ (realFourSpaceToComplexPair y).2)) x)
    (hre : ∀ᶠ w in 𝓝 (realFourSpaceToComplexPair x).2, (ph w).re = (ζ w).re + cst)
    (hb : ∀ᶠ w in 𝓝 (realFourSpaceToComplexPair x).2, b w = -2 * (ζ w).re) :
    coframeComplexSecondDeriv θ BubblingData.height x = 0 ∧ coframeDeriv θ BubblingData.height x = negFirstAddThirdCoord ∧ coframeComplexSecondDeriv θ (fun y => b (realFourSpaceToComplexPair y).2) x = 0 ∧
      coframeDeriv θ (fun y => b (realFourSpaceToComplexPair y).2) x = negTwoThirdCoord := by
  have ha : (BubblingData.height : RealFourSpace → ℝ) =ᶠ[𝓝 x] (fun w => cst + negFirstAddThirdCoord w) ∘
      (fun y => complexPairToRealFourSpace ((realFourSpaceToComplexPair y).1 + ph (realFourSpaceToComplexPair y).2, ζ (realFourSpaceToComplexPair y).2)) := by
    filter_upwards [(tendsto_realFourSpaceToComplexPair_snd x).eventually hre] with y hy
    simp only [Function.comp, negFirstAddThirdCoord_apply, complexPairToRealFourSpace_apply_zero, complexPairToRealFourSpace_apply_two, BubblingData.height, Complex.add_re]
    rw [hy]; simp only [realFourSpaceToComplexPair]; ring
  have hbb : (fun y => b (realFourSpaceToComplexPair y).2) =ᶠ[𝓝 x] (fun w => (0 : ℝ) + negTwoThirdCoord w) ∘
      (fun y => complexPairToRealFourSpace ((realFourSpaceToComplexPair y).1 + ph (realFourSpaceToComplexPair y).2, ζ (realFourSpaceToComplexPair y).2)) := by
    filter_upwards [(tendsto_realFourSpaceToComplexPair_snd x).eventually hb] with y hy
    simp only [Function.comp, negTwoThirdCoord_apply, complexPairToRealFourSpace_apply_two]
    rw [hy]; ring
  have h1 := (hLC.eq_complexSecondDeriv_of_eventuallyEq_comp hprim (isSmoothNear_of_contDiff (contDiff_const.add negFirstAddThirdCoord.contDiff) _) ha).1.self_of_nhds
  have h2 := (hLC.eq_complexSecondDeriv_of_eventuallyEq_comp hprim (isSmoothNear_of_contDiff (contDiff_const.add negTwoThirdCoord.contDiff) _) hbb).1.self_of_nhds
  rw [complexSecondDerivCalculus_holds.complexSecondDeriv_const_add_linear, fderiv_const_add_continuousLinearMap] at h1 h2
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩

theorem comp_inverse_of_eq_add_smulRight (T η : RealFourSpace →L[ℝ] RealFourSpace) (hη : η.IsInvertible) (m : ℝ)
    (hηeq : η = T + (m • (negTwoThirdCoord ∘L T)).smulRight firstBasisVector) :
    (negFirstAddThirdCoord ∘L T) ∘L η.inverse = negFirstAddThirdCoord + m • negTwoThirdCoord ∧ (negTwoThirdCoord ∘L T) ∘L η.inverse = negTwoThirdCoord ∧
    (m • (negTwoThirdCoord ∘L T) - (negFirstAddThirdCoord ∘L T + (1 / 2 : ℝ) • (negTwoThirdCoord ∘L T))) ∘L η.inverse = firstCoordProj := by
  refine ⟨comp_inverse_eq_of_comp_eq hη ?_, comp_inverse_eq_of_comp_eq hη ?_, comp_inverse_eq_of_comp_eq hη ?_⟩
  · ext w; rw [hηeq]; simp [negFirstAddThirdCoord_firstBasisVector, negTwoThirdCoord_firstBasisVector]
  · ext w; rw [hηeq]; simp [negTwoThirdCoord_firstBasisVector]
  · ext w; rw [hηeq]; simp [firstCoordProj_apply, negFirstAddThirdCoord_apply, negTwoThirdCoord_apply, firstBasisVector_apply]; ring

theorem fderiv_fderiv_apply_diag_eq_quadratic {P : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hP : ContDiffAt ℝ ∞ P q) (s t : ℝ) :
    fderiv ℝ (fderiv ℝ P) q (s, t) (s, t) = fderiv ℝ (fderiv ℝ P) q (1, 0) (1, 0) * s ^ 2 +
      2 * fderiv ℝ (fderiv ℝ P) q (1, 0) (0, 1) * s * t + fderiv ℝ (fderiv ℝ P) q (0, 1) (0, 1) * t ^ 2 := by
  have e : ((s, t) : ℝ × ℝ) = s • ((1 : ℝ), (0 : ℝ)) + t • ((0 : ℝ), (1 : ℝ)) := by simp
  have hs := (hP.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)) (0, 1) (1, 0)
  rw [e]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  rw [hs]; ring
end MonopoleEquations.CuspRegionPositivity
