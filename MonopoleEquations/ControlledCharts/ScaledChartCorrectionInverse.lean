import MonopoleEquations.ControlledCharts.ScaledChartCorrectionSmoothness
open scoped ContDiff Topology Real RealInnerProductSpace Nat
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.TubeChartEstimates
open MonopoleEquations MonopoleEquations.BubbleGluing

def InverseNearIdentityConstants (ε₀ C : ℝ) : Prop := 0 < ε₀ ∧ 0 ≤ C ∧ ∀ (Ph : RealFourSpace → RealFourSpace) (ε : ℝ), 0 ≤ ε → ε ≤ ε₀ → Ph 0 = 0 →
  IsSmoothWithDerivBound (17 + 1) (ball 0 2) (fun x => Ph x - x) ε → ∃ G : RealFourSpace → RealFourSpace, G 0 = 0 ∧
    IsSmoothWithDerivBound 17 (ball 0 1) (fun y => G y - y) (C * ε) ∧ ∀ y ∈ ball (0 : RealFourSpace) 1, G y ∈ ball (0 : RealFourSpace) (3 / 2) ∧ Ph (G y) = y

lemma exists_inverseNearIdentityConstants_of_invNear (h : ExistsInverseNearId) : ∃ ε₀ C, InverseNearIdentityConstants ε₀ C := h 17

lemma norm_exp_le_exp_norm (z : ℂ) : ‖Complex.exp z‖ ≤ Real.exp ‖z‖ := by
  rw [Complex.norm_exp]; exact Real.exp_le_exp.2 ((Complex.re_le_norm z))

variable [Fact OrthogonalComplexStructureFacts] [Fact LogAbsDetFDerivPullbackProperties]

theorem exists_rightInverse_scaledChartCorrection (k : Parameters) (D : TubeFace) (p : ComplexTwoSpace) {α β δT η ε₀ CI : ℝ} (K K' : Set ℂ)
    (hα : 0 < α) (hβ : 0 < β) (hp1 : p.1 ≠ 0) (hpK : p.2 ∈ K) (hKK : cthickening (2 * β) K ⊆ K')
    (hfac : ∀ q : ComplexTwoSpace, ‖q.1‖ < δT → q.2 ∈ K' → TubeChartFactorsAt k q)
    (hp3 : 3 * (‖p.1‖ * Real.exp (2 * α)) < δT)
    (hEB : IsSmoothWithDerivBound 20 (ball 0 2) (tubeCoordChangeDeviation k ∘ scaledExpChart p α β ∘ realFourSpaceToComplexPair) η) (hη : η ≤ β / 2) (hη1 : η ≤ 1)
    (hIN : InverseNearIdentityConstants ε₀ CI) (hsm : 4 * (α⁻¹ + β⁻¹) * η ≤ ε₀) :
    ∃ G PhE : RealFourSpace → RealFourSpace, G 0 = 0 ∧ IsSmoothWithDerivBound 17 (ball 0 1) (fun y => G y - y) (CI * (4 * (α⁻¹ + β⁻¹) * η)) ∧
      (∀ y ∈ ball (0 : RealFourSpace) 1, G y ∈ ball (0 : RealFourSpace) (3 / 2) ∧ PhE (G y) = y) ∧
      (∀ y ∈ ball (0 : RealFourSpace) 1, (faceChart D ∘ scaledExpChart (tubeCoordChange k D p) α β) (realFourSpaceToComplexPair y) = tubeChart k D (scaledExpChart p α β (realFourSpaceToComplexPair (G y)))) ∧
      (∀ y ∈ ball (0 : RealFourSpace) 1, IsHolomorphicWithSignAt (faceChart D ∘ scaledExpChart (tubeCoordChange k D p) α β) 1 (realFourSpaceToComplexPair y)) := by
  have hη0 : 0 ≤ η := (norm_nonneg _).trans ((hEB 0 (mem_ball_self (by norm_num))).2 0 (by norm_num))
  set PhE : RealFourSpace → RealFourSpace := fun x => complexPairToRealFourSpace (scaledChartCorrection k D p α β (realFourSpaceToComplexPair x)) with hPhE
  have hB := isSmoothWithDerivBound_scaledChartCorrection_sub k D p hα hβ hEB
  have hPh0 : PhE 0 = 0 := by simp only [PhE, realFourSpaceToComplexPair_zero, scaledChartCorrection_zero, complexPairToRealFourSpace_zero]
  obtain ⟨G, hG0, hGk, hGm⟩ := hIN.2.2 PhE _ (by positivity) hsm hPh0 hB
  refine ⟨G, PhE, hG0, hGk, hGm, ?_⟩
  have hexp : ‖p.1‖ * Real.exp (2 * α) < δT := by
    have := norm_nonneg p.1; have := Real.exp_pos (2 * α); nlinarith
  have hpfac := hfac p (lt_of_le_of_lt (le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (by positivity)))
    hexp) (hKK (self_subset_cthickening K hpK))
  obtain ⟨-, -, -, htp⟩ := hpfac hp1 D
  have key : ∀ y ∈ ball (0 : RealFourSpace) 1, let q := scaledExpChart p α β (realFourSpaceToComplexPair (G y))
      scaledExpChart (tubeCoordChange k D p) α β (realFourSpaceToComplexPair y) = tubeCoordChange k D q ∧ tubeChart k D q = faceChart D (tubeCoordChange k D q) ∧
        IsHolomorphicWithSignAt (faceChart D) 1 (tubeCoordChange k D q) := by
    intro y hy
    have hGy := (hGm y hy).1
    simp only [mem_ball, dist_zero_right] at hGy
    set ξ := realFourSpaceToComplexPair (G y)
    have hξ : ‖ξ‖ < 3 / 2 := lt_of_le_of_lt (norm_realFourSpaceToComplexPair_le _) hGy
    set q := scaledExpChart p α β ξ
    have hq1 : ‖q.1‖ ≤ ‖p.1‖ * Real.exp (2 * α) := by
      show ‖p.1 * Complex.exp (α * ξ.1)‖ ≤ _
      rw [norm_mul]
      gcongr
      refine (norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα]
      have : ‖ξ.1‖ ≤ 3 / 2 := (norm_fst_le ξ).trans hξ.le
      nlinarith
    have hq1' : q.1 ≠ 0 := mul_ne_zero hp1 (Complex.exp_ne_zero _)
    have hq2 : dist q.2 p.2 ≤ 3 / 2 * β := by
      show dist (p.2 + β * ξ.2) p.2 ≤ _
      rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβ]
      have : ‖ξ.2‖ ≤ 3 / 2 := (norm_snd_le ξ).trans hξ.le
      nlinarith
    have hqK : q.2 ∈ K' := hKK (mem_cthickening_of_dist_le _ _ _ _ hpK (by linarith))
    have hqfac := hfac q (by linarith [hq1, hp3, hexp]) hqK hq1' D
    obtain ⟨-, -, htq, hMq⟩ := hqfac
    have hPξ : scaledChartCorrection k D p α β ξ = realFourSpaceToComplexPair y := by
      have := (hGm y hy).2
      simp only [PhE] at this
      rw [← this, realFourSpaceToComplexPair_complexPairToRealFourSpace]
    have e1 : scaledExpChart (tubeCoordChange k D p) α β (realFourSpaceToComplexPair y) = tubeCoordChange k D q := by
      rw [← hPξ]; exact scaledExpChart_scaledChartCorrection k D p α β ξ hα.ne' hβ.ne' htp hMq
    refine ⟨e1, htq, ?_⟩
    have hPsi := (hEB (G y) (by simp only [mem_ball, dist_zero_right]; linarith)).2 0 (by norm_num)
    rw [norm_iteratedFDeriv_zero] at hPsi
    have hPq : tubeCoordChangeDeviation k q = (tubeCoordChangeDeviation k ∘ scaledExpChart p α β ∘ realFourSpaceToComplexPair) (G y) := rfl
    have hD1 : ‖Complex.log (tubeCoordChangeFactor k D q)‖ ≤ η := by
      have : ‖(tubeCoordChangeDeviation k q D).1‖ ≤ ‖tubeCoordChangeDeviation k q‖ := (norm_fst_le _).trans (norm_le_pi_norm _ D)
      rw [hPq] at this; exact this.trans hPsi
    have hD2 : ‖tubeCoordChangeSnd k D q - q.2‖ ≤ η := by
      have : ‖(tubeCoordChangeDeviation k q D).2‖ ≤ ‖tubeCoordChangeDeviation k q‖ := (norm_snd_le _).trans (norm_le_pi_norm _ D)
      rw [hPq] at this; exact this.trans hPsi
    have hM : ‖tubeCoordChangeFactor k D q‖ ≤ 3 := by
      rw [← Complex.exp_log hMq]
      refine (norm_exp_le_exp_norm _).trans ?_
      have := Real.exp_le_exp.2 (hD1.trans hη1)
      have h3 := Real.exp_one_lt_d9
      linarith
    have ht1 : ‖(tubeCoordChange k D q).1‖ < δT := by
      show ‖q.1 * tubeCoordChangeFactor k D q‖ < δT
      rw [norm_mul]
      calc ‖q.1‖ * ‖tubeCoordChangeFactor k D q‖ ≤ (‖p.1‖ * Real.exp (2 * α)) * 3 :=
            mul_le_mul hq1 hM (norm_nonneg _) (by positivity)
        _ < δT := by linarith
    have ht2 : (tubeCoordChange k D q).2 ∈ K' := by
      apply hKK (mem_cthickening_of_dist_le _ p.2 _ _ hpK _)
      show dist (tubeCoordChangeSnd k D q) p.2 ≤ 2 * β
      calc dist (tubeCoordChangeSnd k D q) p.2 ≤ dist (tubeCoordChangeSnd k D q) q.2 + dist q.2 p.2 := dist_triangle _ _ _
        _ ≤ η + 3 / 2 * β := by rw [dist_eq_norm]; exact add_le_add hD2 hq2
        _ ≤ 2 * β := by linarith
    have ht0 : (tubeCoordChange k D q).1 ≠ 0 := mul_ne_zero hq1' hMq
    exact (hfac _ ht1 ht2 ht0 D).1
  constructor
  · intro y hy
    obtain ⟨e1, e2, -⟩ := key y hy
    show faceChart D (scaledExpChart (tubeCoordChange k D p) α β (realFourSpaceToComplexPair y)) = _
    rw [e1, e2]
  · intro y hy
    obtain ⟨e1, -, e3⟩ := key y hy
    have h1 : IsHolomorphicWithSignAt (scaledExpChart (tubeCoordChange k D p) α β) 1 (realFourSpaceToComplexPair y) :=
      isHolomorphicWithSignAt_scaledExpChart _ α β _ (mul_ne_zero hp1 htp) hα.ne' hβ.ne'
    rw [← e1] at e3
    have := (Fact.out : LogAbsDetFDerivPullbackProperties).isHolomorphicWithSignAt_comp _ _ 1 1 (realFourSpaceToComplexPair y) h1 e3
    rwa [mul_one] at this

end MonopoleEquations.TubeChartEstimates
