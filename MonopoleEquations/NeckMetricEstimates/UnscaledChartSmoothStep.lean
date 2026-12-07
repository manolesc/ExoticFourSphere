import MonopoleEquations.NeckMetricEstimates.ScaledChart
import MonopoleEquations.NeckMetricEstimates.FrameAndBoundCalculus
open scoped ContDiff Topology Real RealInnerProductSpace ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.ChartRescaling
open MonopoleEquations.BubbleGluing IsSmoothNearCalculus UniformDerivBoundsComposition

theorem realFourSpaceToComplexPair_complexPairToRealFourSpace (z : ℂ × ℂ) : realFourSpaceToComplexPair (complexPairToRealFourSpace z) = z := by simp [realFourSpaceToComplexPair, complexPairToRealFourSpace]
theorem complexPairToRealFourSpace_realFourSpaceToComplexPair (x : RealFourSpace) : complexPairToRealFourSpace (realFourSpaceToComplexPair x) = x := by ext m; fin_cases m <;> simp [realFourSpaceToComplexPair, complexPairToRealFourSpace]
theorem firstComplexCoord_apply (v : RealFourSpace) : firstComplexCoord v = (realFourSpaceToComplexPair v).1 := by apply Complex.ext <;> simp [firstComplexCoord, realFourSpaceToComplexPair, piLpProj]
theorem secondComplexCoord_apply (v : RealFourSpace) : secondComplexCoord v = (realFourSpaceToComplexPair v).2 := by apply Complex.ext <;> simp [secondComplexCoord, realFourSpaceToComplexPair, piLpProj]

theorem sq_norm_eq_sum_sq_apply (x : RealFourSpace) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_four]
  simp [Real.norm_eq_abs, sq_abs]

theorem norm_realFourSpaceToComplexPair_fst_le (x : RealFourSpace) : ‖(realFourSpaceToComplexPair x).1‖ ≤ ‖x‖ := by
  have h1 : ‖(realFourSpaceToComplexPair x).1‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [realFourSpaceToComplexPair]; ring
  have h2 := sq_norm_eq_sum_sq_apply x
  nlinarith [norm_nonneg (realFourSpaceToComplexPair x).1, norm_nonneg x, sq_nonneg (x 2), sq_nonneg (x 3)]

theorem norm_realFourSpaceToComplexPair_snd_le (x : RealFourSpace) : ‖(realFourSpaceToComplexPair x).2‖ ≤ ‖x‖ := by
  have h1 : ‖(realFourSpaceToComplexPair x).2‖ ^ 2 = x 2 ^ 2 + x 3 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [realFourSpaceToComplexPair]; ring
  have h2 := sq_norm_eq_sum_sq_apply x
  nlinarith [norm_nonneg (realFourSpaceToComplexPair x).2, norm_nonneg x, sq_nonneg (x 0), sq_nonneg (x 1)]

theorem abs_re_realFourSpaceToComplexPair_fst_le (x : RealFourSpace) : |(realFourSpaceToComplexPair x).1.re| ≤ ‖x‖ := (Complex.abs_re_le_norm _).trans (norm_realFourSpaceToComplexPair_fst_le x)

theorem realFourSpaceToComplexPair_smul (r : ℝ) (x : RealFourSpace) : realFourSpaceToComplexPair (r • x) = ((r : ℂ) * (realFourSpaceToComplexPair x).1, (r : ℂ) * (realFourSpaceToComplexPair x).2) := by
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp [realFourSpaceToComplexPair]

theorem realFourSpaceToComplexPair_baseMapLift_fst (ψ : ℂ → ℂ) (x : RealFourSpace) : (realFourSpaceToComplexPair (BubblingData.baseMapLift ψ x)).1 = (realFourSpaceToComplexPair x).1 := by simp [BubblingData.baseMapLift, realFourSpaceToComplexPair_complexPairToRealFourSpace]
theorem realFourSpaceToComplexPair_baseMapLift_snd (ψ : ℂ → ℂ) (x : RealFourSpace) : (realFourSpaceToComplexPair (BubblingData.baseMapLift ψ x)).2 = ψ (realFourSpaceToComplexPair x).2 := by simp [BubblingData.baseMapLift, realFourSpaceToComplexPair_complexPairToRealFourSpace]
theorem height_eq_neg_re_fst (x : RealFourSpace) : BubblingData.height x = -(realFourSpaceToComplexPair x).1.re := rfl

theorem isInvertible_of_injective {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {L : V →L[ℝ] V} (h : Function.Injective L) : L.IsInvertible :=
  ⟨(LinearEquiv.ofInjectiveEndo (L : V →ₗ[ℝ] V) h).toContinuousLinearEquiv, by ext v; rfl⟩

theorem hasBoundedIteratedFDeriv_smoothStep : HasBoundedIteratedFDeriv smoothStep := by
  refine hasBoundedIteratedFDeriv_of_hasCompactSupport_deriv Real.smoothTransition.contDiff (HasCompactSupport.intro (K := Icc (0 : ℝ) 1)
    isCompact_Icc fun x hx => ?_)
  rcases not_and_or.1 (show ¬ (0 ≤ x ∧ x ≤ 1) from hx) with h | h
  · replace h := not_le.1 h
    have : smoothStep =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds h] with y hy using Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
    rw [this.deriv_eq]; simp
  · replace h := not_le.1 h
    have : smoothStep =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [Ioi_mem_nhds h] with y hy using Real.smoothTransition.one_of_one_le (le_of_lt hy)
    rw [this.deriv_eq]; simp

theorem exists_abs_smoothStep_sub_le : ∃ L : ℝ, 0 ≤ L ∧ ∀ a b : ℝ, |smoothStep a - smoothStep b| ≤ L * |a - b| := by
  obtain ⟨L, hL0, hL⟩ := exists_norm_sub_le_mul_norm_sub hasBoundedIteratedFDeriv_smoothStep
  exact ⟨L, hL0, fun a b => by simpa [Real.norm_eq_abs] using hL a b⟩

def smoothStepDiffQuotientBound : ℝ := Classical.choose exists_abs_smoothStep_sub_le
theorem smoothStepDiffQuotientBound_nonneg : 0 ≤ smoothStepDiffQuotientBound := (Classical.choose_spec exists_abs_smoothStep_sub_le).1
theorem abs_smoothStep_sub_le (a b : ℝ) : |smoothStep a - smoothStep b| ≤ smoothStepDiffQuotientBound * |a - b| := (Classical.choose_spec exists_abs_smoothStep_sub_le).2 a b

def unscaledChart (I : ScaledChart) (ζ : RealFourSpace) : RealFourSpace :=
  complexPairToRealFourSpace ((realFourSpaceToComplexPair I.center).1 + (I.centerHeight : ℂ) * (realFourSpaceToComplexPair ζ).1 - (I.phaseMap (I.initialParameter, (realFourSpaceToComplexPair ζ).2) - I.phaseMap (I.initialParameter, 0)) -
    ((I.localKappa (realFourSpaceToComplexPair ζ).2 - I.localKappa 0 : ℝ) : ℂ) * Complex.I, (realFourSpaceToComplexPair ζ).2)
def liftedUnscaledChart (I : ScaledChart) : RealFourSpace → RealFourSpace := BubblingData.baseMapLift I.complexChart ∘ unscaledChart I

theorem localChart_eq_unscaledChart_smul (I : ScaledChart) (ξ : RealFourSpace) : I.localChart ξ = unscaledChart I (I.scale • ξ) := by
  simp only [ScaledChart.localChart, unscaledChart, realFourSpaceToComplexPair_smul]
  congr 2
  ring

theorem chartMap_eq_liftedUnscaledChart_smul (I : ScaledChart) (ξ : RealFourSpace) : I.chartMap ξ = liftedUnscaledChart I (I.scale • ξ) := by
  simp only [ScaledChart.chartMap, liftedUnscaledChart, Function.comp, localChart_eq_unscaledChart_smul]

theorem realFourSpaceToComplexPair_liftedUnscaledChart_snd (I : ScaledChart) (ζ : RealFourSpace) : (realFourSpaceToComplexPair (liftedUnscaledChart I ζ)).2 = I.complexChart (realFourSpaceToComplexPair ζ).2 := by
  simp [liftedUnscaledChart, realFourSpaceToComplexPair_baseMapLift_snd, unscaledChart, realFourSpaceToComplexPair_complexPairToRealFourSpace]

theorem height_liftedUnscaledChart (I : ScaledChart) (ζ : RealFourSpace) : BubblingData.height (liftedUnscaledChart I ζ) =
    I.centerHeight - I.centerHeight * (realFourSpaceToComplexPair ζ).1.re + (I.phaseMap (I.initialParameter, (realFourSpaceToComplexPair ζ).2) - I.phaseMap (I.initialParameter, 0)).re := by
  rw [height_eq_neg_re_fst, liftedUnscaledChart, Function.comp, realFourSpaceToComplexPair_baseMapLift_fst, unscaledChart, realFourSpaceToComplexPair_complexPairToRealFourSpace]
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  have : I.centerHeight = -(realFourSpaceToComplexPair I.center).1.re := rfl
  rw [this]; ring

theorem liftedUnscaledChart_zero (I : ScaledChart) (h : I.complexChart 0 = (realFourSpaceToComplexPair I.center).2) : liftedUnscaledChart I 0 = I.center := by
  have h0 : realFourSpaceToComplexPair (0 : RealFourSpace) = (0, 0) := by refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp [realFourSpaceToComplexPair]
  rw [← complexPairToRealFourSpace_realFourSpaceToComplexPair I.center]
  simp only [liftedUnscaledChart, Function.comp, unscaledChart, h0, BubblingData.baseMapLift, realFourSpaceToComplexPair_complexPairToRealFourSpace]
  rw [h]; simp

end MonopoleEquations.ChartRescaling
