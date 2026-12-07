import MonopoleEquations.ExponentialDecay.CutoffTruncatedNormSquare
open scoped ContDiff Topology
open MeasureTheory Filter
noncomputable section
namespace MonopoleEquations
namespace TruncatedNormCoshWeight
open PlanarFieldEquations

variable {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A]

def lowerTruncatedWeightedSq (f : ℂ → A) (n : ℕ) (z : ℂ) : ENNReal :=
  ENNReal.ofReal (max (‖f z‖ - 2 * (1 / ((n : ℝ) + 1))) 0 ^ 2 * coshWeight z)

lemma lintegral_lowerTruncatedWeightedSq_le (hW : CoshWeightedL2Inequality) (f : ℂ → A) (R' R : ℝ) (h0 : 0 ≤ R') (h1 : R' < R)
    (hf : ContDiffOn ℝ 1 f (openExterior R')) (hlim : Tendsto f (cocompact ℂ) (𝓝 0))
    (hint : IntegrableOn (fun z => (‖derivAlongReal f z‖ ^ 2 + ‖derivAlongImag f z‖ ^ 2) * coshWeight z) (closedExterior R)) (n : ℕ) :
    ∫⁻ z in closedExterior R, lowerTruncatedWeightedSq f n z ≤
      ENNReal.ofReal (2 * ∫ z in closedExterior R, (‖derivAlongReal f z‖ ^ 2 + ‖derivAlongImag f z‖ ^ 2) * coshWeight z) := by
  obtain ⟨-, -, hb⟩ := oneThirdRadius_lt_twoThirdsRadius_and_bounds R' R h0 h1
  set d : ℝ := 1 / ((n : ℝ) + 1) with hd_def
  have hd : 0 < d := by positivity
  have hI := (integrable_cutoffTruncatedNormSq_sq_mul_coshWeight f R' R d h0 h1 hd hf hlim).integrableOn (s := closedExterior R)
  calc ∫⁻ z in closedExterior R, lowerTruncatedWeightedSq f n z ≤ ∫⁻ z in closedExterior R, ENNReal.ofReal (cutoffTruncatedNormSq f R' R d z ^ 2 * coshWeight z) := by
        refine lintegral_mono_ae ((ae_restrict_iff' (measurableSet_closedExterior R)).2 (Eventually.of_forall fun z hz => ?_))
        unfold lowerTruncatedWeightedSq
        rw [← hd_def, cutoffTruncatedNormSq_eq_of_twoThirdsRadius_le_norm f R' R d h0 h1 z (le_trans hb.le hz)]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (coshWeight_pos z).le)
        exact pow_le_pow_left₀ (le_max_right _ _)
          (max_le (sub_two_mul_le_truncSqrtSubSqDivSqrt_sq d _ hd (norm_nonneg _)) (truncSqrtSubSqDivSqrt_nonneg d _ hd)) 2
    _ = ENNReal.ofReal (∫ z in closedExterior R, cutoffTruncatedNormSq f R' R d z ^ 2 * coshWeight z) :=
        (ofReal_integral_eq_lintegral_ofReal hI
          (Eventually.of_forall fun z => mul_nonneg (sq_nonneg _) (coshWeight_pos z).le)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (integral_cutoffTruncatedNormSq_sq_mul_coshWeight_le hW f R' R d h0 h1 hd hf hlim hint)

lemma tendsto_lintegral_lowerTruncatedWeightedSq (f : ℂ → A) (R : ℝ) (hc : ContinuousOn f (closedExterior R)) :
    Tendsto (fun n => ∫⁻ z in closedExterior R, lowerTruncatedWeightedSq f n z) atTop
      (𝓝 (∫⁻ z in closedExterior R, ENNReal.ofReal (‖f z‖ ^ 2 * coshWeight z))) := by
  refine lintegral_tendsto_of_tendsto_of_monotone (fun n => ?_) ?_ ?_
  · refine ContinuousOn.aemeasurable ?_ (measurableSet_closedExterior R)
    exact ENNReal.continuous_ofReal.comp_continuousOn
      (((((continuous_id.sub continuous_const).max continuous_const).pow 2).comp_continuousOn hc.norm).mul
        continuous_coshWeight.continuousOn)
  · refine Eventually.of_forall fun z n m hnm => ?_
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (coshWeight_pos z).le)
    have : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := Nat.one_div_le_one_div hnm
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max (by linarith) le_rfl) 2
  · refine Eventually.of_forall fun z => ?_
    refine ENNReal.tendsto_ofReal ?_
    have := ((((tendsto_const_nhds (x := ‖f z‖)).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 2)).max
      (tendsto_const_nhds (x := (0 : ℝ)))).pow 2).mul_const (coshWeight z)
    simpa using this

end TruncatedNormCoshWeight
open TruncatedNormCoshWeight PlanarFieldEquations

theorem coshWeightedL2LeGradientOnExterior_of_inequality [Fact CoshWeightedL2Inequality] : CoshWeightedL2LeGradientOnExterior := by
  intro A _ _ _ f R' R h0 h1 hf hlim hint
  have hW : CoshWeightedL2Inequality := Fact.out
  have hc : ContinuousOn f (closedExterior R) :=
    hf.continuousOn.mono (fun z hz => lt_of_lt_of_le h1 hz)
  have hL : ∫⁻ z in closedExterior R, ENNReal.ofReal (‖f z‖ ^ 2 * coshWeight z) ≤
      ENNReal.ofReal (2 * ∫ z in closedExterior R, (‖derivAlongReal f z‖ ^ 2 + ‖derivAlongImag f z‖ ^ 2) * coshWeight z) :=
    le_of_tendsto' (tendsto_lintegral_lowerTruncatedWeightedSq f R hc) (lintegral_lowerTruncatedWeightedSq_le hW f R' R h0 h1 hf hlim hint)
  have hm : AEStronglyMeasurable (fun z => ‖f z‖ ^ 2 * coshWeight z) (volume.restrict (closedExterior R)) :=
    ((hc.norm.pow 2).mul continuous_coshWeight.continuousOn).aestronglyMeasurable (measurableSet_closedExterior R)
  have hnn : 0 ≤ᵐ[volume.restrict (closedExterior R)] fun z => ‖f z‖ ^ 2 * coshWeight z :=
    Eventually.of_forall fun z => mul_nonneg (sq_nonneg _) (coshWeight_pos z).le
  have hI0 : 0 ≤ ∫ z in closedExterior R, (‖derivAlongReal f z‖ ^ 2 + ‖derivAlongImag f z‖ ^ 2) * coshWeight z :=
    setIntegral_nonneg (measurableSet_closedExterior R) fun z _ =>
      mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (coshWeight_pos z).le
  refine ⟨⟨hm, (hasFiniteIntegral_iff_ofReal hnn).2 (lt_of_le_of_lt hL ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn hm]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hL

instance instFactCoshWeightedL2LeGradientOnExterior [Fact CoshWeightedL2Inequality] : Fact CoshWeightedL2LeGradientOnExterior := ⟨coshWeightedL2LeGradientOnExterior_of_inequality⟩

end MonopoleEquations
