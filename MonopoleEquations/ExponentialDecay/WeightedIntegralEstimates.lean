import MonopoleEquations.ExponentialDecay.SmallDefectDiscSolutions
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations
namespace SpinorFieldUniformBound

theorem isOpen_puncturedPlane : IsOpen puncturedPlane := isOpen_compl_singleton

theorem sq_div_four_le_cosh (x : ℝ) : x ^ 2 / 4 ≤ Real.cosh x := by
  have h0 := Real.quadratic_le_exp_of_nonneg (abs_nonneg x)
  have h1 : Real.exp |x| / 2 ≤ Real.cosh x := by
    rw [← Real.cosh_abs x, Real.cosh_eq]
    have := Real.exp_pos (-|x|)
    linarith
  have h2 : |x| ^ 2 = x ^ 2 := sq_abs x
  have h3 := abs_nonneg x
  nlinarith

theorem norm_sq_div_eight_le_coshWeight (z : ℂ) : ‖z‖ ^ 2 / 8 ≤ coshWeight z := by
  have h1 := sq_div_four_le_cosh z.re
  have h2 := sq_div_four_le_cosh z.im
  have h3 := Real.one_le_cosh z.re
  have h4 := Real.one_le_cosh z.im
  have h5 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [h5, coshWeight]
  nlinarith

theorem coshWeight_le_cosh_sq_of_norm_le (z : ℂ) (R : ℝ) (hz : ‖z‖ ≤ R) : coshWeight z ≤ Real.cosh R ^ 2 := by
  have h0 : 0 ≤ R := (norm_nonneg z).trans hz
  have h1 : Real.cosh z.re ≤ Real.cosh R := by
    rw [Real.cosh_le_cosh, abs_of_nonneg h0]; exact (Complex.abs_re_le_norm z).trans hz
  have h2 : Real.cosh z.im ≤ Real.cosh R := by
    rw [Real.cosh_le_cosh, abs_of_nonneg h0]; exact (Complex.abs_im_le_norm z).trans hz
  have h3 := Real.cosh_pos z.re
  have h4 := Real.cosh_pos z.im
  rw [coshWeight, sq]
  exact mul_le_mul h1 h2 h4.le (h3.le.trans h1)

theorem continuousOn_iteratedFDerivNorm {f : ℂ → FieldSpace} (hf : ContDiffOn ℝ ∞ f puncturedPlane) (i : ℕ) : ContinuousOn (iteratedFDerivNorm i f) puncturedPlane := by
  have h := hf.continuousOn_iteratedFDerivWithin (m := i) (by exact_mod_cast le_top) isOpen_puncturedPlane.uniqueDiffOn
  have h2 : ContinuousOn (iteratedFDeriv ℝ i f) puncturedPlane :=
    h.congr fun z hz => (iteratedFDerivWithin_of_isOpen i isOpen_puncturedPlane hz).symm
  exact h2.norm

theorem integral_iteratedFDerivNorm_sq_ball_le {f : ℂ → FieldSpace} (hf : ContDiffOn ℝ ∞ f puncturedPlane) (i : ℕ) (Ci : ℝ) (hF : WeightedL2BoundAwayFromOrigin 0 i Ci f)
    (z₀ : ℂ) (hz₀ : 1 ≤ ‖z₀‖) :
    IntegrableOn (iteratedFDerivNorm i f · ^ 2) (ball z₀ (1 / 4)) ∧
      ∫ z in ball z₀ (1 / 4), iteratedFDerivNorm i f z ^ 2 ≤ Ci * (32 / ‖z₀‖ ^ 2) := by
  set G : ℂ → ℝ := fun z => coshWeight z * Real.exp (0 * ‖z‖) * iteratedFDerivNorm i f z ^ 2 with hG
  set w : ℝ := ‖z₀‖ ^ 2 / 32 with hw
  have hwpos : 0 < w := by rw [hw]; positivity
  have hsub : ball z₀ (1 / 4) ⊆ {z : ℂ | 1 / 2 ≤ ‖z‖} := by
    intro z hz
    have h1 : ‖z - z₀‖ < 1 / 4 := by simpa [dist_eq_norm] using hz
    have h2 : ‖z₀‖ - ‖z - z₀‖ ≤ ‖z‖ := by
      have := norm_sub_norm_le z₀ (z₀ - z)
      simpa [norm_sub_rev] using this
    simp only [Set.mem_ofPred_eq]; linarith
  have hsubOm : ball z₀ (1 / 4) ⊆ puncturedPlane := by
    intro z hz h0
    have := hsub hz
    simp only [Set.mem_ofPred_eq] at this
    rw [Set.mem_singleton_iff.1 h0] at this
    norm_num at this
  have hpt : ∀ z ∈ ball z₀ (1 / 4), iteratedFDerivNorm i f z ^ 2 ≤ w⁻¹ * G z := by
    intro z hz
    have h1 : ‖z - z₀‖ < 1 / 4 := by simpa [dist_eq_norm] using hz
    have h2 : ‖z₀‖ - ‖z - z₀‖ ≤ ‖z‖ := by
      have := norm_sub_norm_le z₀ (z₀ - z)
      simpa [norm_sub_rev] using this
    have h3 : ‖z₀‖ / 2 ≤ ‖z‖ := by linarith
    have h4 : w ≤ coshWeight z := by
      refine le_trans ?_ (norm_sq_div_eight_le_coshWeight z)
      have : (‖z₀‖ / 2) ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
      rw [hw]; nlinarith
    simp only [hG, zero_mul, Real.exp_zero, mul_one]
    rw [← mul_assoc]
    have h5 : 1 ≤ w⁻¹ * coshWeight z := by
      rw [inv_mul_eq_div, one_le_div hwpos]; exact h4
    have h6 : 0 ≤ iteratedFDerivNorm i f z ^ 2 := sq_nonneg _
    nlinarith
  have hGint : IntegrableOn G (ball z₀ (1 / 4)) := hF.1.mono_set hsub
  have hcont : ContinuousOn (fun z => iteratedFDerivNorm i f z ^ 2) (ball z₀ (1 / 4)) :=
    ((continuousOn_iteratedFDerivNorm hf i).mono hsubOm).pow 2
  have hint : IntegrableOn (iteratedFDerivNorm i f · ^ 2) (ball z₀ (1 / 4)) := by
    refine Integrable.mono' (hGint.const_mul w⁻¹)
      (hcont.aestronglyMeasurable measurableSet_ball) ?_
    refine (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun z hz => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt z hz
  refine ⟨hint, ?_⟩
  have h1 : ∫ z in ball z₀ (1 / 4), iteratedFDerivNorm i f z ^ 2 ≤ ∫ z in ball z₀ (1 / 4), w⁻¹ * G z :=
    setIntegral_mono_on hint (hGint.const_mul w⁻¹) measurableSet_ball hpt
  have hGnn : ∀ z, 0 ≤ G z := by
    intro z
    have : 0 ≤ coshWeight z := (by positivity : (0:ℝ) ≤ ‖z‖ ^ 2 / 8).trans (norm_sq_div_eight_le_coshWeight z)
    simp only [hG]; positivity
  have h2 : ∫ z in ball z₀ (1 / 4), G z ≤ ∫ z in {z : ℂ | 1 / 2 ≤ ‖z‖}, G z :=
    setIntegral_mono_set hF.1 (Eventually.of_forall hGnn) (LE.le.eventuallyLE hsub)
  rw [integral_const_mul] at h1
  have h3 : w⁻¹ * ∫ z in ball z₀ (1 / 4), G z ≤ w⁻¹ * Ci :=
    mul_le_mul_of_nonneg_left (h2.trans hF.2) (inv_nonneg.2 hwpos.le)
  have h4 : w⁻¹ * Ci = Ci * (32 / ‖z₀‖ ^ 2) := by rw [hw]; field_simp
  linarith

theorem exists_radius_norm_le_of_weightedVariation (hD : DiscSupInterpolationBounds) {τ : ℝ} {v : ℂ → FieldSpace} (hv : WeightedVariation τ v) :
    ∃ R ≥ (1 : ℝ), ∀ z : ℂ, R ≤ ‖z‖ → ‖v z‖ ≤ 1 / 10 := by
  obtain ⟨C, hC⟩ := hD.1
  choose K hK using hv.exists_weightedBounds
  set A : ℝ := |K 0| + |K 1| + |K 2| with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨1 + 3200 * (|C| * A), by nlinarith [abs_nonneg C, mul_nonneg (abs_nonneg C) hA0], fun z hz => ?_⟩
  have hCA : 0 ≤ |C| * A := mul_nonneg (abs_nonneg C) hA0
  have hz1 : 1 ≤ ‖z‖ := le_trans (by nlinarith) hz
  have hd := fun i => integral_iteratedFDerivNorm_sq_ball_le hv.contDiffOn i (K i) (hK i).bound_away_from_origin z hz1
  have hsubOm : ball z (1 / 4) ⊆ puncturedPlane := by
    intro x hx h0
    rw [Set.mem_singleton_iff.1 h0] at hx
    have h1 : ‖z‖ < 1 / 4 := by simpa [dist_eq_norm, norm_neg] using hx
    linarith
  have hS := hC FieldSpace z v 0 (hv.contDiffOn.mono hsubOm) (fun i _ => (hd i).1)
  have hz2 : 0 < ‖z‖ ^ 2 := by positivity
  set B : ℝ := 32 / ‖z‖ ^ 2 with hB
  have hB0 : 0 ≤ B := by positivity
  have hsum : ∑ i ∈ Finset.range 3, ∫ x in ball z (1 / 4), iteratedFDerivNorm (0 + i) v x ^ 2 ≤ A * B := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have e0 := (hd 0).2
    have e1 := (hd 1).2
    have e2 := (hd 2).2
    have f0 : K 0 * B ≤ |K 0| * B := mul_le_mul_of_nonneg_right (le_abs_self _) hB0
    have f1 : K 1 * B ≤ |K 1| * B := mul_le_mul_of_nonneg_right (le_abs_self _) hB0
    have f2 : K 2 * B ≤ |K 2| * B := mul_le_mul_of_nonneg_right (le_abs_self _) hB0
    rw [hA]; nlinarith
  have hsum0 : 0 ≤ ∑ i ∈ Finset.range 3, ∫ x in ball z (1 / 4), iteratedFDerivNorm (0 + i) v x ^ 2 :=
    Finset.sum_nonneg fun i _ => integral_nonneg fun x => sq_nonneg _
  have h1 : ‖v z‖ ^ 2 ≤ |C| * A * B := by
    have e : iteratedFDerivNorm 0 v z = ‖v z‖ := norm_iteratedFDeriv_zero
    rw [e] at hS
    calc ‖v z‖ ^ 2 ≤ C * _ := hS
      _ ≤ |C| * _ := mul_le_mul_of_nonneg_right (le_abs_self _) hsum0
      _ ≤ |C| * (A * B) := mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
      _ = _ := by ring
  have h2 : |C| * A * B ≤ 1 / 100 := by
    have hR : 3200 * (|C| * A) ≤ ‖z‖ ^ 2 := by nlinarith
    rw [hB, mul_div_assoc', div_le_iff₀ hz2]
    nlinarith
  have h3 : ‖v z‖ ^ 2 ≤ (1 / 10) ^ 2 := by nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by norm_num)).1 h3

end SpinorFieldUniformBound
end MonopoleEquations
