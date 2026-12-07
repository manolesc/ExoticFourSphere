import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
import Mathlib
open scoped Topology ENNReal
open Filter MeasureTheory Metric
noncomputable section
namespace MonopoleEquations
namespace LocalScaleCoveringIntegrals
open WeightedPuncturedPlane

theorem rpow_le_pow_abs_mul_rpow {x y C p : ℝ} (hx : 0 < x) (hy : 0 < y) (hC : 1 ≤ C) (h1 : x ≤ C * y)
    (h2 : y ≤ C * x) : x ^ p ≤ C ^ |p| * y ^ p := by
  have hC0 : 0 < C := by linarith
  rcases le_or_gt 0 p with hp | hp
  · rw [abs_of_nonneg hp, ← Real.mul_rpow hC0.le hy.le]
    exact Real.rpow_le_rpow hx.le h1 hp
  · have h3 : y / C ≤ x := by rw [div_le_iff₀ hC0]; linarith
    calc x ^ p ≤ (y / C) ^ p := Real.rpow_le_rpow_of_nonpos (div_pos hy hC0) h3 hp.le
      _ = C ^ |p| * y ^ p := by
        rw [Real.div_rpow hy.le hC0.le, abs_of_neg hp, Real.rpow_neg hC0.le, div_eq_inv_mul]

theorem lintegral_mul_setLIntegral_ball_comm (a f : ℂ → ℝ≥0∞) (ha : Measurable a) (hf : Measurable f) (hfin : ∀ w, f w ≠ ∞)
    (r : ℂ → ℝ) (hr : ContinuousOn r originComplement) :
    ∫⁻ z, originComplement.indicator a z * ∫⁻ w in ball z (r z), f w =
      ∫⁻ w, f w * ∫⁻ z, {z | z ∈ originComplement ∧ ‖w - z‖ < r z}.indicator a z := by
  set S : Set (ℂ × ℂ) := {q | q.1 ∈ originComplement ∧ ‖q.2 - q.1‖ < r q.1} with hSdef
  have hS : IsOpen S := by
    have hc : ContinuousOn (fun q : ℂ × ℂ => r q.1 - ‖q.2 - q.1‖) (Prod.fst ⁻¹' originComplement) :=
      (hr.comp continuousOn_fst (fun q hq => hq)).sub
        (continuous_snd.sub continuous_fst).norm.continuousOn
    have := hc.isOpen_inter_preimage (isOpen_puncturedPlane.preimage continuous_fst) (isOpen_Ioi (a := (0:ℝ)))
    convert this using 1
    ext q
    simp [S, sub_pos]
  set Φ : ℂ × ℂ → ℝ≥0∞ := S.indicator (fun q => a q.1 * f q.2) with hΦ
  have hm : Measurable Φ :=
    ((ha.comp measurable_fst).mul (hf.comp measurable_snd)).indicator hS.measurableSet
  have h1 : ∀ z, ∫⁻ w, Φ (z, w) = originComplement.indicator a z * ∫⁻ w in ball z (r z), f w := by
    intro z
    have : ∀ w, Φ (z, w) = originComplement.indicator a z * (ball z (r z)).indicator f w := by
      intro w
      simp only [hΦ, S]
      unfold Set.indicator
      simp only [Set.mem_setOf_eq, mem_ball, dist_eq_norm]
      split_ifs <;> simp_all
    simp_rw [this]
    rw [lintegral_const_mul _ (hf.indicator measurableSet_ball),
      lintegral_indicator measurableSet_ball]
  have h2 : ∀ w, ∫⁻ z, Φ (z, w) = f w * ∫⁻ z, {z | z ∈ originComplement ∧ ‖w - z‖ < r z}.indicator a z := by
    intro w
    have : ∀ z, Φ (z, w) = f w * {z | z ∈ originComplement ∧ ‖w - z‖ < r z}.indicator a z := by
      intro z
      by_cases h : z ∈ originComplement ∧ ‖w - z‖ < r z
      · rw [hΦ, Set.indicator_of_mem (show (z, w) ∈ S from h), Set.indicator_of_mem (show z ∈ {z | z ∈ originComplement ∧ ‖w - z‖ < r z} from h), mul_comm]
      · rw [hΦ, Set.indicator_of_notMem (show (z, w) ∉ S from h), Set.indicator_of_notMem (show z ∉ {z | z ∈ originComplement ∧ ‖w - z‖ < r z} from h), mul_zero]
    simp_rw [this]
    rw [lintegral_const_mul' _ _ (hfin w)]
  calc _ = ∫⁻ z, ∫⁻ w, Φ (z, w) := lintegral_congr (fun z => (h1 z).symm)
    _ = ∫⁻ w, ∫⁻ z, Φ (z, w) := lintegral_lintegral_swap (f := fun z w => Φ (z, w)) hm.aemeasurable
    _ = _ := lintegral_congr h2

theorem setIntegral_ball_eq_toReal_lintegral {F : ℂ → ℝ} (hF : ContinuousOn F originComplement) (hnn : ∀ w ∈ originComplement, 0 ≤ F w) (z : ℂ) (r : ℝ)
    (hsub : closedBall z r ⊆ originComplement) :
    ∫ w in ball z r, F w = (∫⁻ w in ball z r, ENNReal.ofReal (F w)).toReal ∧
      ∫⁻ w in ball z r, ENNReal.ofReal (F w) < ∞ := by
  have hint : IntegrableOn F (ball z r) :=
    ((hF.mono hsub).integrableOn_compact (isCompact_closedBall z r)).mono_set ball_subset_closedBall
  exact ⟨integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_forall_mem measurableSet_ball
    (fun w hw => hnn w (hsub (ball_subset_closedBall hw)))) hint.aestronglyMeasurable,
    hint.lintegral_lt_top⟩

end LocalScaleCoveringIntegrals
end MonopoleEquations
