import MonopoleEquations.RadialAndCylinderGauges.CoshWeightExponentialBounds
open scoped ENNReal Topology
open MeasureTheory Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations
namespace DerivativeBoundsAwayFromOrigin

def setOfLeNorm (r : ℝ) : Set ℂ := {z | r ≤ ‖z‖}
theorem measurableSet_setOfLeNorm (r : ℝ) : MeasurableSet (setOfLeNorm r) :=
  (isClosed_le continuous_const continuous_norm).measurableSet
def coshWeightENNReal (z : ℂ) : ℝ≥0∞ := ENNReal.ofReal (coshWeight z)
theorem measurable_coshWeightENNReal : Measurable coshWeightENNReal := ENNReal.measurable_ofReal.comp continuous_coshWeight.measurable

theorem coshWeightENNReal_le_of_dist_lt_one {z z' : ℂ} (h : dist z z' < 1) : coshWeightENNReal z ≤ ENNReal.ofReal (Real.exp 2) * coshWeightENNReal z' := by
  unfold coshWeightENNReal
  rw [← ENNReal.ofReal_mul (Real.exp_pos 2).le]
  apply ENNReal.ofReal_le_ofReal
  have h1 := coshWeight_le_exp_mul z z'
  have : Real.exp (2 * ‖z - z'‖) ≤ Real.exp 2 := by
    rw [← dist_eq_norm]; exact Real.exp_le_exp.2 (by linarith)
  exact h1.trans (mul_le_mul_of_nonneg_right this (coshWeight_pos z').le)

theorem indicator_ball_eq_indicator_dist_lt (F : ℂ → ℝ≥0∞) (r : ℝ) (z z₀ : ℂ) :
    (ball z₀ r).indicator F z = {p : ℂ × ℂ | dist p.1 p.2 < r}.indicator (fun p => F p.1) (z, z₀) := by
  simp [Set.indicator, mem_ball]

theorem measurable_indicator_mul_indicator_ball {F : ℂ → ℝ≥0∞} (hF : Measurable F) (r : ℝ) :
    Measurable fun p : ℂ × ℂ => (setOfLeNorm 3).indicator coshWeightENNReal p.2 * (ball p.2 r).indicator F p.1 := by
  have hs : MeasurableSet {p : ℂ × ℂ | dist p.1 p.2 < r} :=
    measurableSet_lt continuous_dist.measurable measurable_const
  have e : (fun p : ℂ × ℂ => (setOfLeNorm 3).indicator coshWeightENNReal p.2 * (ball p.2 r).indicator F p.1) =
      fun p => (setOfLeNorm 3).indicator coshWeightENNReal p.2 * {p : ℂ × ℂ | dist p.1 p.2 < r}.indicator (fun p => F p.1) p := by
    funext p; rw [indicator_ball_eq_indicator_dist_lt]
  rw [e]
  exact ((measurable_coshWeightENNReal.indicator (measurableSet_setOfLeNorm 3)).comp measurable_snd).mul ((hF.comp measurable_fst).indicator hs)

theorem lintegral_weighted_lt_top_of_local_bound (F G : ℂ → ℝ≥0∞) (hF : Measurable F) (hG : Measurable G) (K : ℝ≥0∞) (hK : K ≠ ⊤)
    (h : ∀ z₀ : ℂ, 3 ≤ ‖z₀‖ → ∫⁻ z in ball z₀ (1 / 2), F z ≤ K * ∫⁻ x in ball z₀ 1, G x)
    (hfin : ∫⁻ x in setOfLeNorm 2, coshWeightENNReal x * G x < ⊤) :
    ∫⁻ z in setOfLeNorm 4, coshWeightENNReal z * F z < ⊤ := by
  set E := ENNReal.ofReal (Real.exp 2) with hE
  have hEt : E ≠ ⊤ := ENNReal.ofReal_ne_top
  set B₁ := volume (ball (0 : ℂ) (1 / 2)) with hB₁
  have hB₁0 : B₁ ≠ 0 := (measure_ball_pos volume (0 : ℂ) (by norm_num)).ne'
  have hB₁t : B₁ ≠ ⊤ := measure_ball_lt_top.ne
  set B₂ := volume (ball (0 : ℂ) 1) with hB₂
  have hB₂t : B₂ ≠ ⊤ := measure_ball_lt_top.ne
  let Φ : ℂ → ℂ → ℝ≥0∞ := fun z z₀ => (setOfLeNorm 3).indicator coshWeightENNReal z₀ * (ball z₀ (1 / 2)).indicator F z
  have s1 : ∀ z ∈ setOfLeNorm 4, coshWeightENNReal z * F z * B₁ ≤ E * ∫⁻ z₀, Φ z z₀ := by
    intro z hz
    have hb : B₁ = volume (ball z (1 / 2)) := (Measure.addHaar_ball_center volume z (1 / 2)).symm
    rw [hb, ← lintegral_indicator_const measurableSet_ball, ← lintegral_const_mul' _ _ hEt]
    apply lintegral_mono
    intro z₀
    by_cases h0 : z₀ ∈ ball z (1 / 2)
    · rw [Set.indicator_of_mem h0]
      have hd : dist z₀ z < 1 / 2 := h0
      have hz' : 4 ≤ ‖z‖ := hz
      have h3 : z₀ ∈ setOfLeNorm 3 := by
        show 3 ≤ ‖z₀‖
        have := norm_sub_norm_le z z₀
        rw [dist_eq_norm, norm_sub_rev] at hd
        linarith
      have hzb : z ∈ ball z₀ (1 / 2) := by rw [mem_ball, dist_comm]; exact hd
      simp only [Φ, Set.indicator_of_mem h3, Set.indicator_of_mem hzb]
      have := coshWeightENNReal_le_of_dist_lt_one (z := z) (z' := z₀) (by rw [dist_comm]; linarith)
      calc coshWeightENNReal z * F z ≤ (E * coshWeightENNReal z₀) * F z := by gcongr
        _ = E * (coshWeightENNReal z₀ * F z) := by ring
    · rw [Set.indicator_of_notMem h0]; exact bot_le
  have s2 : (∫⁻ z in setOfLeNorm 4, coshWeightENNReal z * F z) * B₁ ≤ E * ∫⁻ z₀, ∫⁻ z, Φ z z₀ := by
    rw [← lintegral_mul_const' _ _ hB₁t]
    calc ∫⁻ z in setOfLeNorm 4, coshWeightENNReal z * F z * B₁ ≤ ∫⁻ z in setOfLeNorm 4, E * ∫⁻ z₀, Φ z z₀ := setLIntegral_mono' (measurableSet_setOfLeNorm 4) s1
      _ ≤ ∫⁻ z, E * ∫⁻ z₀, Φ z z₀ := setLIntegral_le_lintegral _ _
      _ = E * ∫⁻ z, ∫⁻ z₀, Φ z z₀ := lintegral_const_mul' _ _ hEt
      _ = E * ∫⁻ z₀, ∫⁻ z, Φ z z₀ := by
          rw [lintegral_lintegral_swap (measurable_indicator_mul_indicator_ball hF (1 / 2)).aemeasurable]
  have s3 : ∀ z₀, ∫⁻ z, Φ z z₀ ≤ K * ((setOfLeNorm 3).indicator coshWeightENNReal z₀ * ∫⁻ x in ball z₀ 1, G x) := by
    intro z₀
    simp only [Φ]
    rw [lintegral_const_mul _ (hF.indicator measurableSet_ball), lintegral_indicator measurableSet_ball]
    by_cases h3 : z₀ ∈ setOfLeNorm 3
    · rw [Set.indicator_of_mem h3]
      calc coshWeightENNReal z₀ * ∫⁻ z in ball z₀ (1 / 2), F z ≤ coshWeightENNReal z₀ * (K * ∫⁻ x in ball z₀ 1, G x) := by
            gcongr; exact h z₀ h3
        _ = _ := by ring
    · rw [Set.indicator_of_notMem h3]; simp
  let Ψ : ℂ → ℂ → ℝ≥0∞ := fun x z₀ => (setOfLeNorm 3).indicator coshWeightENNReal z₀ * (ball z₀ 1).indicator G x
  have s4 : ∫⁻ z₀, (setOfLeNorm 3).indicator coshWeightENNReal z₀ * ∫⁻ x in ball z₀ 1, G x = ∫⁻ x, ∫⁻ z₀, Ψ x z₀ := by
    rw [lintegral_lintegral_swap (measurable_indicator_mul_indicator_ball hG 1).aemeasurable]
    congr 1; funext z₀
    simp only [Ψ]
    rw [lintegral_const_mul _ (hG.indicator measurableSet_ball), lintegral_indicator measurableSet_ball]
  have s5 : ∀ x, ∫⁻ z₀, Ψ x z₀ ≤ E * B₂ * (setOfLeNorm 2).indicator (fun x => coshWeightENNReal x * G x) x := by
    intro x
    have hb : B₂ = volume (ball x 1) := (Measure.addHaar_ball_center volume x 1).symm
    by_cases h2 : x ∈ setOfLeNorm 2
    · rw [Set.indicator_of_mem h2, hb]
      calc ∫⁻ z₀, Ψ x z₀ ≤ ∫⁻ z₀, (ball x 1).indicator (fun _ => E * coshWeightENNReal x * G x) z₀ := by
            apply lintegral_mono; intro z₀
            by_cases hb1 : z₀ ∈ ball x 1
            · rw [Set.indicator_of_mem hb1]
              simp only [Ψ]
              have a1 : (setOfLeNorm 3).indicator coshWeightENNReal z₀ ≤ E * coshWeightENNReal x :=
                (Set.indicator_le_self _ _ _).trans (coshWeightENNReal_le_of_dist_lt_one (by rw [mem_ball] at hb1; exact hb1))
              have a2 : (ball z₀ 1).indicator G x ≤ G x := Set.indicator_le_self _ _ _
              exact mul_le_mul' a1 a2
            · have : x ∉ ball z₀ 1 := by rw [mem_ball, dist_comm]; exact hb1
              simp only [Ψ, Set.indicator_of_notMem this, mul_zero]; exact bot_le
        _ = E * coshWeightENNReal x * G x * volume (ball x 1) := by rw [lintegral_indicator_const measurableSet_ball]
        _ = _ := by ring
    · rw [Set.indicator_of_notMem h2, mul_zero]
      have : ∀ z₀, Ψ x z₀ = 0 := by
        intro z₀
        simp only [Ψ]
        by_cases h3 : z₀ ∈ setOfLeNorm 3
        · have : x ∉ ball z₀ 1 := by
            intro hx; apply h2; show 2 ≤ ‖x‖
            have h3' : 3 ≤ ‖z₀‖ := h3
            rw [mem_ball, dist_eq_norm, norm_sub_rev] at hx
            have := norm_sub_norm_le z₀ x
            linarith
          rw [Set.indicator_of_notMem this, mul_zero]
        · rw [Set.indicator_of_notMem h3, zero_mul]
      simp [this]
  have hlint : ∫⁻ x, ∫⁻ z₀, Ψ x z₀ ≤ E * B₂ * ∫⁻ x in setOfLeNorm 2, coshWeightENNReal x * G x := by
    calc _ ≤ ∫⁻ x, E * B₂ * (setOfLeNorm 2).indicator (fun x => coshWeightENNReal x * G x) x := lintegral_mono s5
      _ = _ := by rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top hEt hB₂t), lintegral_indicator (measurableSet_setOfLeNorm 2)]
  have total : (∫⁻ z in setOfLeNorm 4, coshWeightENNReal z * F z) * B₁ < ⊤ := by
    calc (∫⁻ z in setOfLeNorm 4, coshWeightENNReal z * F z) * B₁ ≤ E * ∫⁻ z₀, ∫⁻ z, Φ z z₀ := s2
      _ ≤ E * ∫⁻ z₀, K * ((setOfLeNorm 3).indicator coshWeightENNReal z₀ * ∫⁻ x in ball z₀ 1, G x) := by
          gcongr with z₀; exact s3 z₀
      _ = E * (K * ∫⁻ x, ∫⁻ z₀, Ψ x z₀) := by rw [lintegral_const_mul' _ _ hK, s4]
      _ ≤ E * (K * (E * B₂ * ∫⁻ x in setOfLeNorm 2, coshWeightENNReal x * G x)) := by gcongr
      _ < ⊤ := ENNReal.mul_lt_top hEt.lt_top (ENNReal.mul_lt_top hK.lt_top
          (ENNReal.mul_lt_top (ENNReal.mul_lt_top hEt.lt_top hB₂t.lt_top) hfin))
  exact ENNReal.lt_top_of_mul_ne_top_left total.ne hB₁0

end DerivativeBoundsAwayFromOrigin
end MonopoleEquations
