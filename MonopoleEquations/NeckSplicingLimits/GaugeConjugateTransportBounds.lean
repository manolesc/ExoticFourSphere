import MonopoleEquations.NeckSplicingLimits.SegmentTransportConvergence
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace NeckTransportEstimates
variable {r s : ℕ}

theorem norm_gauge_conj_segmentParallelTransport_sub_one_le [Fact SegmentTransportProperties] {σ : RealFourSpace → GaugeAmbientAlgebra r s} {A : GaugePotential r s} {O : Set RealFourSpace} (hO : IsOpen O)
    (hσ : IsSmoothUnitaryOn σ O) {x y z : RealFourSpace} (hs : segment ℝ x y ⊆ O) (hA : ContinuousOn A (segment ℝ x y))
    (hσA : ContinuousOn (gaugeTransform Frame.flat σ A) (segment ℝ x y)) {θ a b C η : ℝ} (hθ : 0 < θ)
    (ha : 0 < a) (hη : 0 ≤ η) (hr : ∀ t ∈ Icc (0 : ℝ) 1, a ≤ ‖x + t • (y - x) - z‖)
    (hI : (∫ t in (0 : ℝ)..1, ‖y - x‖ * (neckWeight θ a b ‖x + t • (y - x) - z‖ / ‖x + t • (y - x) - z‖)) ≤ C)
    (hbd : ∀ t ∈ Icc (0 : ℝ) 1, ‖gaugeTransform Frame.flat σ A (x + t • (y - x))‖ ≤
      η * neckWeight θ a b ‖x + t • (y - x) - z‖ / ‖x + t • (y - x) - z‖) :
    ‖σ x * segmentParallelTransport A y x * star (σ y) - 1‖ ≤ 2 * (η * C) := by
  have hsym : segment ℝ y x = segment ℝ x y := segment_symm ℝ y x
  have hg := segmentParallelTransport_gaugeTransform A y x (hsym ▸ hA) O σ hO (hsym ▸ hs) hσ
  have hc := norm_segmentParallelTransport_sub_le (gaugeTransform Frame.flat σ A) 0 y x (hsym ▸ hσA) continuousOn_const
  rw [← hg, ← segmentParallelTransport_zero (r := r) (s := s) y x]
  refine hc.trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  simp only [Pi.zero_apply, sub_zero]
  have hpath : ∀ t : ℝ, y + (1 - t) • (x - y) = x + t • (y - x) := fun t => by module
  have e1 := intervalIntegral.integral_comp_sub_left
    (fun t => ‖x - y‖ * ‖gaugeTransform Frame.flat σ A (y + t • (x - y))‖) (a := 0) (b := 1) 1
  simp only [sub_zero, sub_self, hpath] at e1
  rw [← e1]
  have hmaps : MapsTo (fun t : ℝ => x + t • (y - x)) (Icc 0 1) (segment ℝ x y) :=
    fun t ht => add_smul_sub_mem_segment ht
  have hrc : Continuous (fun t : ℝ => ‖x + t • (y - x) - z‖) := by fun_prop
  have hr0 : ∀ t ∈ Icc (0 : ℝ) 1, ‖x + t • (y - x) - z‖ ≠ 0 := fun t ht => (lt_of_lt_of_le ha (hr t ht)).ne'
  have hG : ContinuousOn (fun t : ℝ => ‖x - y‖ * ‖gaugeTransform Frame.flat σ A (x + t • (y - x))‖) (Icc 0 1) :=
    continuousOn_const.mul ((hσA.comp (by fun_prop : Continuous fun t : ℝ => x + t • (y - x)).continuousOn
      hmaps).norm)
  have hH : ContinuousOn (fun t : ℝ => η * (‖y - x‖ * (neckWeight θ a b ‖x + t • (y - x) - z‖ /
      ‖x + t • (y - x) - z‖))) (Icc 0 1) := by
    unfold neckWeight
    refine continuousOn_const.mul (continuousOn_const.mul (ContinuousOn.div ?_ hrc.continuousOn hr0))
    refine ContinuousOn.add ?_ ?_
    · exact (continuousOn_const.div hrc.continuousOn hr0).rpow_const (fun _ _ => Or.inr hθ.le)
    · exact (hrc.continuousOn.div_const b).rpow_const (fun _ _ => Or.inr hθ.le)
  have hmono := intervalIntegral.integral_mono_on zero_le_one
    (hG.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
    (hH.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
    (fun t ht => by
      rw [norm_sub_rev x y]
      have := hbd t ht
      rw [mul_div_assoc] at this
      calc ‖y - x‖ * ‖gaugeTransform Frame.flat σ A (x + t • (y - x))‖
          ≤ ‖y - x‖ * (η * (neckWeight θ a b ‖x + t • (y - x) - z‖ / ‖x + t • (y - x) - z‖)) := by gcongr
        _ = _ := by ring)
  refine hmono.trans ?_
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left hI hη

theorem exists_pos_mul_add_le_norm_smul_add_smul {a₀ b₀ : RealFourSpace} (hb : b₀ ≠ 0) (h : ∀ σ : ℝ, 0 ≤ σ → a₀ + σ • b₀ ≠ 0) :
    ∃ m > 0, ∀ α β : ℝ, 0 ≤ α → 0 ≤ β → m * (α + β) ≤ ‖α • a₀ + β • b₀‖ := by
  set f : ℝ → ℝ := fun t => ‖t • a₀ + (1 - t) • b₀‖
  have hf : ContinuousOn f (Icc 0 1) := by fun_prop
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one) hf
  have hpos : 0 < f t₀ := by
    apply norm_pos_iff.2
    rcases eq_or_lt_of_le ht₀.1 with h0 | h0
    · rw [← h0]; simpa using hb
    · intro hc
      apply h ((1 - t₀) / t₀) (div_nonneg (by linarith [ht₀.2]) h0.le)
      have : t₀ • (a₀ + ((1 - t₀) / t₀) • b₀) = 0 := by
        rw [smul_add, smul_smul, mul_div_cancel₀ _ h0.ne']; exact hc
      exact (smul_eq_zero.1 this).resolve_left h0.ne'
  refine ⟨f t₀, hpos, fun α β hα hβ => ?_⟩
  rcases eq_or_lt_of_le (add_nonneg hα hβ) with hs | hs
  · rw [← hs, mul_zero]; exact norm_nonneg _
  · set t := α / (α + β)
    have ht : t ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hα hs.le, div_le_one_of_le₀ (by linarith) hs.le⟩
    have e : α • a₀ + β • b₀ = (α + β) • (t • a₀ + (1 - t) • b₀) := by
      have e1 : (α + β) * t = α := by simp only [t]; field_simp
      have e2 : (α + β) * (1 - t) = β := by simp only [t]; field_simp; ring
      rw [smul_add, smul_smul, smul_smul, e1, e2]
    rw [e, norm_smul, Real.norm_of_nonneg hs.le]
    have := isMinOn_iff.1 hmin t ht
    nlinarith

theorem norm_smul_add_smul_bounds_of_norm_sub_le {a₀ b₀ a b : RealFourSpace} {m ε : ℝ}
    (hm : ∀ α β : ℝ, 0 ≤ α → 0 ≤ β → m * (α + β) ≤ ‖α • a₀ + β • b₀‖) (ha : ‖a - a₀‖ ≤ ε)
    (hb : ‖b - b₀‖ ≤ ε) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    (m - ε) * (α + β) ≤ ‖α • a + β • b‖ ∧ ‖α • a + β • b‖ ≤ α * ‖a‖ + β * ‖b‖ ∧
      α * ‖a‖ + β * ‖b‖ ≤ (‖a₀‖ + ‖b₀‖ + ε) * (α + β) ∧ ‖a‖ ≤ ‖a₀‖ + ε ∧ ‖a₀‖ - ε ≤ ‖a‖ ∧
      ‖b‖ ≤ ‖b₀‖ + ε ∧ ‖b₀‖ - ε ≤ ‖b‖ := by
  have e : α • a + β • b = (α • a₀ + β • b₀) + (α • (a - a₀) + β • (b - b₀)) := by module
  have h2 : ‖α • (a - a₀) + β • (b - b₀)‖ ≤ α * ε + β * ε := by
    calc _ ≤ ‖α • (a - a₀)‖ + ‖β • (b - b₀)‖ := norm_add_le _ _
      _ = α * ‖a - a₀‖ + β * ‖b - b₀‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ]
      _ ≤ _ := by gcongr
  have na1 : ‖a‖ ≤ ‖a₀‖ + ε := by
    have := norm_le_norm_add_norm_sub' a a₀; rw [norm_sub_rev] at this
    linarith [norm_sub_rev a a₀]
  have na2 : ‖a₀‖ - ε ≤ ‖a‖ := by
    have := norm_sub_norm_le a₀ a; rw [norm_sub_rev] at this; linarith
  have nb1 : ‖b‖ ≤ ‖b₀‖ + ε := by
    have := norm_le_norm_add_norm_sub' b b₀; rw [norm_sub_rev] at this
    linarith [norm_sub_rev b b₀]
  have nb2 : ‖b₀‖ - ε ≤ ‖b‖ := by
    have := norm_sub_norm_le b₀ b; rw [norm_sub_rev] at this; linarith
  refine ⟨?_, ?_, ?_, na1, na2, nb1, nb2⟩
  · rw [e]
    have := norm_sub_norm_le (α • a₀ + β • b₀) (-(α • (a - a₀) + β • (b - b₀)))
    rw [sub_neg_eq_add, norm_neg] at this
    have := hm α β hα hβ
    nlinarith
  · calc _ ≤ ‖α • a‖ + ‖β • b‖ := norm_add_le _ _
      _ = _ := by rw [norm_smul, norm_smul, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ]
  · have : α * ‖a‖ ≤ α * (‖a₀‖ + ‖b₀‖ + ε) := by
      apply mul_le_mul_of_nonneg_left _ hα; linarith [norm_nonneg b₀]
    have : β * ‖b‖ ≤ β * (‖a₀‖ + ‖b₀‖ + ε) := by
      apply mul_le_mul_of_nonneg_left _ hβ; linarith [norm_nonneg a₀]
    nlinarith

end NeckTransportEstimates
end MonopoleEquations
