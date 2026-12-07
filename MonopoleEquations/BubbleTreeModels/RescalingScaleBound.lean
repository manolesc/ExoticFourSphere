import MonopoleEquations.BubbleTreeModels.RescaledPairing
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace EnergyConcentrationRescaling

theorem continuous_mul_of_tsupport_subset {φ g : RealFourSpace → ℝ} {O : Set RealFourSpace} (hO : IsOpen O) (hφ : Continuous φ)
    (hs : tsupport φ ⊆ O) (hg : ContinuousOn g O) : Continuous fun x => φ x * g x := by
  rw [continuous_iff_continuousAt]; intro x
  by_cases hx : x ∈ O
  · exact hφ.continuousAt.mul (hg.continuousAt (hO.mem_nhds hx))
  · have h0 : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 (fun h => hx (hs h))
    have h1 : (fun _ => (0 : ℝ)) =ᶠ[𝓝 x] fun x => φ x * g x := h0.mono fun y hy => by simp [hy]
    exact continuousAt_const.congr h1

theorem bumpMul_nonneg {h : RealFourSpace → ℝ} (hh : ∀ w, 0 ≤ h w) (w : RealFourSpace) : 0 ≤ bumpMul h w :=
  mul_nonneg (unitBallBump_nonneg w) (hh w)

theorem rescaledPairing_bumpMul_nonneg {f : RealFourSpace → ℝ} (hf0 : 0 ≤ f) (L : RealFourSpace →L[ℝ] RealFourSpace) (y : RealFourSpace) (μ : ℝ) {h : RealFourSpace → ℝ}
    (hh : ∀ w, 0 ≤ h w) : 0 ≤ rescaledPairing f L y μ (bumpMul h) :=
  integral_nonneg fun u => mul_nonneg (bumpMul_nonneg hh _) (hf0 u)

theorem rescaledPairing_norm_sub_sq_le {f : RealFourSpace → ℝ} (hf : Integrable f) (hf0 : 0 ≤ f) (L : RealFourSpace →L[ℝ] RealFourSpace) (y : RealFourSpace) (μ : ℝ) (c : RealFourSpace) :
    rescaledPairing f L y μ (bumpMul fun w => ‖w - c‖ ^ 2) ≤ (2 + ‖c‖) ^ 2 * rescaledPairing f L y μ (bumpMul fun _ => 1) := by
  unfold rescaledPairing
  rw [← integral_const_mul]
  refine integral_mono (integrable_bumpMul_comp_mul hf L y μ (by fun_prop)) ((integrable_bumpMul_comp_mul hf L y μ continuous_const).const_mul _) fun u => ?_
  set w := μ⁻¹ • L.inverse (u - y)
  simp only [bumpMul]
  by_cases hb : unitBallBump w = 0
  · simp [hb]
  · have h2 := norm_le_two_of_unitBallBump_ne_zero hb
    have h3 : ‖w - c‖ ≤ 2 + ‖c‖ := (norm_sub_le _ _).trans (by linarith)
    have h4 : ‖w - c‖ ^ 2 ≤ (2 + ‖c‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
    have := hf0 u
    have := unitBallBump_nonneg w
    nlinarith [mul_le_mul_of_nonneg_left h4 (mul_nonneg (unitBallBump_nonneg w) (hf0 u))]

theorem apply_inverse_of_isInvertible {L : RealFourSpace →L[ℝ] RealFourSpace} (hL : L.IsInvertible) (v : RealFourSpace) : L (L.inverse v) = v := by
  obtain ⟨Le, rfl⟩ := hL
  rw [ContinuousLinearMap.inverse_equiv]; simp

theorem rescaledPairing_one_le {f : RealFourSpace → ℝ} (hf : Integrable f) (hf0 : 0 ≤ f) {F : ℝ} (hF : ∀ u, f u ≤ F)
    {L : RealFourSpace →L[ℝ] RealFourSpace} (hL : L.IsInvertible) {μ : ℝ} (hμ : 0 < μ) (y : RealFourSpace) :
    rescaledPairing f L y μ (bumpMul fun _ => 1) ≤ F * ((2 * μ * ‖L‖) ^ 4 * volume.real (ball (0 : RealFourSpace) 1)) := by
  have hF0 : 0 ≤ F := (hf0 0).trans (hF 0)
  set r := 2 * μ * ‖L‖ with hr_def
  have hr : 0 ≤ r := by positivity
  have key : ∀ u, bumpMul (fun _ => 1) (μ⁻¹ • L.inverse (u - y)) * f u ≤ (closedBall y r).indicator (fun _ => F) u := by
    intro u
    by_cases h : bumpMul (fun _ => (1 : ℝ)) (μ⁻¹ • L.inverse (u - y)) = 0
    · rw [h, zero_mul]; exact indicator_nonneg (fun _ _ => hF0) _
    · have h2 := norm_le_two_of_bumpMul_ne_zero h
      have hu : u ∈ closedBall y r := by
        rw [mem_closedBall, dist_eq_norm]
        have e1 : u - y = μ • L (μ⁻¹ • L.inverse (u - y)) := by
          rw [map_smul, apply_inverse_of_isInvertible hL, smul_smul, mul_inv_cancel₀ hμ.ne', one_smul]
        rw [e1, norm_smul, Real.norm_of_nonneg hμ.le]
        calc μ * ‖L (μ⁻¹ • L.inverse (u - y))‖ ≤ μ * (‖L‖ * 2) :=
              mul_le_mul_of_nonneg_left ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))) hμ.le
          _ = r := by rw [hr_def]; ring
      rw [indicator_of_mem hu]
      have hb1 : bumpMul (fun _ => (1 : ℝ)) (μ⁻¹ • L.inverse (u - y)) ≤ 1 := by simp [bumpMul, unitBallBump_le_one]
      calc _ ≤ 1 * f u := mul_le_mul_of_nonneg_right hb1 (hf0 u)
        _ ≤ F := by simpa using hF u
  have hint : Integrable ((closedBall y r).indicator fun _ => F) :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const (measure_closedBall_lt_top).ne)
  calc rescaledPairing f L y μ (bumpMul fun _ => 1) ≤ ∫ u, (closedBall y r).indicator (fun _ => F) u :=
        integral_mono (integrable_bumpMul_comp_mul hf L y μ continuous_const) hint key
    _ = volume.real (closedBall y r) * F := by
        rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul]
    _ = F * (r ^ 4 * volume.real (ball (0 : RealFourSpace) 1)) := by
        rw [Measure.real, Measure.addHaar_closedBall _ _ hr, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (pow_nonneg hr _), Measure.real]
        ring

theorem exists_inv_le_scale_of_le_massWeightedVariance {f : RealFourSpace → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (hf0 : 0 ≤ f)
    (e : RealFourSpace → RealFourSpace →L[ℝ] RealFourSpace) (K : Set RealFourSpace) (hK : ∀ y ∈ K, (e y).IsInvertible) {B : ℝ}
    (hB : ∀ y ∈ K, ‖e y‖ ≤ B) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R₀ : ℝ, 1 < R₀ ∧ ∀ y ∈ K, ∀ μ, 0 < μ → δ ≤ massWeightedVariance f (e y) y μ → R₀⁻¹ ≤ μ := by
  obtain ⟨F, hF⟩ := hf.bounded_above_of_compact_support hfc
  have hfi : Integrable f := hf.integrable_of_hasCompactSupport hfc
  have hF' : ∀ u, f u ≤ F := fun u => (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hF u)
  have hF0 : 0 ≤ F := (hf0 0).trans (hF' 0)
  set vB := volume.real (ball (0 : RealFourSpace) 1)
  have hV₁_nonneg : 0 ≤ vB := measureReal_nonneg
  set B' := max B 0
  set Cs := F * ((2 * B') ^ 4 * vB)
  have hCs : 0 ≤ Cs := by positivity
  set R₀ := max 2 ((4 * Cs ^ 2 + 1) / δ)
  refine ⟨R₀, by simp [R₀], ?_⟩
  intro y hy μ hμ hsp
  by_contra hlt
  push Not at hlt
  have hR2 : (2 : ℝ) ≤ R₀ := le_max_left _ _
  have hRp : 0 < R₀ := by linarith
  have hμ1 : μ ≤ 1 := by
    have : R₀⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ hRp (by norm_num)]; linarith
    linarith
  have hμδ : μ * (4 * Cs ^ 2 + 1) < δ := by
    have h1 : (4 * Cs ^ 2 + 1) / δ ≤ R₀ := le_max_right _ _
    have h2 : μ * R₀ < 1 := by
      have := mul_lt_mul_of_pos_right hlt hRp
      rwa [inv_mul_cancel₀ hRp.ne'] at this
    have h3 : μ * ((4 * Cs ^ 2 + 1) / δ) ≤ μ * R₀ := mul_le_mul_of_nonneg_left h1 hμ.le
    have h4 : μ * ((4 * Cs ^ 2 + 1) / δ) < 1 := lt_of_le_of_lt h3 h2
    rw [mul_div_assoc', div_lt_one hδ] at h4
    exact h4
  have P0 := rescaledPairing_bumpMul_nonneg hf0 (e y) y μ (h := fun _ => 1) (fun _ => zero_le_one)
  have P1 : rescaledPairing f (e y) y μ (bumpMul fun _ => 1) ≤ Cs * μ ^ 4 := by
    refine (rescaledPairing_one_le hfi hf0 hF' (hK y hy) hμ y).trans ?_
    have hn : ‖e y‖ ≤ B' := (hB y hy).trans (le_max_left _ _)
    have : (2 * μ * ‖e y‖) ^ 4 ≤ (2 * B') ^ 4 * μ ^ 4 := by
      rw [← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      nlinarith [norm_nonneg (e y)]
    calc F * ((2 * μ * ‖e y‖) ^ 4 * vB) ≤ F * ((2 * B') ^ 4 * μ ^ 4 * vB) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this hV₁_nonneg) hF0
      _ = Cs * μ ^ 4 := by ring
  have hsq := rescaledPairing_norm_sub_sq_le hfi hf0 (e y) y μ 0
  have S := massWeightedVariance_le hfi (e y) y μ 0
  simp only [norm_zero, add_zero] at hsq
  have hμ8 : μ ^ 8 ≤ μ := by
    calc μ ^ 8 ≤ μ ^ 1 := pow_le_pow_of_le_one hμ.le hμ1 (by norm_num)
      _ = μ := pow_one μ
  have Q : massWeightedVariance f (e y) y μ ≤ 4 * Cs ^ 2 * μ ^ 8 := by
    have hq0 : 0 ≤ rescaledPairing f (e y) y μ (bumpMul fun w => ‖w - 0‖ ^ 2) :=
      rescaledPairing_bumpMul_nonneg hf0 (e y) y μ (fun _ => sq_nonneg _)
    calc massWeightedVariance f (e y) y μ ≤ _ := S
      _ ≤ rescaledPairing f (e y) y μ (bumpMul fun _ => 1) * (4 * rescaledPairing f (e y) y μ (bumpMul fun _ => 1)) := by
          apply mul_le_mul_of_nonneg_left _ P0; norm_num at hsq ⊢; linarith
      _ ≤ (Cs * μ ^ 4) * (4 * (Cs * μ ^ 4)) := by
          apply mul_le_mul P1 (by linarith) (by linarith) (by positivity)
      _ = 4 * Cs ^ 2 * μ ^ 8 := by ring
  nlinarith [mul_le_mul_of_nonneg_left hμ8 (by positivity : (0 : ℝ) ≤ 4 * Cs ^ 2)]

end EnergyConcentrationRescaling
end MonopoleEquations
