import MonopoleEquations.NeckSplicingLimits.IntegralDifferenceEstimate
open scoped Topology
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BubbleTreeConcentration
variable {ι : Type}

lemma tendsto_integral_rescaled_mul (l : Filter ι) (f : ι → RealFourSpace → ℝ) (y : ι → RealFourSpace) (μ : ι → ℝ) (hμ : ∀ n, 0 < μ n)
    (M Mi : ι → RealFourSpace →L[ℝ] RealFourSpace) (M₀ Mi₀ : RealFourSpace →L[ℝ] RealFourSpace) (hM : Tendsto M l (𝓝 M₀))
    (hMi : Tendsto Mi l (𝓝 Mi₀)) (hev : ∀ᶠ n in l, ∀ x, M n (Mi n x) = x)
    (p : ι → RealFourSpace) (a : RealFourSpace) (m B : ℝ) (ha : Tendsto (fun n => (μ n)⁻¹ • (p n - y n)) l (𝓝 a))
    (hloc : ∀ η > 0, ∀ R > 0, ∃ r : ι → ℝ, (∀ ε > 0, ∀ᶠ n in l, r n ≤ ε * μ n) ∧ ∀ᶠ n in l,
      IntegrableOn (f n) (closedBall (p n) (r n)) ∧ IntegrableOn (f n) (ball (y n) (R * μ n)) ∧
      |(∫ x in closedBall (p n) (r n), f n x) - m| ≤ η ∧
      (∫ x in closedBall (p n) (r n), |f n x|) ≤ B ∧
      (∫ x in ball (y n) (R * μ n) \ closedBall (p n) (r n), |f n x|) ≤ η)
    (φ : RealFourSpace → ℝ) (hφ : Continuous φ) (hφs : HasCompactSupport φ) :
    Tendsto (fun n => ∫ x, φ (Mi n ((μ n)⁻¹ • (x - y n))) * f n x) l (𝓝 (m * φ (Mi₀ a))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨Φ, hΦ⟩ := hφ.bounded_above_of_compact_support hφs
  have hΦ' : ∀ x, |φ x| ≤ Φ := fun x => by simpa [Real.norm_eq_abs] using hΦ x
  have hΦ0 : 0 ≤ Φ := le_trans (abs_nonneg _) (hΦ' 0)
  obtain ⟨R0, hR0⟩ := hφs.isCompact.isBounded.subset_closedBall 0
  set R : ℝ := (‖M₀‖ + 1) * (|R0| + 1) with hRdef
  have hR : 0 < R := by positivity
  set η : ℝ := ε / (4 * (Φ + 1)) with hηdef
  have hη : 0 < η := by positivity
  set ε' : ℝ := ε / (4 * (|B| + 1)) with hε'def
  have hε' : 0 < ε' := by positivity
  obtain ⟨d, hd, hud⟩ := Metric.uniformContinuous_iff.mp
    (hφs.uniformContinuous_of_continuous hφ) ε' hε'
  obtain ⟨r, hr, hev2⟩ := hloc η hη R hR
  have E1 : ∀ᶠ n in l, ‖M n‖ < ‖M₀‖ + 1 :=
    hM.norm.eventually (gt_mem_nhds (by linarith))
  have E2 : ∀ᶠ n in l, ‖Mi n‖ < ‖Mi₀‖ + 1 :=
    hMi.norm.eventually (gt_mem_nhds (by linarith))
  have hT : Tendsto (fun n => Mi n ((μ n)⁻¹ • (p n - y n))) l (𝓝 (Mi₀ a)) :=
    (isBoundedBilinearMap_apply.continuous.tendsto (Mi₀, a)).comp (hMi.prodMk_nhds ha)
  have E3 : ∀ᶠ n in l, dist (Mi n ((μ n)⁻¹ • (p n - y n))) (Mi₀ a) < d / 2 :=
    (Metric.tendsto_nhds.mp hT) (d / 2) (by positivity)
  have E4' := hr (d / (2 * (‖Mi₀‖ + 1))) (by positivity)
  filter_upwards [E1, E2, E3, E4', hev, hev2] with n h1 h2 h3 h4 h5 h6
  obtain ⟨i1, i2, j1, j2, j3⟩ := h6
  rw [Real.dist_eq]
  have hest := abs_integral_mul_sub_le (closedBall (p n) (r n)) (ball (y n) (R * μ n)) isClosed_closedBall
    (fun x => φ (Mi n ((μ n)⁻¹ • (x - y n)))) (f n) (by fun_prop) Φ (φ (Mi₀ a)) m B η ε'
    (fun x => hΦ' _) ?_ i1 i2 ?_ j1 j2 j3 hε'.le
  · refine lt_of_le_of_lt hest ?_
    have a1 : ε' * B ≤ ε' * |B| := mul_le_mul_of_nonneg_left (le_abs_self B) hε'.le
    have a2 : ε' * |B| < ε / 4 := by
      rw [hε'def, div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [abs_nonneg B]
    have a3 : |φ (Mi₀ a)| * η ≤ Φ * η := mul_le_mul_of_nonneg_right (hΦ' _) hη.le
    have a4 : Φ * η < ε / 4 := by
      rw [hηdef, mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  · intro x hx
    by_contra hne
    have hmem : Mi n ((μ n)⁻¹ • (x - y n)) ∈ closedBall (0 : RealFourSpace) R0 :=
      hR0 (subset_tsupport _ hne)
    rw [mem_closedBall_zero_iff] at hmem
    have hxy : x - y n = μ n • M n (Mi n ((μ n)⁻¹ • (x - y n))) := by
      rw [h5, smul_smul, mul_inv_cancel₀ (hμ n).ne', one_smul]
    apply hx
    rw [mem_ball, dist_eq_norm, hxy, norm_smul, Real.norm_eq_abs, abs_of_pos (hμ n)]
    have b1 := (M n).le_opNorm (Mi n ((μ n)⁻¹ • (x - y n)))
    have b2 : ‖M n‖ * ‖Mi n ((μ n)⁻¹ • (x - y n))‖ ≤ (‖M₀‖ + 1) * |R0| :=
      mul_le_mul h1.le (hmem.trans (le_abs_self _)) (norm_nonneg _) (by positivity)
    have b3 : (‖M₀‖ + 1) * |R0| < R := by
      rw [hRdef]; nlinarith [norm_nonneg M₀, abs_nonneg R0]
    have := hμ n
    calc μ n * ‖M n (Mi n ((μ n)⁻¹ • (x - y n)))‖ ≤ μ n * ((‖M₀‖ + 1) * |R0|) :=
          mul_le_mul_of_nonneg_left (b1.trans b2) this.le
      _ < μ n * R := mul_lt_mul_of_pos_left b3 this
      _ = R * μ n := mul_comm _ _
  · intro x hx
    rw [mem_closedBall, dist_eq_norm] at hx
    have hsplit : Mi n ((μ n)⁻¹ • (x - y n)) =
        Mi n ((μ n)⁻¹ • (x - p n)) + Mi n ((μ n)⁻¹ • (p n - y n)) := by
      rw [← map_add, ← smul_add]; congr 2; abel
    have c1 : ‖Mi n ((μ n)⁻¹ • (x - p n))‖ ≤ d / 2 := by
      have hμn := hμ n
      have k0 : ‖x - p n‖ ≤ d / (2 * (‖Mi₀‖ + 1)) * μ n := hx.trans h4
      have hK : 0 < ‖Mi₀‖ + 1 := by positivity
      calc ‖Mi n ((μ n)⁻¹ • (x - p n))‖ ≤ ‖Mi n‖ * ‖(μ n)⁻¹ • (x - p n)‖ := (Mi n).le_opNorm _
        _ = ‖Mi n‖ * ((μ n)⁻¹ * ‖x - p n‖) := by
            rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hμn]
        _ ≤ (‖Mi₀‖ + 1) * ((μ n)⁻¹ * (d / (2 * (‖Mi₀‖ + 1)) * μ n)) :=
            mul_le_mul h2.le (mul_le_mul_of_nonneg_left k0 (inv_nonneg.mpr hμn.le))
              (by positivity) hK.le
        _ = d / 2 := by field_simp
    have : dist (Mi n ((μ n)⁻¹ • (x - y n))) (Mi₀ a) < d := by
      rw [hsplit, dist_eq_norm]
      rw [dist_eq_norm] at h3
      calc ‖Mi n ((μ n)⁻¹ • (x - p n)) + Mi n ((μ n)⁻¹ • (p n - y n)) - Mi₀ a‖
          ≤ ‖Mi n ((μ n)⁻¹ • (x - p n))‖ + ‖Mi n ((μ n)⁻¹ • (p n - y n)) - Mi₀ a‖ := by
            rw [add_sub_assoc]; exact norm_add_le _ _
        _ < d := by linarith
    have := hud this
    rw [Real.dist_eq] at this
    exact this.le

theorem exists_tendsto_integral_affineRescale (l : Filter ι) (f : ι → RealFourSpace → ℝ) (y : ι → RealFourSpace) (μ : ι → ℝ) (M : ι → RealFourSpace →L[ℝ] RealFourSpace)
    (x₀ : RealFourSpace) (M₀ : RealFourSpace →L[ℝ] RealFourSpace) (hS : ShrinkingAffineChart l y μ M x₀ M₀) (hL : ConcentratesNear l f y μ) :
    ∃ (c : ℝ) (w : RealFourSpace), ∀ φ : RealFourSpace → ℝ, Continuous φ → HasCompactSupport φ →
      Tendsto (fun n => ∫ x, φ x * (μ n ^ 4 * f n (affineRescale (y n) (μ n) (M n) x))) l (𝓝 (c * φ w)) := by
  obtain ⟨p, a, m, B, ha, hloc⟩ := hL
  obtain ⟨hMi, hev⟩ := tendsto_ringInverse_of_isInvertible l M M₀ hS.tendsto_linearPart hS.isInvertible_limitLinearPart
  refine ⟨|M₀.det|⁻¹ * m, Ring.inverse M₀ a, fun φ hφ hφs => ?_⟩
  have hJ := tendsto_integral_rescaled_mul l f y μ hS.scale_pos M (fun n => Ring.inverse (M n)) M₀ (Ring.inverse M₀) hS.tendsto_linearPart hMi
    (hev.mono fun n h x => (h x).1) p a m B ha hloc φ hφ hφs
  have hd0 := (ContinuousLinearMap.continuous_det.tendsto M₀).comp hS.tendsto_linearPart
  have hdet : Tendsto (fun n => |(M n).det|⁻¹) l (𝓝 |M₀.det|⁻¹) :=
    hd0.abs.inv₀ (abs_ne_zero.mpr (det_ne_zero_of_isInvertible hS.isInvertible_limitLinearPart))
  have := hdet.mul hJ
  rw [mul_assoc]
  refine this.congr' ?_
  filter_upwards [hev, hd0.eventually_ne (det_ne_zero_of_isInvertible hS.isInvertible_limitLinearPart)] with n hn hdn
  rw [integral_eq_mul_integral_affineRescale (y n) (μ n) (M n) (Ring.inverse (M n)) (hS.scale_pos n) (fun x => (hn x).1)
    (fun x => (hn x).2)]
  have hx : ∀ x, φ (Ring.inverse (M n) ((μ n)⁻¹ • (affineRescale (y n) (μ n) (M n) x - y n))) *
      f n (affineRescale (y n) (μ n) (M n) x) = φ x * f n (affineRescale (y n) (μ n) (M n) x) := by
    intro x
    simp only [affineRescale, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (hS.scale_pos n).ne', one_smul,
      (hn x).2]
  simp_rw [hx]
  have hx2 : ∀ x, φ x * (μ n ^ 4 * f n (affineRescale (y n) (μ n) (M n) x)) =
      μ n ^ 4 * (φ x * f n (affineRescale (y n) (μ n) (M n) x)) := fun x => by ring
  simp_rw [hx2]
  rw [integral_const_mul]
  have : |(M n).det| ≠ 0 := abs_ne_zero.mpr hdn
  field_simp

end BubbleTreeConcentration
end MonopoleEquations
