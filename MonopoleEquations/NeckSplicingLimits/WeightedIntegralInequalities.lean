import MonopoleEquations.NeckSplicingLimits.BubbleKernelCutoff
import MonopoleEquations.NeckSplicingLimits.BubbleRescalingInequalities
import MonopoleEquations.NeckSplicingLimits.AdjointChiralCodiffOperatorEstimates
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BubbleIntegralEstimates

theorem exists_pos_le_one_mul_le (a : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ t > 0, t ≤ 1 ∧ ∀ s, 0 ≤ s → s ≤ t → a * s ≤ ε := by
  refine ⟨min 1 (ε / (|a| + 1)), by positivity, min_le_left _ _, fun s hs hst => ?_⟩
  have h1 : s ≤ ε / (|a| + 1) := hst.trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at h1
  have := le_abs_self a
  nlinarith [abs_nonneg a]

theorem sq_setIntegral_mul_weight_le {T : Set RealFourSpace} (hT : IsCompact T) {f g w : RealFourSpace → ℝ} (hf : ContinuousOn f T)
    (hg : ContinuousOn g T) (hw : ContinuousOn w T) (h0 : ∀ x, 0 ≤ w x) :
    (∫ x in T, f x * g x * w x) ^ 2 ≤ (∫ x in T, f x ^ 2 * w x) * ∫ x in T, g x ^ 2 * w x :=
  BubbleRescaling.sq_integral_mul_weight_le _ f g w h0 (((hf.pow 2).mul hw).integrableOn_compact hT)
    (((hg.pow 2).mul hw).integrableOn_compact hT) (((hf.mul hg).mul hw).integrableOn_compact hT)

theorem pow_four_setIntegral_mul_weight_le {T : Set RealFourSpace} (hT : IsCompact T) {p b v w : RealFourSpace → ℝ} (hp : ContinuousOn p T)
    (hb : ContinuousOn b T) (hv : ContinuousOn v T) (hw : ContinuousOn w T) (h0 : ∀ x, 0 ≤ w x) :
    (∫ x in T, p x * (b x * v x) * w x) ^ 4 ≤
      (∫ x in T, p x ^ 2 * w x) ^ 2 * ((∫ x in T, b x ^ 4 * w x) * ∫ x in T, v x ^ 4 * w x) := by
  have h1 := sq_setIntegral_mul_weight_le hT hp (hb.mul hv) hw h0
  have h2 := sq_setIntegral_mul_weight_le hT (hb.pow 2) (hv.pow 2) hw h0
  simp only [← pow_mul, Pi.mul_apply, Pi.pow_apply, mul_pow] at h1 h2
  calc (∫ x in T, p x * (b x * v x) * w x) ^ 4 = ((∫ x in T, p x * (b x * v x) * w x) ^ 2) ^ 2 := by ring
    _ ≤ ((∫ x in T, p x ^ 2 * w x) * ∫ x in T, b x ^ 2 * v x ^ 2 * w x) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = (∫ x in T, p x ^ 2 * w x) ^ 2 * (∫ x in T, b x ^ 2 * v x ^ 2 * w x) ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)

theorem setIntegral_mul_le_two_mul {T : Set RealFourSpace} (hT : IsCompact T) {g w : RealFourSpace → ℝ} (hg : ContinuousOn g T)
    (hw : ContinuousOn w T) (hg0 : ∀ x, 0 ≤ g x) (h2 : ∀ x ∈ T, w x ≤ 2) :
    ∫ x in T, g x * w x ≤ 2 * ∫ x in T, g x := by
  rw [← integral_const_mul]
  refine setIntegral_mono_on ((hg.mul hw).integrableOn_compact hT)
    ((continuousOn_const.mul hg).integrableOn_compact hT) hT.measurableSet fun x hx => ?_
  nlinarith [hg0 x, h2 x hx]

theorem add_pow_four_le (a b : ℝ) : (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a + b), sq_nonneg (a ^ 2 - b ^ 2),
    mul_nonneg (sq_nonneg (a - b)) (sq_nonneg (a + b)), sq_nonneg ((a - b) ^ 2)]

theorem pow_four_setIntegral_inner_weight_le {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {Q S : Set RealFourSpace}
    (hQ : IsCompact Q) (hS : IsCompact S) (hSQ : S ⊆ Q) {D u : RealFourSpace → W} {p b w : RealFourSpace → ℝ}
    {δ c C t : ℝ} (hp : ContinuousOn p Q) (hb : ContinuousOn b Q) (hu : ContinuousOn u Q)
    (hw : ContinuousOn w Q) (h0 : ∀ x, 0 ≤ w x) (h2 : ∀ x ∈ Q, w x ≤ 2)
    (hbS : ∀ x, x ∉ S → b x = 0) (hD : ∀ x ∈ Q, ‖D x‖ ≤ δ + c * (p x * b x))
    (hC : ∫ x in S, b x ^ 4 ≤ C) (ht : ∫ x in S, p x ^ 2 ≤ t) :
    (∫ x in Q, ⟪D x, u x⟫ * w x) ^ 4 ≤
      (64 * (∫ _ in Q, (1 : ℝ)) ^ 3 * δ ^ 4 + 64 * c ^ 4 * C * t ^ 2) * ∫ x in Q, ‖u x‖ ^ 4 * w x := by
  set N := ∫ x in Q, ‖u x‖ ^ 4 * w x with hN
  set m := ∫ _ in Q, (1 : ℝ) with hm
  have hN0 : 0 ≤ N := integral_nonneg fun x => mul_nonneg (by positivity) (h0 x)
  have hv := hu.norm
  have c1 : ContinuousOn (fun _ : RealFourSpace => (1 : ℝ)) Q := continuousOn_const
  have i1 : IntegrableOn (fun x => 1 * (1 * ‖u x‖) * w x) Q :=
    ((c1.mul (c1.mul hv)).mul hw).integrableOn_compact hQ
  have i2 : IntegrableOn (fun x => p x * (b x * ‖u x‖) * w x) Q :=
    ((hp.mul (hb.mul hv)).mul hw).integrableOn_compact hQ
  have e2 : ∫ x in Q, p x * (b x * ‖u x‖) * w x = ∫ x in S, p x * (b x * ‖u x‖) * w x :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hQ.measurableSet hSQ fun x hx => by
      simp [hbS x hx.2]
  have k0 : |∫ x in Q, ⟪D x, u x⟫ * w x| ≤
      δ * (∫ x in Q, 1 * (1 * ‖u x‖) * w x) + c * ∫ x in S, p x * (b x * ‖u x‖) * w x := by
    rw [← e2, ← integral_const_mul, ← integral_const_mul, ← integral_add (i1.const_mul _) (i2.const_mul _),
      ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((i1.const_mul _).add (i2.const_mul _)) ?_
    refine (ae_restrict_iff' hQ.measurableSet).2 (Eventually.of_forall fun x hx => ?_)
    rw [norm_mul, Real.norm_of_nonneg (h0 x)]
    calc ‖⟪D x, u x⟫‖ * w x ≤ ‖D x‖ * ‖u x‖ * w x :=
          mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (h0 x)
      _ ≤ (δ + c * (p x * b x)) * ‖u x‖ * w x :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hD x hx) (norm_nonneg _)) (h0 x)
      _ = _ := by ring
  have k1 := pow_four_setIntegral_mul_weight_le hQ c1 c1 hv hw h0
  have k2 := pow_four_setIntegral_mul_weight_le hS (hp.mono hSQ) (hb.mono hSQ) (hv.mono hSQ) (hw.mono hSQ) h0
  have w1 := setIntegral_mul_le_two_mul hQ c1 hw (fun _ => zero_le_one) h2
  have w1' : 0 ≤ ∫ x in Q, 1 * w x := integral_nonneg fun x => mul_nonneg zero_le_one (h0 x)
  have w2 := setIntegral_mul_le_two_mul hS ((hp.mono hSQ).pow 2) (hw.mono hSQ) (fun _ => sq_nonneg _) fun x hx => h2 x (hSQ hx)
  have w2' : 0 ≤ ∫ x in S, p x ^ 2 * w x := integral_nonneg fun x => mul_nonneg (sq_nonneg _) (h0 x)
  have w3 := setIntegral_mul_le_two_mul hS ((hb.mono hSQ).pow 4) (hw.mono hSQ) (fun x => (by positivity : 0 ≤ b x ^ 4))
    fun x hx => h2 x (hSQ hx)
  have w3' : 0 ≤ ∫ x in S, b x ^ 4 * w x := integral_nonneg fun x => mul_nonneg (by positivity) (h0 x)
  have w4 : ∫ x in S, ‖u x‖ ^ 4 * w x ≤ N :=
    setIntegral_mono_set (((hv.pow 4).mul hw).integrableOn_compact hQ)
      (Eventually.of_forall fun x => mul_nonneg (by positivity) (h0 x)) hSQ.eventuallyLE
  have w4' : 0 ≤ ∫ x in S, ‖u x‖ ^ 4 * w x := integral_nonneg fun x => mul_nonneg (by positivity) (h0 x)
  simp only [one_pow, Pi.pow_apply] at k1 w2 w3
  have l1 : (∫ x in Q, 1 * (1 * ‖u x‖) * w x) ^ 4 ≤ (2 * m) ^ 2 * ((2 * m) * N) :=
    k1.trans (by gcongr)
  have l2 : (∫ x in S, p x * (b x * ‖u x‖) * w x) ^ 4 ≤ (2 * t) ^ 2 * ((2 * C) * N) :=
    k2.trans (by
      have : ∫ x in S, p x ^ 2 * w x ≤ 2 * t := by linarith
      have : ∫ x in S, b x ^ 4 * w x ≤ 2 * C := by linarith
      have : 0 ≤ 2 * C := by linarith
      gcongr)
  calc (∫ x in Q, ⟪D x, u x⟫ * w x) ^ 4 = |∫ x in Q, ⟪D x, u x⟫ * w x| ^ 4 :=
        ((by decide : Even 4).pow_abs _).symm
    _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) k0 4
    _ ≤ _ := add_pow_four_le _ _
    _ ≤ 8 * (δ ^ 4 * ((2 * m) ^ 2 * ((2 * m) * N)) + c ^ 4 * ((2 * t) ^ 2 * ((2 * C) * N))) := by
        rw [mul_pow, mul_pow]; gcongr
    _ = _ := by ring

theorem abs_integral_mul_cutoff_weight_sub_le {Z : Set RealFourSpace} (hZ : MeasurableSet Z) {β G f w : RealFourSpace → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hβ : Continuous β) (hQ : HasCompactSupport β) (h01 : ∀ y, 0 ≤ β y ∧ β y ≤ 1)
    (hβZ : ∀ y, β y ≠ 1 → y ∈ Z) (hG : Continuous G) (hf : Integrable f) (hGf : ∀ y, |G y| ≤ f y)
    (hw : ContinuousOn w (tsupport β)) (hw1 : ∀ y ∈ tsupport β, |w y - 1| ≤ ε) :
    |(∫ y in tsupport β, β y * (β y * G y) * w y) - ∫ y, G y| ≤ (∫ y, f y) * ε + ∫ y in Z, f y := by
  have hm : MeasurableSet (tsupport β) := (isClosed_tsupport β).measurableSet
  have iG : Integrable G := hf.mono' hG.aestronglyMeasurable (Eventually.of_forall hGf)
  have i1 : IntegrableOn (fun y => β y * (β y * G y) * w y) (tsupport β) :=
    ((hβ.mul (hβ.mul hG)).continuousOn.mul hw).integrableOn_compact hQ
  rw [← integral_indicator hm, ← integral_indicator hZ, ← integral_mul_const,
    ← integral_sub ((integrable_indicator_iff hm).2 i1) iG,
    ← integral_add (hf.mul_const _) (hf.indicator hZ), ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((hf.mul_const _).add (hf.indicator hZ))
    (Eventually.of_forall fun y => ?_)
  have f0 : 0 ≤ f y := (abs_nonneg _).trans (hGf y)
  obtain ⟨b0, b1⟩ := h01 y
  rw [Real.norm_eq_abs]
  by_cases hy : y ∈ tsupport β
  · rw [indicator_of_mem hy]
    have e : β y * (β y * G y) * w y - G y = β y ^ 2 * (G y * (w y - 1)) + (β y ^ 2 - 1) * G y := by ring
    have hb2 : β y ^ 2 ≤ 1 := by nlinarith
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
      calc _ ≤ 1 * (f y * ε) := by gcongr; exacts [hGf y, hw1 y hy]
        _ = _ := one_mul _
    · by_cases h1 : β y = 1
      · simp only [h1, one_pow, sub_self, zero_mul, abs_zero]
        exact indicator_nonneg (fun z _ => (abs_nonneg _).trans (hGf z)) y
      · rw [indicator_of_mem (hβZ y h1), abs_mul]
        have : |β y ^ 2 - 1| ≤ 1 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
        calc _ ≤ 1 * f y := by gcongr; exact hGf y
          _ = _ := one_mul _
  · have h0 : β y = 0 := image_eq_zero_of_notMem_tsupport hy
    rw [indicator_of_notMem hy, indicator_of_mem (hβZ y (by simp [h0])), zero_sub, abs_neg]
    nlinarith [hGf y, mul_nonneg f0 hε]

end BubbleIntegralEstimates
end MonopoleEquations
