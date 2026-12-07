import MonopoleEquations.BubblingCompactness.RadialContractionGaugeIntegrand
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set Real
noncomputable section
namespace MonopoleEquations
namespace RadialContractionGauge

variable {r s : ℕ}

theorem norm_contractionGaugeIntegrand_le [Fact CurvatureGaugeCovariant] {m a b d η : ℝ} (ha : 0 < a) (ham : a < m) (hmb : m < b)
    {p : RealFourSpace} {A : GaugePotential r s} {g : ℝ × RealFourSpace → GaugeAmbientAlgebra r s} (hgU : IsSmoothUnitaryOn g (Ioo (-1 : ℝ) 2 ×ˢ annulus p a b))
    (hF : ∀ x ∈ annulus p a b, ∀ i j, ‖fieldStrength Frame.flat A x i j‖ ≤
      η * ((a / ‖x - p‖) ^ d + (‖x - p‖ / b) ^ d) / ‖x - p‖ ^ 2)
    {x : RealFourSpace} (hx : x ∈ annulus p a b) (i : Fin 4) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖contractionGaugeIntegrand m p A g x i t‖ ≤ 32 * η / ‖x - p‖ * (deriv smoothTransition t *
      |log m - log ‖x - p‖| * (exp (d * (log a - logRadiusInterp (log m) (log ‖x - p‖) t)) +
        exp (d * (logRadiusInterp (log m) (log ‖x - p‖) t - log b)))) := by
  have hxp := ne_of_mem_annulus ha.le hx
  have hrr : 0 < ‖x - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hxp)
  have hb : 0 < b := by linarith
  have hl := contractionScale_pos m p (t, x)
  have hmem := radialContraction_mem_annulus ha ham hmb p t hx
  set ρ := ‖radialContraction m p (t, x) - p‖ with hρ
  have hρl : ρ = contractionScale m p (t, x) * ‖x - p‖ := (contractionScale_mul_norm_sub m p t x).symm
  have hρu : ρ = exp (logRadiusInterp (log m) (log ‖x - p‖) t) := norm_radialContraction_sub p t hxp
  have hρ0 : 0 < ρ := by rw [hρu]; exact exp_pos _
  have hlogρ : log ρ = logRadiusInterp (log m) (log ‖x - p‖) t := by rw [hρu, log_exp]
  have hS : (a / ρ) ^ d + (ρ / b) ^ d = exp (d * (log a - logRadiusInterp (log m) (log ‖x - p‖) t)) +
      exp (d * (logRadiusInterp (log m) (log ‖x - p‖) t - log b)) := by
    rw [div_rpow_eq_exp_log_sub d ha hρ0, div_rpow_eq_exp_mul_log_sub d hb hρ0, hlogρ]
  have hFt := fun m' n => hF _ hmem m' n
  rw [← hρ, hS] at hFt
  have hη0 : 0 ≤ η * (exp (d * (log a - logRadiusInterp (log m) (log ‖x - p‖) t)) +
      exp (d * (logRadiusInterp (log m) (log ‖x - p‖) t - log b))) / ρ ^ 2 :=
    (norm_nonneg _).trans (hFt 0 0)
  have hu : g (t, x) ∈ unitary (GaugeAmbientAlgebra r s) :=
    hgU.mem_unitary (t, x) ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hx⟩
  rw [contractionGaugeIntegrand, norm_adjointAction_of_mem_unitary hu]
  refine (norm_sum_sum_mul_smul_le _ _ _ _ hFt).trans ?_
  have hD := norm_fderiv_radialContraction_space_le m p t hxp (EuclideanSpace.single i 1)
  have hei : ‖(EuclideanSpace.single i (1 : ℝ) : RealFourSpace)‖ = 1 := by simp
  rw [hei, mul_one] at hD
  rw [norm_fderiv_radialContraction_time m p t hxp]
  have hc0 : 0 ≤ contractionScale m p (t, x) * deriv smoothTransition t * |log m - log ‖x - p‖| * ‖x - p‖ := by
    have := deriv_smoothTransition_nonneg t; positivity
  calc 16 * (contractionScale m p (t, x) * deriv smoothTransition t * |log m - log ‖x - p‖| * ‖x - p‖ *
        ‖fderiv ℝ (radialContraction m p) (t, x) (0, EuclideanSpace.single i 1)‖ *
        (η * (exp (d * (log a - logRadiusInterp (log m) (log ‖x - p‖) t)) +
          exp (d * (logRadiusInterp (log m) (log ‖x - p‖) t - log b))) / ρ ^ 2))
      ≤ 16 * (contractionScale m p (t, x) * deriv smoothTransition t * |log m - log ‖x - p‖| * ‖x - p‖ *
        (2 * contractionScale m p (t, x)) * (η * (exp (d * (log a - logRadiusInterp (log m) (log ‖x - p‖) t)) +
          exp (d * (logRadiusInterp (log m) (log ‖x - p‖) t - log b))) / ρ ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hD hc0) hη0) (by norm_num)
    _ = _ := by
        rw [hρl]
        field_simp
        ring

end RadialContractionGauge

open RadialContractionGauge in
theorem existsDecayingRadialGaugeOnAnnulus [Fact ExistsGaugeAlongHomotopy] [Fact AnnulusGaugeBoundedByCurvature] [Fact CurvatureGaugeCovariant] : ExistsDecayingRadialGaugeOnAnnulus := by
  intro r s d hd hd1
  obtain ⟨CA, εA, hCA, hεA, hAG⟩ := (Fact.out : AnnulusGaugeBoundedByCurvature) r s
  refine ⟨2 * (128 * CA + 96 / d) + 1, εA / 16, by positivity, by positivity, ?_⟩
  intro A p a b η ha hab hη hA hF
  have hb : 0 < b := by linarith
  set m := Real.sqrt (a * b) with hm_def
  have hm0 : 0 < m := Real.sqrt_pos.2 (by positivity)
  have hmm : m * m = a * b := Real.mul_self_sqrt (by positivity)
  have h2a : 2 * a ≤ m := by nlinarith
  have h2m : 2 * m ≤ b := by nlinarith
  have ham : a < m := by linarith
  have hmb : m < b := by linarith
  have hmb' : m / b = a / m := by rw [div_eq_div_iff hb.ne' hm0.ne']; linarith
  have hη0 : 0 ≤ η := by
    have hy0 : ‖(p + EuclideanSpace.single 0 m) - p‖ = m := by simp [abs_of_pos hm0]
    have hy : p + EuclideanSpace.single 0 m ∈ annulus p a b := mem_annulus.2 (by rw [hy0]; exact ⟨ham, hmb⟩)
    have h := (norm_nonneg _).trans (hF _ hy 0 0)
    rw [hy0] at h
    by_contra hneg; push Not at hneg
    have h1 : 0 < (a / m) ^ d + (m / b) ^ d := by positivity
    have : η * ((a / m) ^ d + (m / b) ^ d) / m ^ 2 < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg h1) (by positivity)
    linarith
  set q := (a / m) ^ d with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := Real.rpow_le_one (by positivity) ((div_le_one hm0).2 ham.le) hd.le
  set δ0 := 16 * η * q with hδ0
  have hδ0ε : δ0 ≤ εA := by nlinarith
  have hsub1 : annulus p (m / 2) (2 * m) ⊆ annulus p a b := fun y hy => by
    rw [mem_annulus] at hy ⊢; constructor <;> linarith [hy.1, hy.2]
  have h2d : (2 : ℝ) ^ d ≤ 2 := by
    calc (2 : ℝ) ^ d ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hd1
      _ = 2 := rpow_one 2
  have hcurv : ∀ y ∈ annulus p (m / 2) (2 * m), ∀ i j, ‖fieldStrength Frame.flat A y i j‖ ≤ δ0 / m ^ 2 := by
    intro y hy i j
    have hy' := mem_annulus.1 hy
    have hρ : 0 < ‖y - p‖ := by linarith [hy'.1]
    refine (hF y (hsub1 hy) i j).trans ?_
    have e1 : (a / ‖y - p‖) ^ d ≤ 2 * q := by
      calc (a / ‖y - p‖) ^ d ≤ (2 * (a / m)) ^ d := Real.rpow_le_rpow (by positivity)
            (by rw [← mul_div_assoc, div_le_div_iff₀ hρ hm0]; nlinarith [hy'.1]) hd.le
        _ = 2 ^ d * q := Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ 2 * q := by nlinarith
    have e2 : (‖y - p‖ / b) ^ d ≤ 2 * q := by
      calc (‖y - p‖ / b) ^ d ≤ (2 * (m / b)) ^ d := Real.rpow_le_rpow (by positivity)
            (by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hy'.2.le hb.le) hd.le
        _ = 2 ^ d * q := by rw [Real.mul_rpow (by norm_num) (by positivity), hmb']
        _ ≤ 2 * q := by nlinarith
    have hρm : m ^ 2 ≤ 4 * ‖y - p‖ ^ 2 := by nlinarith [hy'.1]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hS : (a / ‖y - p‖) ^ d + (‖y - p‖ / b) ^ d ≤ 4 * q := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hS (mul_nonneg hη0 (sq_nonneg m)),
      mul_le_mul_of_nonneg_left hρm (mul_nonneg hη0 hq0)]
  obtain ⟨g₀, hg₀U, hg₀b⟩ := hAG A p m δ0 hm0 hδ0ε (hA.mono hsub1) hcurv
  have hsub2 : annulus p (2 * m / 3) (3 * m / 2) ⊆ annulus p a b := fun y hy => by
    rw [mem_annulus] at hy ⊢; constructor <;> linarith [hy.1, hy.2]
  have hends : ∀ x ∈ annulus p a b, radialContraction m p (0, x) ∈ annulus p (2 * m / 3) (3 * m / 2) ∧
      radialContraction m p (1, x) = x := fun x hx => by
    refine ⟨mem_annulus.2 ?_, radialContraction_one m p x⟩
    rw [norm_radialContraction_zero_sub hm0 p (ne_of_mem_annulus ha.le hx)]; constructor <;> linarith
  obtain ⟨g, hgU, -, hgder, hform⟩ := (Fact.out : ExistsGaugeAlongHomotopy) r s (annulus p a b) (annulus p a b)
    (annulus p (2 * m / 3) (3 * m / 2)) (radialContraction m p) A g₀ (isOpen_annulus _ _ _) (isOpen_annulus _ _ _)
    (isOpen_annulus _ _ _) hsub2 hA hg₀U (contDiffOn_radialContraction m p ha) (fun q hq => radialContraction_mem_annulus ha ham hmb p q.1 hq.2)
    hends
  have hAx : ∀ x ∈ annulus p a b, ∀ i, gaugeTransform Frame.flat (fun y => g (1, y)) A x i =
      (∑ n, fderiv ℝ (radialContraction m p) (0, x) (0, EuclideanSpace.single i 1) n •
        gaugeTransform Frame.flat g₀ A (radialContraction m p (0, x)) n) + ∫ t in (0 : ℝ)..1, contractionGaugeIntegrand m p A g x i t :=
    fun x hx i => hform x hx i
  have hgc : ∀ x ∈ annulus p a b, ContinuousOn (fun t => g (t, x)) (Icc 0 1) := fun x hx t ht =>
    (hgder t ⟨by linarith [ht.1], by linarith [ht.2]⟩ x hx).continuousAt.continuousWithinAt
  have hint : ∀ x ∈ annulus p a b, ∀ i, IntervalIntegrable (contractionGaugeIntegrand m p A g x i) volume 0 1 :=
    fun x hx i => (continuousOn_contractionGaugeIntegrand ha ham hmb hA hx (hgc x hx) i).intervalIntegrable_of_Icc zero_le_one
  refine ⟨fun y => g (1, y), ⟨hgU.contDiffOn.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    (fun y hy => ⟨⟨by norm_num, by norm_num⟩, hy⟩), fun y hy => hgU.mem_unitary (1, y)
      ⟨⟨by norm_num, by norm_num⟩, hy⟩⟩, ?_, ?_⟩
  · intro x hx
    have hxp := ne_of_mem_annulus ha.le hx
    rw [coordinatePotential_flat]
    simp only [hAx x hx, smul_add, Finset.sum_add_distrib]
    rw [sum_smul_sum_apply_single, fderiv_radialContraction_radial m p 0 hxp, smoothTransition.zero_of_nonpos le_rfl]
    simp only [mul_zero, zero_smul, PiLp.zero_apply, zero_add, Finset.sum_const_zero]
    simp_rw [← intervalIntegral.integral_smul]
    rw [← intervalIntegral.integral_finsetSum]
    · simp only [sum_smul_contractionGaugeIntegrand_eq_zero A g hxp, intervalIntegral.integral_zero]
    · intro k _
      exact (hint x hx k).smul ((x - p) k)
  · intro x hx
    have hxp := ne_of_mem_annulus ha.le hx
    have hx' := mem_annulus.1 hx
    have hrr : 0 < ‖x - p‖ := by linarith [hx'.1]
    have hS0 : 0 ≤ (a / ‖x - p‖) ^ d + (‖x - p‖ / b) ^ d := by positivity
    have hqS : q ≤ (a / ‖x - p‖) ^ d + (‖x - p‖ / b) ^ d := div_rpow_le_add_of_div_eq_div ha hm0 hb hrr hd hmb'
    have hK : ∀ i, ‖gaugeTransform Frame.flat (fun y => g (1, y)) A x i‖ ≤
        (128 * CA + 96 / d) * η * ((a / ‖x - p‖) ^ d + (‖x - p‖ / b) ^ d) / ‖x - p‖ := by
      intro i
      rw [hAx x hx i]
      refine (norm_add_le _ _).trans ?_
      have h1 : ‖∑ n, fderiv ℝ (radialContraction m p) (0, x) (0, EuclideanSpace.single i 1) n •
          gaugeTransform Frame.flat g₀ A (radialContraction m p (0, x)) n‖ ≤
          128 * CA * η * ((a / ‖x - p‖) ^ d + (‖x - p‖ / b) ^ d) / ‖x - p‖ := by
        refine (norm_sum_smul_le _ _).trans ?_
        have hD := norm_fderiv_radialContraction_space_le m p 0 hxp (EuclideanSpace.single i 1)
        have hei : ‖(EuclideanSpace.single i (1 : ℝ) : RealFourSpace)‖ = 1 := by simp
        rw [hei, mul_one] at hD
        have hW := hg₀b _ (hends x hx).1
        have hl0 : contractionScale m p (0, x) * ‖x - p‖ = m := by rw [contractionScale_mul_norm_sub, norm_radialContraction_zero_sub hm0 p hxp]
        have hl := contractionScale_pos m p (0, x)
        have hlm : contractionScale m p (0, x) / m = 1 / ‖x - p‖ := by
          rw [div_eq_div_iff hm0.ne' hrr.ne']; linarith
        calc 4 * (‖fderiv ℝ (radialContraction m p) (0, x) (0, EuclideanSpace.single i 1)‖ *
              ‖gaugeTransform Frame.flat g₀ A (radialContraction m p (0, x))‖)
            ≤ 4 * ((2 * contractionScale m p (0, x)) * (CA * δ0 / m)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hD hW (norm_nonneg _) (by linarith))
                (by norm_num)
          _ = 8 * CA * δ0 * (contractionScale m p (0, x) / m) := by ring
          _ = 8 * CA * δ0 / ‖x - p‖ := by rw [hlm]; ring
          _ ≤ 128 * CA * η * ((a / ‖x - p‖) ^ d + (‖x - p‖ / b) ^ d) / ‖x - p‖ := by
              rw [hδ0]; apply div_le_div_of_nonneg_right _ hrr.le
              nlinarith [mul_le_mul_of_nonneg_left hqS (mul_nonneg hCA.le hη0)]
      have h2 : ‖∫ t in (0 : ℝ)..1, contractionGaugeIntegrand m p A g x i t‖ ≤
          96 / d * η * ((a / ‖x - p‖) ^ d + (‖x - p‖ / b) ^ d) / ‖x - p‖ := by
        have hGc : Continuous fun t => 32 * η / ‖x - p‖ * (deriv smoothTransition t *
            |log m - log ‖x - p‖| * (exp (d * (log a - logRadiusInterp (log m) (log ‖x - p‖) t)) +
              exp (d * (logRadiusInterp (log m) (log ‖x - p‖) t - log b)))) := by
          have := continuous_deriv_smoothTransition; have := continuous_smoothTransition; unfold logRadiusInterp; fun_prop
        refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
          (Eventually.of_forall fun t ht => norm_contractionGaugeIntegrand_le ha ham hmb hgU hF hx i ⟨ht.1.le, ht.2⟩)
          (hGc.intervalIntegrable _ _)).trans ?_
        rw [intervalIntegral.integral_const_mul]
        have hib := integral_deriv_smoothTransition_mul_exp_le a b d (log m) (log ‖x - p‖) hd
        rw [← div_rpow_eq_exp_log_sub d ha hrr, ← div_rpow_eq_exp_log_sub d ha hm0, ← div_rpow_eq_exp_mul_log_sub d hb hrr, ← div_rpow_eq_exp_mul_log_sub d hb hm0, hmb', ← hq] at hib
        have hX : (a / ‖x - p‖) ^ d + q + (‖x - p‖ / b) ^ d + q ≤
            3 * ((a / ‖x - p‖) ^ d + (‖x - p‖ / b) ^ d) := by linarith
        have hc : 0 ≤ 32 * η / (‖x - p‖ * d) := div_nonneg (by linarith) (by positivity)
        calc 32 * η / ‖x - p‖ * (∫ t in (0 : ℝ)..1, deriv smoothTransition t *
              |log m - log ‖x - p‖| * (exp (d * (log a - logRadiusInterp (log m) (log ‖x - p‖) t)) +
                exp (d * (logRadiusInterp (log m) (log ‖x - p‖) t - log b))))
            ≤ 32 * η / ‖x - p‖ * (((a / ‖x - p‖) ^ d + q + (‖x - p‖ / b) ^ d + q) / d) :=
              mul_le_mul_of_nonneg_left hib (div_nonneg (by linarith) hrr.le)
          _ = 32 * η / (‖x - p‖ * d) * ((a / ‖x - p‖) ^ d + q + (‖x - p‖ / b) ^ d + q) := by
              field_simp
          _ ≤ 32 * η / (‖x - p‖ * d) * (3 * ((a / ‖x - p‖) ^ d + (‖x - p‖ / b) ^ d)) :=
              mul_le_mul_of_nonneg_left hX hc
          _ = _ := by field_simp; ring
      have : (128 * CA + 96 / d) * η * ((a / ‖x - p‖) ^ d + (‖x - p‖ / b) ^ d) / ‖x - p‖ =
          128 * CA * η * ((a / ‖x - p‖) ^ d + (‖x - p‖ / b) ^ d) / ‖x - p‖ +
            96 / d * η * ((a / ‖x - p‖) ^ d + (‖x - p‖ / b) ^ d) / ‖x - p‖ := by ring
      linarith
    refine (norm_cotangentTensor_le _ _ hK).trans ?_
    have h0 : 0 ≤ η * ((a / ‖x - p‖) ^ d + (‖x - p‖ / b) ^ d) / ‖x - p‖ :=
      div_nonneg (mul_nonneg hη0 hS0) hrr.le
    calc 2 * ((128 * CA + 96 / d) * η * ((a / ‖x - p‖) ^ d + (‖x - p‖ / b) ^ d) / ‖x - p‖)
        = 2 * (128 * CA + 96 / d) * (η * ((a / ‖x - p‖) ^ d + (‖x - p‖ / b) ^ d) / ‖x - p‖) := by
          ring
      _ ≤ (2 * (128 * CA + 96 / d) + 1) * (η * ((a / ‖x - p‖) ^ d + (‖x - p‖ / b) ^ d) / ‖x - p‖) :=
          by nlinarith
      _ = _ := by ring

instance instFactExistsDecayingRadialGaugeOnAnnulus [Fact ExistsGaugeAlongHomotopy] [Fact AnnulusGaugeBoundedByCurvature]
    [Fact CurvatureGaugeCovariant] : Fact ExistsDecayingRadialGaugeOnAnnulus := ⟨existsDecayingRadialGaugeOnAnnulus⟩

end MonopoleEquations
