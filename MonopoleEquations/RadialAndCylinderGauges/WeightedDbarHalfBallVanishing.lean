import MonopoleEquations.RadialAndCylinderGauges.ExpNegSquaredDistanceWeight
import MonopoleEquations.RadialAndCylinderGauges.WeightedDbarIntegralEstimate
open scoped RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace WeightedDbarEstimate
open PlanarFieldEquations

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem exp_sq_mul_integral_half_ball_le (hL2 : DbarIntegralIdentities) {J : E →L[ℝ] E} (hJ : IsOrthogonalComplexStructure J) (f : ℂ → E) (w : ℂ) {a R R' C K F₀ : ℝ}
    (ha : 0 < a) (hR : 0 < R) (hRR' : R < R') (hf : ContDiffOn ℝ ∞ f (ball w R')) (hC0 : 0 ≤ C)
    (hC : ∀ z ∈ ball w R', ‖dbar J f z‖ ≤ C * ‖f z‖) (h0 : ∀ z ∈ ball w a, f z = 0)
    (χ : ContDiffBump (0 : ℂ)) (hin : χ.rIn = 3 * R / 4) (hout : χ.rOut = R)
    (hK : ∀ x, ‖fderiv ℝ χ x‖ ≤ K) (hK0 : 0 ≤ K) (hF : ∀ z ∈ closedBall w R, ‖f z‖ ≤ F₀) (hF0 : 0 ≤ F₀)
    (k : ℝ) (hk : (C ^ 2 + 1) / (2 * (4 * (2 / a ^ 2) * Real.exp (-(2 / a ^ 2) * R ^ 2))) ≤ k) :
    Real.exp (k * Real.exp (-(2 / a ^ 2) * (R / 2) ^ 2)) ^ 2 * ∫ z in ball w (R / 2), ‖f z‖ ^ 2 ≤
      Real.exp (k * Real.exp (-(2 / a ^ 2) * (3 * R / 4) ^ 2)) ^ 2 * (((C + 2 * K) * F₀) ^ 2 *
        volume.real (closedBall w R)) := by
  set lam := 2 / a ^ 2 with hlam
  have hl : 0 < lam := by positivity
  set c := 4 * lam * Real.exp (-lam * R ^ 2) with hc_def
  have hc : 0 < c := by positivity
  have hk0 : 0 ≤ k := le_trans (by positivity) hk
  set Φ₁ := Real.exp (-lam * (3 * R / 4) ^ 2) with hΦ₁
  set Φ₂ := Real.exp (-lam * (R / 2) ^ 2) with hΦ₂
  set B := ((C + 2 * K) * F₀) ^ 2 with hB
  set φ := expNegSqDistWeight lam w with hφ_def
  have hφ : ContDiff ℝ ∞ φ := contDiff_expNegSqDistWeight lam w
  have hr : χ.rOut < R' := by rw [hout]; exact hRR'
  set u := bumpCutoff χ w f with hu_def
  have hu : ContDiff ℝ ∞ u := contDiff_bumpCutoff χ w f hr hf
  have huo : ∀ z, R < dist z w → u z = 0 ∧ fderiv ℝ u z = 0 := fun z hz =>
    ⟨(bumpCutoff_eventuallyEq_zero_of_rOut_lt_dist χ w f (by rw [hout]; exact hz)).eq_of_nhds, fderiv_bumpCutoff_eq_zero_of_rOut_lt_dist χ w f (by rw [hout]; exact hz)⟩
  have huc : HasCompactSupport u := hasCompactSupport_of_eq_zero_of_lt_dist u w R fun z hz => (huo z hz).1
  have hui : ∀ z, dist z w < 3 * R / 4 → u z = f z ∧ fderiv ℝ u z = fderiv ℝ f z := fun z hz =>
    ⟨(bumpCutoff_eventuallyEq_self_of_dist_lt_rIn χ w f (by rw [hin]; exact hz)).eq_of_nhds, (bumpCutoff_eventuallyEq_self_of_dist_lt_rIn χ w f (by rw [hin]; exact hz)).fderiv_eq⟩
  have hind0 : ∀ z, 0 ≤ (closedBall w R).indicator (fun _ => Real.exp (k * Φ₁) ^ 2 * B) z :=
    fun z => Set.indicator_nonneg (fun _ _ => by positivity) z
  have P1 : ∀ z, Real.exp (k * φ z) ^ 2 * ‖dbar J u z‖ ^ 2 ≤
      C ^ 2 * (Real.exp (k * φ z) ^ 2 * ‖u z‖ ^ 2) +
        (closedBall w R).indicator (fun _ => Real.exp (k * Φ₁) ^ 2 * B) z := by
    intro z
    have hE0 : 0 ≤ Real.exp (k * φ z) ^ 2 := by positivity
    rcases lt_or_ge (dist z w) (3 * R / 4) with h1 | h1
    · have hdb : dbar J u z = dbar J f z := by simp only [dbar, derivAlongReal, derivAlongImag, (hui z h1).2]
      have hzR' : z ∈ ball w R' := mem_ball.2 (by linarith)
      have h3 := hC z hzR'
      rw [hdb, (hui z h1).1]
      have h2 : ‖dbar J f z‖ ^ 2 ≤ C ^ 2 * ‖f z‖ ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h3 2
      nlinarith [mul_le_mul_of_nonneg_left h2 hE0, hind0 z]
    · rcases le_or_gt (dist z w) R with h2 | h2
      · have hzB : z ∈ closedBall w R := mem_closedBall.2 h2
        rw [Set.indicator_of_mem hzB]
        have hzR' : dist z w < R' := by linarith
        have hdb := norm_dbar_bumpCutoff_le hJ χ w f hf hK hzR'
        have hb1 : ‖dbar J u z‖ ≤ (C + 2 * K) * F₀ := by
          calc ‖dbar J u z‖ ≤ ‖dbar J f z‖ + 2 * K * ‖f z‖ := hdb
            _ ≤ C * ‖f z‖ + 2 * K * ‖f z‖ := by gcongr; exact hC z (mem_ball.2 hzR')
            _ = (C + 2 * K) * ‖f z‖ := by ring
            _ ≤ (C + 2 * K) * F₀ := by gcongr; exact hF z hzB
        have hphi : φ z ≤ Φ₁ := expNegSqDistWeight_le_of_le_dist lam (3 * R / 4) w z hl.le (by positivity) h1
        have he : Real.exp (k * φ z) ≤ Real.exp (k * Φ₁) :=
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hphi hk0)
        have he2 : Real.exp (k * φ z) ^ 2 ≤ Real.exp (k * Φ₁) ^ 2 := pow_le_pow_left₀ (by positivity) he 2
        have hb2 : ‖dbar J u z‖ ^ 2 ≤ B := pow_le_pow_left₀ (norm_nonneg _) hb1 2
        have : 0 ≤ C ^ 2 * (Real.exp (k * φ z) ^ 2 * ‖u z‖ ^ 2) := by positivity
        nlinarith [mul_le_mul he2 hb2 (by positivity) (by positivity)]
      · have hdb : dbar J u z = 0 := by simp [dbar, derivAlongReal, derivAlongImag, (huo z h2).2]
        rw [hdb, norm_zero]
        have : 0 ≤ C ^ 2 * (Real.exp (k * φ z) ^ 2 * ‖u z‖ ^ 2) := by positivity
        nlinarith [hind0 z]
  have hbound : ∀ z, c * (Real.exp (k * φ z) ^ 2 * ‖u z‖ ^ 2) ≤
      (derivAlongReal (derivAlongReal φ) z + derivAlongImag (derivAlongImag φ) z) * (Real.exp (k * φ z) ^ 2 * ‖u z‖ ^ 2) := by
    intro z
    by_cases hu0 : u z = 0
    · simp [hu0]
    · have h1 : a ≤ dist z w := by
        by_contra h; push Not at h
        apply hu0; simp [hu_def, bumpCutoff, h0 z (mem_ball.2 h)]
      have h2 : dist z w ≤ R := by
        by_contra h; push Not at h; exact hu0 (huo z h).1
      exact mul_le_mul_of_nonneg_right (le_sumSecondDerivs_expNegSqDistWeight_of_mem_annulus a R w z ha h1 h2) (by positivity)
  have hcφ : Continuous φ := hφ.continuous
  have cdt : ContDiff ℝ ∞ (derivAlongReal φ) := contDiff_fderiv_apply_of_contDiff hφ 1
  have cdh : ContDiff ℝ ∞ (derivAlongImag φ) := contDiff_fderiv_apply_of_contDiff hφ Complex.I
  have cLap : Continuous (fun z => derivAlongReal (derivAlongReal φ) z + derivAlongImag (derivAlongImag φ) z) :=
    (continuous_fderiv_apply_of_contDiff cdt 1).add (continuous_fderiv_apply_of_contDiff cdh Complex.I)
  have cE : Continuous (fun z => Real.exp (k * φ z) ^ 2) := ((continuous_const.mul hcφ).rexp).pow 2
  have cX : Continuous (fun z => Real.exp (k * φ z) ^ 2 * ‖u z‖ ^ 2) := cE.mul (hu.continuous.norm.pow 2)
  have iS : Integrable (fun z => Real.exp (k * φ z) ^ 2 * ‖u z‖ ^ 2) :=
    integrable_of_eq_zero_of_not_mem_tsupport huc cX fun z hz => by simp [eq_zero_of_not_mem_tsupport hz]
  have iDu : Integrable (fun z => Real.exp (k * φ z) ^ 2 * ‖dbar J u z‖ ^ 2) :=
    integrable_of_eq_zero_of_not_mem_tsupport huc (cE.mul (((continuous_fderiv_apply_of_contDiff hu 1).sub (J.continuous.comp (continuous_fderiv_apply_of_contDiff hu Complex.I))).norm.pow 2))
      fun z hz => by simp [dbar, derivAlongReal, derivAlongImag, fderiv_eq_zero_of_not_mem_tsupport hz]
  have iLap : Integrable (fun z => 2 * k * ((derivAlongReal (derivAlongReal φ) z + derivAlongImag (derivAlongImag φ) z) *
      (Real.exp (k * φ z) ^ 2 * ‖u z‖ ^ 2))) :=
    integrable_of_eq_zero_of_not_mem_tsupport huc (continuous_const.mul (cLap.mul cX)) fun z hz => by simp [eq_zero_of_not_mem_tsupport hz]
  have iInd : Integrable (fun z => (closedBall w R).indicator (fun _ => Real.exp (k * Φ₁) ^ 2 * B) z) :=
    (integrableOn_const (measure_closedBall_lt_top).ne).integrable_indicator measurableSet_closedBall
  have hCar := integral_sumSecondDerivs_mul_exp_sq_le_integral_dbar hL2 hJ φ hφ k u hu huc
  have ha1 : ∫ z, 2 * k * (c * (Real.exp (k * φ z) ^ 2 * ‖u z‖ ^ 2)) ≤
      ∫ z, 2 * k * ((derivAlongReal (derivAlongReal φ) z + derivAlongImag (derivAlongImag φ) z) * (Real.exp (k * φ z) ^ 2 * ‖u z‖ ^ 2)) :=
    integral_mono ((iS.const_mul c).const_mul (2 * k)) iLap fun z =>
      mul_le_mul_of_nonneg_left (hbound z) (by positivity)
  have hb1 : ∫ z, Real.exp (k * φ z) ^ 2 * ‖dbar J u z‖ ^ 2 ≤ ∫ z, (C ^ 2 * (Real.exp (k * φ z) ^ 2 * ‖u z‖ ^ 2) +
      (closedBall w R).indicator (fun _ => Real.exp (k * Φ₁) ^ 2 * B) z) :=
    integral_mono iDu ((iS.const_mul _).add iInd) P1
  rw [integral_add (iS.const_mul _) iInd, integral_const_mul, integral_indicator measurableSet_closedBall,
    setIntegral_const, smul_eq_mul] at hb1
  set S := ∫ z, Real.exp (k * φ z) ^ 2 * ‖u z‖ ^ 2 with hS
  have e1 : ∫ z, 2 * k * (c * (Real.exp (k * φ z) ^ 2 * ‖u z‖ ^ 2)) = 2 * k * c * S := by
    rw [integral_const_mul, integral_const_mul]; ring
  have hS0 : 0 ≤ S := integral_nonneg fun z => by positivity
  have hkc : C ^ 2 + 1 ≤ k * (2 * c) := (div_le_iff₀ (by positivity)).1 hk
  have hchain : 2 * k * c * S ≤ C ^ 2 * S + volume.real (closedBall w R) * (Real.exp (k * Φ₁) ^ 2 * B) := by
    linarith
  have hSle : S ≤ Real.exp (k * Φ₁) ^ 2 * (B * volume.real (closedBall w R)) := by
    nlinarith [mul_le_mul_of_nonneg_right hkc hS0]
  have hfI : IntegrableOn (fun z => ‖f z‖ ^ 2) (ball w (R / 2)) := by
    have : ContinuousOn (fun z => ‖f z‖ ^ 2) (closedBall w (R / 2)) :=
      (hf.continuousOn.norm.pow 2).mono (closedBall_subset_ball (by linarith))
    exact (this.integrableOn_compact (isCompact_closedBall w (R / 2))).mono_set ball_subset_closedBall
  have hlow : ∫ z in ball w (R / 2), Real.exp (k * Φ₂) ^ 2 * ‖f z‖ ^ 2 ≤
      ∫ z in ball w (R / 2), Real.exp (k * φ z) ^ 2 * ‖u z‖ ^ 2 := by
    refine setIntegral_mono_on (hfI.const_mul _) iS.integrableOn measurableSet_ball fun z hz => ?_
    have hz' : dist z w < R / 2 := mem_ball.1 hz
    rw [(hui z (by linarith)).1]
    have hphi : Φ₂ ≤ φ z := le_expNegSqDistWeight_of_dist_le lam (R / 2) w z hl.le hz'.le
    have he : Real.exp (k * Φ₂) ≤ Real.exp (k * φ z) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hphi hk0)
    gcongr
  rw [integral_const_mul] at hlow
  have hle : ∫ z in ball w (R / 2), Real.exp (k * φ z) ^ 2 * ‖u z‖ ^ 2 ≤ S :=
    setIntegral_le_integral iS (Eventually.of_forall fun z => by positivity)
  linarith

theorem eq_zero_on_half_ball_of_eq_zero_near_center (hL2 : DbarIntegralIdentities) {J : E →L[ℝ] E} (hJ : IsOrthogonalComplexStructure J) (f : ℂ → E) (w : ℂ) {a R R' C : ℝ}
    (ha : 0 < a) (hR : 0 < R) (hRR' : R < R') (hf : ContDiffOn ℝ ∞ f (ball w R'))
    (hC : ∀ z ∈ ball w R', ‖dbar J f z‖ ≤ C * ‖f z‖) (h0 : ∀ z ∈ ball w a, f z = 0) :
    ∀ z ∈ ball w (R / 2), f z = 0 := by
  set C' := max C 0 with hC'_def
  have hC' : ∀ z ∈ ball w R', ‖dbar J f z‖ ≤ C' * ‖f z‖ := fun z hz =>
    (hC z hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  let χ : ContDiffBump (0 : ℂ) := ⟨3 * R / 4, R, by positivity, by linarith⟩
  obtain ⟨K, hK⟩ : ∃ K, ∀ x, ‖fderiv ℝ χ x‖ ≤ K :=
    ((χ.contDiff (n := 1)).continuous_fderiv (by simp)).bounded_above_of_compact_support
      (χ.hasCompactSupport.fderiv (𝕜 := ℝ))
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  obtain ⟨F₀, hF⟩ := (isCompact_closedBall w R).exists_bound_of_continuousOn
    (hf.continuousOn.mono (closedBall_subset_ball hRR'))
  have hF0 : 0 ≤ F₀ := (norm_nonneg _).trans (hF w (mem_closedBall_self hR.le))
  have hfI : IntegrableOn (fun z => ‖f z‖ ^ 2) (ball w (R / 2)) := by
    have : ContinuousOn (fun z => ‖f z‖ ^ 2) (closedBall w (R / 2)) :=
      (hf.continuousOn.norm.pow 2).mono (closedBall_subset_ball (by linarith))
    exact (this.integrableOn_compact (isCompact_closedBall w (R / 2))).mono_set ball_subset_closedBall
  set I := ∫ z in ball w (R / 2), ‖f z‖ ^ 2 with hI_def
  have hI0 : 0 ≤ I := setIntegral_nonneg measurableSet_ball fun z _ => by positivity
  set lam := 2 / a ^ 2 with hlam
  have hl : 0 < lam := by positivity
  set Φ₁ := Real.exp (-lam * (3 * R / 4) ^ 2) with hΦ₁
  set Φ₂ := Real.exp (-lam * (R / 2) ^ 2) with hΦ₂
  set δ := Φ₂ - Φ₁ with hδ_def
  have hδ : 0 < δ := by
    simp only [hδ_def, hΦ₁, hΦ₂, sub_pos]
    exact Real.exp_lt_exp.2 (by nlinarith [mul_pos hl (show (0:ℝ) < (3 * R / 4) ^ 2 - (R / 2) ^ 2 by nlinarith)])
  set k₀ := (C' ^ 2 + 1) / (2 * (4 * lam * Real.exp (-lam * R ^ 2))) with hk₀
  have hk₀0 : 0 ≤ k₀ := by positivity
  set M := ((C' + 2 * K) * F₀) ^ 2 * volume.real (closedBall w R) with hM
  have key : ∀ k, k₀ ≤ k → k * δ * I ≤ M := by
    intro k hk
    have hk0 : 0 ≤ k := hk₀0.trans hk
    have h := exp_sq_mul_integral_half_ball_le hL2 hJ f w ha hR hRR' hf (le_max_right _ _) hC' h0 χ rfl rfl hK hK0 hF hF0 k hk
    have e : Real.exp (k * Φ₂) = Real.exp (k * Φ₁) * Real.exp (k * δ) := by
      rw [← Real.exp_add]; congr 1; simp only [hδ_def]; ring
    rw [e, mul_pow, mul_assoc] at h
    have hpos : 0 < Real.exp (k * Φ₁) ^ 2 := by positivity
    have h2 : Real.exp (k * δ) ^ 2 * I ≤ M := le_of_mul_le_mul_left h hpos
    have h3 : k * δ ≤ Real.exp (k * δ) ^ 2 := by
      have := Real.add_one_le_exp (k * δ)
      nlinarith [mul_nonneg hk0 hδ.le]
    nlinarith [mul_le_mul_of_nonneg_right h3 hI0]
  have hI : I = 0 := by
    by_contra hne
    have hIpos : 0 < I := lt_of_le_of_ne hI0 (Ne.symm hne)
    have hM0 : 0 ≤ M := by positivity
    have h1 := key (k₀ + (M + 1) / (δ * I)) (le_add_of_nonneg_right (by positivity))
    have h2 : (M + 1) / (δ * I) * (δ * I) = M + 1 := div_mul_cancel₀ _ (by positivity)
    nlinarith [mul_nonneg hk₀0 (mul_nonneg hδ.le hI0)]
  have hae := (setIntegral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun z => sq_nonneg _) hfI).1 hI
  have heq := Measure.eqOn_open_of_ae_eq hae isOpen_ball
    ((hf.continuousOn.norm.pow 2).mono (ball_subset_ball (by linarith))) continuous_zero.continuousOn
  intro z hz
  have := heq hz
  simpa using this

end
end WeightedDbarEstimate
end MonopoleEquations
