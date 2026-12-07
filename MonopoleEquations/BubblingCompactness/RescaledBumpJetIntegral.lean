import MonopoleEquations.BubblingCompactness.LocalConfigurationEnergy
open scoped ContDiff Topology
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SpinorAnnulusEnergy

theorem fderiv_comp_smul_sub {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (F : RealFourSpace → X)
    (hF : Differentiable ℝ F) (c : ℝ) (z : RealFourSpace) :
    fderiv ℝ (fun y => F (c • (y - z))) = fun y => c • fderiv ℝ F (c • (y - z)) := by
  funext y
  have h1 : HasFDerivAt (fun y : RealFourSpace => c • (y - z)) (c • ContinuousLinearMap.id ℝ RealFourSpace) y :=
    ((hasFDerivAt_id y).sub_const z).const_smul c
  have h2 := (hF (c • (y - z))).hasFDerivAt.comp y h1
  rw [show (fun y => F (c • (y - z))) = F ∘ (fun y : RealFourSpace => c • (y - z)) from rfl, h2.fderiv]
  ext v
  simp

theorem volume_real_closedBall_eq_pow_mul (x : RealFourSpace) {R : ℝ} (hR : 0 ≤ R) :
    volume.real (closedBall x R) = R ^ 4 * volume.real (ball (0 : RealFourSpace) 1) := by
  rw [measureReal_def, measureReal_def, Measure.addHaar_closedBall volume x hR, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin]

theorem volume_real_ball_eq_pow_mul (x : RealFourSpace) {R : ℝ} (hR : 0 ≤ R) :
    volume.real (ball x R) = R ^ 4 * volume.real (ball (0 : RealFourSpace) 1) := by
  rw [measureReal_def, measureReal_def, Measure.addHaar_ball volume x hR, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin]

theorem norm_inv_smul_eq_div {c : ℝ} (hc : 0 < c) (v : RealFourSpace) : ‖c⁻¹ • v‖ = ‖v‖ / c := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hc)]; field_simp

theorem exists_nonneg_norm_le_of_hasCompactSupport (f : RealFourSpace → ℝ) (hf : Continuous f) (hs : HasCompactSupport f) :
    ∃ M, 0 ≤ M ∧ ∀ w, ‖f w‖ ≤ M := by
  obtain ⟨C, hC⟩ := hf.bounded_above_of_compact_support hs
  exact ⟨max C 0, le_max_right _ _, fun w => (hC w).trans (le_max_left _ _)⟩

def rescaledBumpJetSum (g : RealFourSpace → ℝ) (c : ℝ) (z : RealFourSpace) (y : RealFourSpace) : ℝ :=
  |g (c⁻¹ • (y - z))| + ‖fderiv ℝ (fun y => g (c⁻¹ • (y - z))) y‖ +
    ‖fderiv ℝ (fderiv ℝ (fun y => g (c⁻¹ • (y - z)))) y‖

theorem exists_integral_rescaledBumpJetSum_le (g : RealFourSpace → ℝ) (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ closedBall 0 2) :
    ∃ C, 0 ≤ C ∧ ∀ (z : RealFourSpace) (c : ℝ), 0 < c → c ≤ 1 →
      Integrable (rescaledBumpJetSum g c z) ∧ ∫ y, rescaledBumpJetSum g c z y ≤ C * c ^ 2 := by
  have hcs : HasCompactSupport g := (isCompact_closedBall (0 : RealFourSpace) 2).of_isClosed_subset
    (isClosed_tsupport _) hs
  have hg1 : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by exact_mod_cast le_top)
  have hg2 : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ g)) := hg1.fderiv_right (by exact_mod_cast le_top)
  have hcs1 : HasCompactSupport (fderiv ℝ g) := hcs.fderiv ℝ
  have hcs2 : HasCompactSupport (fderiv ℝ (fderiv ℝ g)) := hcs1.fderiv ℝ
  obtain ⟨M0, hM0, hb0⟩ := exists_nonneg_norm_le_of_hasCompactSupport g hg.continuous hcs
  obtain ⟨M1, hb1'⟩ := hg1.continuous.bounded_above_of_compact_support hcs1
  obtain ⟨M₂, hb2'⟩ := hg2.continuous.bounded_above_of_compact_support hcs2
  have hb1 : ∀ w, ‖fderiv ℝ g w‖ ≤ max M1 0 := fun w => (hb1' w).trans (le_max_left _ _)
  have hb2 : ∀ w, ‖fderiv ℝ (fderiv ℝ g) w‖ ≤ max M₂ 0 := fun w => (hb2' w).trans (le_max_left _ _)
  set N1 := max M1 0
  set N2 := max M₂ 0
  have hN1 : 0 ≤ N1 := le_max_right _ _
  have hN2 : 0 ≤ N2 := le_max_right _ _
  set vol := volume.real (ball (0 : RealFourSpace) 1)
  have hvol : 0 ≤ vol := measureReal_nonneg
  refine ⟨16 * (M0 + N1 + N2) * vol, by positivity, fun z c hc hc1 => ?_⟩
  have d1 : fderiv ℝ (fun y => g (c⁻¹ • (y - z))) = fun y => c⁻¹ • fderiv ℝ g (c⁻¹ • (y - z)) :=
    fderiv_comp_smul_sub g (hg.differentiable (by simp)) c⁻¹ z
  have d2 : fderiv ℝ (fun y => c⁻¹ • fderiv ℝ g (c⁻¹ • (y - z))) =
      fun y => c⁻¹ • (c⁻¹ • fderiv ℝ (fderiv ℝ g) (c⁻¹ • (y - z))) := by
    rw [fderiv_comp_smul_sub (fun w => c⁻¹ • fderiv ℝ g w) ((hg1.differentiable (by simp)).const_smul c⁻¹)
      c⁻¹ z]
    funext y
    congr 1
    exact fderiv_const_smul (hg1.differentiable (by simp) _) c⁻¹
  have hH : rescaledBumpJetSum g c z = fun y => |g (c⁻¹ • (y - z))| + ‖c⁻¹ • fderiv ℝ g (c⁻¹ • (y - z))‖ +
      ‖c⁻¹ • (c⁻¹ • fderiv ℝ (fderiv ℝ g) (c⁻¹ • (y - z)))‖ := by
    funext y; simp only [rescaledBumpJetSum, d1, d2]
  have hk : 1 ≤ c⁻¹ := one_le_inv₀ hc |>.2 hc1
  have hpt : ∀ y, rescaledBumpJetSum g c z y ≤ c⁻¹ ^ 2 * (M0 + N1 + N2) := by
    intro y
    rw [hH]
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hc)]
    have e0 := hb0 (c⁻¹ • (y - z))
    rw [Real.norm_eq_abs] at e0
    have e1 := hb1 (c⁻¹ • (y - z))
    have e2 := hb2 (c⁻¹ • (y - z))
    have hk0 : 0 ≤ c⁻¹ := by positivity
    have : c⁻¹ * ‖fderiv ℝ g (c⁻¹ • (y - z))‖ ≤ c⁻¹ * N1 := mul_le_mul_of_nonneg_left e1 hk0
    have : c⁻¹ * (c⁻¹ * ‖fderiv ℝ (fderiv ℝ g) (c⁻¹ • (y - z))‖) ≤ c⁻¹ * (c⁻¹ * N2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e2 hk0) hk0
    have q1 : 1 ≤ c⁻¹ ^ 2 := by nlinarith
    have q2 : c⁻¹ ≤ c⁻¹ ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right q1 hM0
    have := mul_le_mul_of_nonneg_right q2 hN1
    nlinarith
  have hz : ∀ y, y ∉ closedBall z (2 * c) → rescaledBumpJetSum g c z y = 0 := by
    intro y hy
    have hw : c⁻¹ • (y - z) ∉ closedBall (0 : RealFourSpace) 2 := by
      rw [mem_closedBall, dist_zero_right, norm_inv_smul_eq_div hc]
      rw [mem_closedBall, dist_eq_norm] at hy
      rw [not_le] at hy ⊢
      rw [lt_div_iff₀ hc]; linarith
    have h0 : g (c⁻¹ • (y - z)) = 0 := image_eq_zero_of_notMem_tsupport fun h => hw (hs h)
    have h1 : fderiv ℝ g (c⁻¹ • (y - z)) = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hw (hs (tsupport_fderiv_subset ℝ h))
    have h2 : fderiv ℝ (fderiv ℝ g) (c⁻¹ • (y - z)) = 0 := image_eq_zero_of_notMem_tsupport
      fun h => hw (hs (tsupport_fderiv_subset ℝ (tsupport_fderiv_subset ℝ h)))
    rw [hH]; simp [h0, h1, h2]
  have hcont : Continuous (rescaledBumpJetSum g c z) := by
    rw [hH]
    have := hg.continuous; have := hg1.continuous; have := hg2.continuous
    fun_prop
  have hcsH : HasCompactSupport (rescaledBumpJetSum g c z) :=
    HasCompactSupport.intro (isCompact_closedBall z (2 * c)) hz
  refine ⟨hcont.integrable_of_hasCompactSupport hcsH, ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  have hfin : volume (closedBall z (2 * c)) < ⊤ := measure_closedBall_lt_top
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (f := rescaledBumpJetSum g c z) hfin
    (C := c⁻¹ ^ 2 * (M0 + N1 + N2)) fun y _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by rw [hH]; positivity)]; exact hpt y
  rw [volume_real_closedBall_eq_pow_mul z (by positivity)] at this
  refine (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ this).trans (le_of_eq ?_))
  field_simp
  ring

end SpinorAnnulusEnergy
end MonopoleEquations
