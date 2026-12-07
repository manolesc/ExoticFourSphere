import MonopoleEquations.RadialAndCylinderGauges.RadialMomentIntegrandEstimates
open scoped ContDiff Topology
open MeasureTheory Filter Metric Set
noncomputable section
namespace MonopoleEquations
namespace RadialMomentIntegral
open PlanarFieldEquations
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

def smulReCLM : A →L[ℝ] (ℂ →L[ℝ] A) := ContinuousLinearMap.smulRightL ℝ ℂ A Complex.reCLM
def smulImCLM : A →L[ℝ] (ℂ →L[ℝ] A) := ContinuousLinearMap.smulRightL ℝ ℂ A Complex.imCLM

lemma smulReCLM_apply (u : A) (w : ℂ) : smulReCLM u w = w.re • u := by simp [smulReCLM]
lemma smulImCLM_apply (u : A) (w : ℂ) : smulImCLM u w = w.im • u := by simp [smulImCLM]

lemma exists_norm_le_rpow_and_norm_fderiv_le {a ρ : ℝ} {f : ℂ → A} (hf : ScaledDerivBigONearOrigin a ρ f) :
    (∃ C, ∀ w : ℂ, w ≠ 0 → ‖w‖ ≤ ρ → ‖f w‖ ≤ C * ‖w‖ ^ a) ∧
    (∃ C, ∀ w : ℂ, w ≠ 0 → ‖w‖ ≤ ρ → ‖fderiv ℝ f w‖ ≤ C * ‖w‖ ^ (a - 1)) := by
  obtain ⟨C0, h0⟩ := hf.2 0
  obtain ⟨C1, h1⟩ := hf.2 1
  refine ⟨⟨C0, fun w hw hwρ => ?_⟩, ⟨C1, fun w hw hwρ => ?_⟩⟩
  · have := h0 w hw hwρ
    rw [pow_zero, one_mul] at this
    have e : iteratedFDerivNorm 0 f w = ‖f w‖ := norm_iteratedFDeriv_zero
    rw [e] at this
    exact this
  · have := h1 w hw hwρ
    have hp : 0 < ‖w‖ := norm_pos_iff.2 hw
    have e : iteratedFDerivNorm 1 f w = ‖fderiv ℝ f w‖ := by
      show ‖iteratedFDeriv ℝ (0 + 1) f w‖ = _
      rw [← norm_iteratedFDeriv_fderiv (n := 0), norm_iteratedFDeriv_zero]
    rw [e, pow_one] at this
    rw [Real.rpow_sub_one hp.ne', mul_div_assoc', le_div_iff₀ hp]
    linarith [mul_comm ‖w‖ ‖fderiv ℝ f w‖]

lemma intervalIntegrable_pow_smul_comp_smul {ρ a : ℝ} {k : ℕ} {f : ℂ → A} (hρ : 0 < ρ) (hak : -1 < a + k)
    (hf : ScaledDerivBigONearOrigin a ρ f) {z : ℂ} (hz : z ∈ puncturedDisc (2 * ρ)) :
    IntervalIntegrable (fun s : ℝ => s ^ k • f (s • z)) volume 0 1 := by
  obtain ⟨⟨C0, h0⟩, -⟩ := exists_norm_le_rpow_and_norm_fderiv_le hf
  have hc : ContinuousOn f (puncturedDisc (2 * ρ)) := hf.1.continuousOn
  obtain ⟨hz0, hz1⟩ := mem_puncturedDisc.1 hz
  obtain ⟨K, M, hK, hM, hd⟩ := exists_norm_comp_smul_le_rpow_add ρ hρ f C0 a ‖z‖ ‖z‖ hc h0 (norm_pos_iff.2 hz0) hz1
  exact intervalIntegrable_of_norm_le_rpow_add _ ((k : ℝ) + a) K M (by linarith) (continuousOn_pow_smul_comp_smul f hc hz k) fun s hs => by
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hs.1.le _)]
    exact pow_mul_le_rpow_add_of_le hs k hK hM (hd z le_rfl le_rfl s hs)

lemma hasFDerivAt_radialMomentIntegral [CompleteSpace A] {ρ a : ℝ} {k : ℕ} {f : ℂ → A} (hρ : 0 < ρ) (hak : -1 < a + k)
    (hf : ScaledDerivBigONearOrigin a ρ f) {z0 : ℂ} (hz0 : z0 ∈ puncturedDisc (2 * ρ)) :
    HasFDerivAt (radialMomentIntegral k f) (smulReCLM (radialMomentIntegral (k + 1) (derivAlongReal f) z0) + smulImCLM (radialMomentIntegral (k + 1) (derivAlongImag f) z0)) z0 := by
  obtain ⟨-, ⟨C1, h1⟩⟩ := exists_norm_le_rpow_and_norm_fderiv_le hf
  have hopen := isOpen_puncturedDisc (2 * ρ)
  have hc1 : ContDiffOn ℝ 1 f (puncturedDisc (2 * ρ)) := hf.1.of_le (by exact_mod_cast le_top)
  have hcf : ContinuousOn f (puncturedDisc (2 * ρ)) := hc1.continuousOn
  have hcd : ContinuousOn (fderiv ℝ f) (puncturedDisc (2 * ρ)) :=
    hc1.continuousOn_fderiv_of_isOpen hopen le_rfl
  have hdf : DifferentiableOn ℝ f (puncturedDisc (2 * ρ)) := hc1.differentiableOn (by norm_num)
  obtain ⟨hz0ne, hz0lt⟩ := mem_puncturedDisc.1 hz0
  have hrpos : 0 < ‖z0‖ := norm_pos_iff.2 hz0ne
  set ε := min (‖z0‖ / 2) ((2 * ρ - ‖z0‖) / 2) with hε
  have hεpos : 0 < ε := lt_min (by linarith) (by linarith)
  have hε1 : ε ≤ ‖z0‖ / 2 := min_le_left _ _
  have hε2 : ε ≤ (2 * ρ - ‖z0‖) / 2 := min_le_right _ _
  have hball : ∀ z ∈ ball z0 ε, ‖z0‖ / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ (‖z0‖ + 2 * ρ) / 2 := by
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz
    have e1 := norm_sub_norm_le z z0
    have e2 := norm_sub_norm_le z0 z
    rw [norm_sub_rev z0 z] at e2
    constructor <;> linarith
  have hmem : ∀ z ∈ ball z0 ε, z ∈ puncturedDisc (2 * ρ) := by
    intro z hz
    obtain ⟨e1, e2⟩ := hball z hz
    rw [mem_puncturedDisc]
    exact ⟨norm_pos_iff.1 (by linarith), by linarith⟩
  obtain ⟨K1, M1, hK1, hM1, hd1⟩ :=
    exists_norm_comp_smul_le_rpow_add ρ hρ (fderiv ℝ f) C1 (a - 1) (‖z0‖ / 2) ((‖z0‖ + 2 * ρ) / 2) hcd h1 (by linarith) (by linarith)
  have hb1 : -1 < ((k + 1 : ℕ) : ℝ) + (a - 1) := by push_cast; linarith
  have hF'int : IntervalIntegrable (fun s : ℝ => s ^ (k + 1) • fderiv ℝ f (s • z0)) volume 0 1 :=
    intervalIntegrable_of_norm_le_rpow_add _ _ K1 M1 hb1 (continuousOn_pow_smul_comp_smul _ hcd hz0 (k + 1)) fun s hs => by
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hs.1.le _)]
      exact pow_mul_le_rpow_add_of_le hs (k + 1) hK1 hM1 (hd1 z0 (by linarith) (by linarith) s hs)
  have key := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume)
    (a := 0) (b := 1) (F := fun z s => s ^ k • f (s • z))
    (F' := fun z s => s ^ (k + 1) • fderiv ℝ f (s • z))
    (bound := fun s => K1 * s ^ (((k + 1 : ℕ) : ℝ) + (a - 1)) + M1)
    (ball_mem_nhds z0 hεpos) ?meas (intervalIntegrable_pow_smul_comp_smul hρ hak hf hz0) ?meas' ?bd ?bint ?diff
  · have heq : (∫ s in (0 : ℝ)..1, s ^ (k + 1) • fderiv ℝ f (s • z0)) =
        smulReCLM (radialMomentIntegral (k + 1) (derivAlongReal f) z0) + smulImCLM (radialMomentIntegral (k + 1) (derivAlongImag f) z0) := by
      refine ContinuousLinearMap.ext fun w => ?_
      have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by
        apply Complex.ext <;> simp
      conv_lhs => rw [hw]
      rw [map_add, map_smul, map_smul, ContinuousLinearMap.intervalIntegral_apply hF'int,
        ContinuousLinearMap.intervalIntegral_apply hF'int]
      simp only [ContinuousLinearMap.add_apply, smulReCLM_apply, smulImCLM_apply, ContinuousLinearMap.smul_apply]
      rfl
    rw [heq] at key
    exact key
  case meas =>
    filter_upwards [ball_mem_nhds z0 hεpos] with z hz
    rw [uIoc_of_le zero_le_one]
    exact (continuousOn_pow_smul_comp_smul f hcf (hmem z hz) k).aestronglyMeasurable measurableSet_Ioc
  case meas' =>
    rw [uIoc_of_le zero_le_one]
    exact (continuousOn_pow_smul_comp_smul _ hcd hz0 (k + 1)).aestronglyMeasurable measurableSet_Ioc
  case bd =>
    refine ae_of_all _ fun s hs z hz => ?_
    rw [uIoc_of_le zero_le_one] at hs
    obtain ⟨e1, e2⟩ := hball z hz
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hs.1.le _)]
    exact pow_mul_le_rpow_add_of_le hs (k + 1) hK1 hM1 (hd1 z e1 e2 s hs)
  case bint =>
    exact ((intervalIntegral.intervalIntegrable_rpow' hb1).const_mul K1).add intervalIntegrable_const
  case diff =>
    refine ae_of_all _ fun s hs z hz => ?_
    rw [uIoc_of_le zero_le_one] at hs
    exact hasFDerivAt_pow_smul_comp_smul f k s z (hdf.differentiableAt (hopen.mem_nhds (smul_mem_puncturedDisc (hmem z hz) hs)))

lemma norm_radialMomentIntegral_le [CompleteSpace A] {ρ a C : ℝ} {k : ℕ} {f : ℂ → A} (hak : -1 < a + k)
    (hC : ∀ w : ℂ, w ≠ 0 → ‖w‖ ≤ ρ → ‖f w‖ ≤ C * ‖w‖ ^ a) {z : ℂ} (hz : z ≠ 0) (hzρ : ‖z‖ ≤ ρ) :
    ‖radialMomentIntegral k f z‖ ≤ (C * ∫ s in (0 : ℝ)..1, s ^ ((k : ℝ) + a)) * ‖z‖ ^ a := by
  have hb : -1 < (k : ℝ) + a := by linarith
  have hI : IntervalIntegrable (fun s : ℝ => C * ‖z‖ ^ a * s ^ ((k : ℝ) + a)) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' hb).const_mul _
  have hle : ∀ᵐ s ∂volume, s ∈ Ioc (0 : ℝ) 1 →
      ‖s ^ k • f (s • z)‖ ≤ C * ‖z‖ ^ a * s ^ ((k : ℝ) + a) := by
    refine ae_of_all _ fun s hs => ?_
    have hs0 := hs.1
    have hne : s • z ≠ 0 := smul_ne_zero hs0.ne' hz
    have hn : ‖s • z‖ = s * ‖z‖ := by rw [norm_smul, Real.norm_of_nonneg hs0.le]
    have hle : ‖s • z‖ ≤ ρ := by
      rw [hn]; exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans hzρ
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hs0.le _)]
    calc s ^ k * ‖f (s • z)‖ ≤ s ^ k * (C * ‖s • z‖ ^ a) :=
          mul_le_mul_of_nonneg_left (hC _ hne hle) (pow_nonneg hs0.le _)
      _ = C * ‖z‖ ^ a * s ^ ((k : ℝ) + a) := by
        rw [hn, Real.mul_rpow hs0.le (norm_nonneg _), Real.rpow_add hs0, Real.rpow_natCast]; ring
  have := intervalIntegral.norm_integral_le_of_norm_le zero_le_one hle hI
  calc ‖radialMomentIntegral k f z‖ ≤ _ := this
    _ = _ := by rw [intervalIntegral.integral_const_mul]; ring

end RadialMomentIntegral
end MonopoleEquations
