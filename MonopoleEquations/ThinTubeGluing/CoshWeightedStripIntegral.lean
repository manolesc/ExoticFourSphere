import MonopoleEquations.RadialAndCylinderGauges.ExponentialStripIntegrability
import MonopoleEquations.ThinTubeGluing.TipCutoffConfiguration
open scoped ContDiff Topology
open MeasureTheory Filter Set
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations ExponentialStripIntegrability BranchedCoverPerturbedEquations
namespace CutoffModelSolution

def stripThreeHalvesPi : Set ℂ := openHorizontalStrip (-(3 * Real.pi / 2)) (3 * Real.pi / 2)
def stripPi : Set ℂ := openHorizontalStrip (-Real.pi) Real.pi

theorem threeHalvesPow_expTwoThirds {w : ℂ} (hw : w ∈ stripThreeHalvesPi) : threeHalvesPow (expTwoThirds w) = Complex.exp w := by
  have h1 : -Real.pi < (2 / 3 * w).im := by rw [im_two_div_three_mul]; have := hw.1; linarith
  have h2 : (2 / 3 * w).im ≤ Real.pi := by rw [im_two_div_three_mul]; have := hw.2; linarith
  rw [threeHalvesPow, expTwoThirds, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _), Complex.log_exp h1 h2]
  congr 1; ring

theorem volumeDensity_expTwoThirds_mul_sq_eq [Fact EquationsChartCompatibility] (w : ℂ) :
    branchedCoverMetric.volumeDensity (expTwoThirds w) * (2 / 3 * ‖expTwoThirds w‖) ^ 2 = (warpedMetric 0).volumeDensity (Complex.exp w) * ‖Complex.exp w‖ ^ 2 := by
  have he0 : ∀ z : ℂ, ((fun _ : ℂ => (0 : BoundedPolynomialMap)) z).IsEquivariant := fun z g _ => boundedPolynomialMap_conjugate_zero _
  have hC := (Fact.out : EquationsChartCompatibility) 1 3 (fun _ => 0) (fun _ => 0) (fun _ => 0) contDiffOn_const contDiffOn_const he0
  have h1 := (hC.2.1 0 ⟨le_rfl, zero_le_one⟩ w).2.2.2.2
  have h2 := (hC.2.2 (fun z => (boundedPolynomialMap_conjugate_zero _).symm) w).2.2.2.2
  rw [← h2, h1]

theorem warpedMetric_zero_volumeDensity_eq_coshWeight [Fact InterpolatedMetricFamilyProperties] {z : ℂ} (h : 1 ≤ ‖z‖) : (warpedMetric 0).volumeDensity z = coshWeight z := by
  obtain ⟨hσ, hP, hQ⟩ := (((Fact.out : InterpolatedMetricFamilyProperties).2.2.2.2.2.1 0 ⟨le_rfl, zero_le_one⟩).2.2.2.2 z).1 h
  simp [WarpedMetric.volumeDensity, WarpedMetric.fiberWarpProduct, hσ, hP, hQ, coshWeight]

theorem integrableOn_and_setIntegral_preimage_add_of_periodic {F : ℂ → ℝ} {c : ℂ} (hF : ∀ w, F (w + c) = F w) (s : Set ℂ) :
    (IntegrableOn F ((fun w => w + c) ⁻¹' s) ↔ IntegrableOn F s) ∧
      ∫ w in (fun w => w + c) ⁻¹' s, F w = ∫ w in s, F w := by
  have hmp := measurePreserving_add_right (volume : Measure ℂ) c
  have hfun : (F ∘ fun w => w + c) = F := funext hF
  have h1 := hmp.integrableOn_comp_preimage (measurableEmbedding_addRight c) (f := F) (s := s)
  rw [hfun] at h1
  refine ⟨h1, ?_⟩
  have h2 := hmp.setIntegral_preimage_emb (measurableEmbedding_addRight c) F s
  simpa [hF] using h2

theorem coshWeight_pos (z : ℂ) : 0 < coshWeight z := mul_pos (Real.cosh_pos _) (Real.cosh_pos _)

theorem integral_comp_threeHalvesPow_mul_volumeDensity_le [Fact EquationsChartCompatibility] [Fact InterpolatedMetricFamilyProperties] {G : ℂ → ℝ} (hG0 : ∀ z, 0 ≤ G z) (hG1 : ∀ z, ‖z‖ < 1 → G z = 0)
    (hGi : Integrable (fun z => coshWeight z * G z)) :
    Integrable (fun u => G (threeHalvesPow u) * branchedCoverMetric.volumeDensity u) ∧ ∫ u, G (threeHalvesPow u) * branchedCoverMetric.volumeDensity u ≤ 2 * ∫ z, coshWeight z * G z := by
  set Fz : ℂ → ℝ := fun z => coshWeight z * G z with hFz
  set H : ℂ → ℝ := fun w => Fz (Complex.exp w) * ‖Complex.exp w‖ ^ 2 with hHd
  set Fu : ℂ → ℝ := fun u => G (threeHalvesPow u) * branchedCoverMetric.volumeDensity u with hFu
  have hHnn : ∀ w, 0 ≤ H w := fun w =>
    mul_nonneg (mul_nonneg (coshWeight_pos _).le (hG0 _)) (sq_nonneg _)
  have hHp : ∀ w, H (w + 2 * piMulI) = H w := fun w => by simp only [hHd, exp_add_two_mul_piMulI]
  have hHm : ∀ w, H (w + -(2 * piMulI)) = H w := fun w => by
    rw [← hHp (w + -(2 * piMulI))]; congr 1; ring
  have hid : ∀ w ∈ stripThreeHalvesPi, |(mulRealCLM (Complex.exp (2 / 3 * w) * (2 / 3))).det| • Fu (Complex.exp (2 / 3 * w)) = H w := by
    intro w hw
    rw [det_mulRealCLM, abs_of_nonneg (sq_nonneg _), smul_eq_mul, norm_mul, norm_two_div_three]
    have hz := threeHalvesPow_expTwoThirds hw
    have hv := volumeDensity_expTwoThirds_mul_sq_eq w
    simp only [hFu, hHd, hFz]
    rw [show Complex.exp (2 / 3 * w) = expTwoThirds w from rfl, hz]
    by_cases h1 : 1 ≤ ‖Complex.exp w‖
    · rw [warpedMetric_zero_volumeDensity_eq_coshWeight h1] at hv
      calc (‖expTwoThirds w‖ * (2 / 3)) ^ 2 * (G (Complex.exp w) * branchedCoverMetric.volumeDensity (expTwoThirds w))
          = G (Complex.exp w) * (branchedCoverMetric.volumeDensity (expTwoThirds w) * (2 / 3 * ‖expTwoThirds w‖) ^ 2) := by ring
        _ = _ := by rw [hv]; ring
    · rw [hG1 _ (lt_of_not_ge h1)]; simp
  have hH0 : IntegrableOn H stripPi := (integrableOn_compl_zero_iff_integrableOn_strip_of_exp (F := H) (Fz := Fz) (fun w => rfl)).mp hGi.integrableOn
  have hA : (fun w => w + 2 * piMulI) ⁻¹' openHorizontalStrip (Real.pi / 2) Real.pi = openHorizontalStrip (-(3 * Real.pi / 2)) (-Real.pi) := by
    ext w; simp only [mem_preimage, openHorizontalStrip, mem_setOf_eq, piMulI, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]; norm_num; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have hB : (fun w => w + -(2 * piMulI)) ⁻¹' openHorizontalStrip (-Real.pi) (-(Real.pi / 2)) = openHorizontalStrip Real.pi (3 * Real.pi / 2) := by
    ext w; simp only [mem_preimage, openHorizontalStrip, mem_setOf_eq, piMulI, Complex.add_im, Complex.neg_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; norm_num; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have hsubA : openHorizontalStrip (Real.pi / 2) Real.pi ⊆ stripPi := fun w hw => ⟨by linarith [hw.1, Real.pi_pos], hw.2⟩
  have hsubB : openHorizontalStrip (-Real.pi) (-(Real.pi / 2)) ⊆ stripPi := fun w hw => ⟨hw.1, by linarith [hw.2, Real.pi_pos]⟩
  obtain ⟨hAi, hAe⟩ := integrableOn_and_setIntegral_preimage_add_of_periodic hHp (openHorizontalStrip (Real.pi / 2) Real.pi)
  obtain ⟨hBi, hBe⟩ := integrableOn_and_setIntegral_preimage_add_of_periodic hHm (openHorizontalStrip (-Real.pi) (-(Real.pi / 2)))
  rw [hA] at hAi hAe
  rw [hB] at hBi hBe
  have hHA : IntegrableOn H (openHorizontalStrip (-(3 * Real.pi / 2)) (-Real.pi)) := hAi.mpr (hH0.mono_set hsubA)
  have hHupper : IntegrableOn H (openHorizontalStrip Real.pi (3 * Real.pi / 2)) := hBi.mpr (hH0.mono_set hsubB)
  have hae : stripThreeHalvesPi =ᵐ[volume] (openHorizontalStrip (-(3 * Real.pi / 2)) (-Real.pi) ∪ stripPi ∪ openHorizontalStrip Real.pi (3 * Real.pi / 2) : Set ℂ) := by
    rw [ae_eq_set]
    constructor
    · apply measure_mono_null (t := {w : ℂ | w.im = -Real.pi} ∪ {w : ℂ | w.im = Real.pi})
      · intro w hw
        obtain ⟨⟨h1, h2⟩, hn⟩ := hw
        simp only [stripPi, openHorizontalStrip, mem_union, mem_setOf_eq, not_or, not_and_or, not_lt] at hn ⊢
        rcases lt_trichotomy w.im (-Real.pi) with h | h | h
        · exfalso; rcases hn.1.1 with h' | h' <;> linarith
        · exact Or.inl h
        · rcases lt_trichotomy w.im Real.pi with h' | h' | h'
          · exfalso; rcases hn.1.2 with h'' | h'' <;> linarith
          · exact Or.inr h'
          · exfalso; rcases hn.2 with h'' | h'' <;> linarith
      · exact measure_union_null (volume_setOf_im_eq _) (volume_setOf_im_eq _)
    · apply measure_mono_null (t := (∅ : Set ℂ)) _ measure_empty
      intro w ⟨hw, hn⟩
      apply hn
      have hπ := Real.pi_pos
      rcases hw with (h | h) | h
      · exact ⟨h.1, by linarith [h.2]⟩
      · exact ⟨by linarith [h.1], by linarith [h.2]⟩
      · exact ⟨by linarith [h.1], h.2⟩
  have hmB : MeasurableSet (openHorizontalStrip Real.pi (3 * Real.pi / 2)) := measurableSet_openHorizontalStrip _ _
  have hm0 : MeasurableSet stripPi := measurableSet_openHorizontalStrip _ _
  have hS3i : IntegrableOn H stripThreeHalvesPi := ((hHA.union hH0).union hHupper).congr_set_ae hae
  have hd1 : Disjoint (openHorizontalStrip (-(3 * Real.pi / 2)) (-Real.pi)) stripPi := by
    rw [Set.disjoint_left]; intro w h1 h2; linarith [h1.2, h2.1]
  have hd2 : Disjoint (openHorizontalStrip (-(3 * Real.pi / 2)) (-Real.pi) ∪ stripPi) (openHorizontalStrip Real.pi (3 * Real.pi / 2)) := by
    rw [Set.disjoint_left]; intro w h1 h2
    rcases h1 with h1 | h1
    · linarith [h1.2, h2.1, Real.pi_pos]
    · linarith [h1.2, h2.1]
  have hdAB : Disjoint (openHorizontalStrip (Real.pi / 2) Real.pi) (openHorizontalStrip (-Real.pi) (-(Real.pi / 2))) := by
    rw [Set.disjoint_left]; intro w h1 h2; linarith [h1.1, h2.2, Real.pi_pos]
  have hI3 : ∫ w in stripThreeHalvesPi, H w ≤ 2 * ∫ w in stripPi, H w := by
    have e1 := setIntegral_congr_set (f := H) hae
    have e2 := setIntegral_union (f := H) hd2 hmB (hHA.union hH0) hHupper
    have e3 := setIntegral_union (f := H) hd1 hm0 hHA hH0
    have hu := setIntegral_union (f := H) hdAB (measurableSet_openHorizontalStrip _ _) (hH0.mono_set hsubA) (hH0.mono_set hsubB)
    have hmo := setIntegral_mono_set (f := H) hH0 (Eventually.of_forall fun w => hHnn w)
        (HasSubset.Subset.eventuallyLE (union_subset hsubA hsubB))
    linarith
  have hslit : Complex.slitPlane =ᵐ[volume] (univ : Set ℂ) := by
    rw [ae_eq_set]
    refine ⟨by simp, ?_⟩
    apply measure_mono_null (t := {w : ℂ | w.im = 0}) _ (volume_setOf_im_eq 0)
    intro z ⟨_, hz⟩
    rw [Complex.mem_slitPlane_iff] at hz
    push_neg at hz
    exact hz.2
  have hZ : ∫ w in stripPi, H w = ∫ z, Fz z := by
    have h := integral_image_eq_integral_abs_det_fderiv_smul volume (measurableSet_openHorizontalStrip (-Real.pi) Real.pi)
      (f' := fun w => mulRealCLM (Complex.exp w))
      (fun w _ => ((Complex.hasDerivAt_exp w).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt) injOn_exp_openHorizontalStrip Fz
    rw [exp_image_openHorizontalStrip, setIntegral_congr_set hslit, setIntegral_univ] at h
    rw [h]
    refine setIntegral_congr_fun (measurableSet_openHorizontalStrip _ _) (fun w _ => ?_)
    simp only [hHd, det_mulRealCLM, smul_eq_mul]
    rw [abs_of_nonneg (sq_nonneg _)]
    ring
  have hU1 := integral_image_eq_integral_abs_det_fderiv_smul volume (measurableSet_openHorizontalStrip (-(3 * Real.pi / 2)) (3 * Real.pi / 2))
    (f' := fun w => mulRealCLM (Complex.exp (2 / 3 * w) * (2 / 3)))
    (fun w _ => ((hasDerivAt_exp_two_div_three_mul w).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt) injOn_exp_two_div_three_mul_strip Fu
  rw [exp_two_div_three_mul_image_strip, setIntegral_congr_set hslit, setIntegral_univ] at hU1
  have hU2 : ∫ u, Fu u = ∫ w in stripThreeHalvesPi, H w := by
    rw [hU1]; exact setIntegral_congr_fun (measurableSet_openHorizontalStrip _ _) hid
  have hUi : Integrable Fu := by
    rw [← integrableOn_slitPlane_iff_integrable, ← exp_two_div_three_mul_image_strip, integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
      (measurableSet_openHorizontalStrip _ _) (f' := fun w => mulRealCLM (Complex.exp (2 / 3 * w) * (2 / 3)))
      (fun w _ => ((hasDerivAt_exp_two_div_three_mul w).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt) injOn_exp_two_div_three_mul_strip Fu]
    exact hS3i.congr_fun (fun w hw => (hid w hw).symm) (measurableSet_openHorizontalStrip _ _)
  refine ⟨hUi, ?_⟩
  show ∫ u, Fu u ≤ 2 * ∫ z, Fz z
  rw [hU2, ← hZ]; exact hI3

end CutoffModelSolution
end MonopoleEquations
