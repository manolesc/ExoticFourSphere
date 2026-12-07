import MonopoleEquations.RadialAndCylinderGauges.CylinderCoverGluing
import MonopoleEquations.RadialAndCylinderGauges.HorizontalStripIntegrability
open MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace ExponentialStripIntegrability

lemma integrableOn_compl_zero_iff_integrableOn_strip_of_exp {F Fz : ℂ → ℝ} (hz : ∀ w, F w = Fz (Complex.exp w) * ‖Complex.exp w‖ ^ 2) :
    IntegrableOn Fz ({0}ᶜ : Set ℂ) ↔ IntegrableOn F (openHorizontalStrip (-Real.pi) Real.pi) := by
  rw [← integrableOn_slitPlane_iff_compl_zero, ← exp_image_openHorizontalStrip, integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    (measurableSet_openHorizontalStrip _ _) (f' := fun w => mulRealCLM (Complex.exp w))
    (fun w _ => ((Complex.hasDerivAt_exp w).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt) injOn_exp_openHorizontalStrip Fz]
  have : (fun x => |(mulRealCLM (Complex.exp x)).det| • Fz (Complex.exp x)) = F := by
    funext x; rw [det_mulRealCLM, hz, abs_of_nonneg (sq_nonneg _), smul_eq_mul, mul_comm]
  rw [this]

lemma two_div_three_eq_ofReal : (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) := by push_cast; ring
lemma three_div_two_eq_ofReal : (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) := by push_cast; ring
lemma im_two_div_three_mul (w : ℂ) : (2 / 3 * w).im = 2 / 3 * w.im := by rw [two_div_three_eq_ofReal, Complex.im_ofReal_mul]
lemma im_three_div_two_mul (w : ℂ) : (3 / 2 * w).im = 3 / 2 * w.im := by rw [three_div_two_eq_ofReal, Complex.im_ofReal_mul]
lemma norm_two_div_three : ‖(2 / 3 : ℂ)‖ = 2 / 3 := by rw [two_div_three_eq_ofReal, Complex.norm_real]; norm_num

lemma hasDerivAt_exp_two_div_three_mul (w : ℂ) :
    HasDerivAt (fun x : ℂ => Complex.exp (2 / 3 * x)) (Complex.exp (2 / 3 * w) * (2 / 3)) w := by
  simpa only [mul_one] using ((hasDerivAt_id' w).const_mul (2 / 3 : ℂ)).cexp

lemma exp_two_div_three_mul_image_strip : (fun x : ℂ => Complex.exp (2 / 3 * x)) '' openHorizontalStrip (-(3 * Real.pi / 2)) (3 * Real.pi / 2) =
    Complex.slitPlane := by
  ext z; constructor
  · rintro ⟨w, ⟨h1, h2⟩, rfl⟩
    rw [← exp_image_openHorizontalStrip]
    refine ⟨2 / 3 * w, ⟨?_, ?_⟩, rfl⟩ <;> rw [im_two_div_three_mul] <;> linarith
  · intro hz; rw [← exp_image_openHorizontalStrip] at hz
    obtain ⟨v, ⟨h1, h2⟩, rfl⟩ := hz
    refine ⟨3 / 2 * v, ⟨?_, ?_⟩, ?_⟩
    · rw [im_three_div_two_mul]; linarith
    · rw [im_three_div_two_mul]; linarith
    · show Complex.exp (2 / 3 * (3 / 2 * v)) = Complex.exp v
      congr 1; ring

lemma injOn_exp_two_div_three_mul_strip : InjOn (fun x : ℂ => Complex.exp (2 / 3 * x)) (openHorizontalStrip (-(3 * Real.pi / 2)) (3 * Real.pi / 2)) := by
  intro x hx y hy h
  have hx' : 2 / 3 * x ∈ openHorizontalStrip (-Real.pi) Real.pi := by
    obtain ⟨h1, h2⟩ := hx; constructor <;> rw [im_two_div_three_mul] <;> linarith
  have hy' : 2 / 3 * y ∈ openHorizontalStrip (-Real.pi) Real.pi := by
    obtain ⟨h1, h2⟩ := hy; constructor <;> rw [im_two_div_three_mul] <;> linarith
  have := injOn_exp_openHorizontalStrip hx' hy' h
  exact mul_left_cancel₀ (by norm_num) this

lemma integrable_iff_integrableOn_strip_of_exp_two_div_three_mul {F Fu : ℂ → ℝ}
    (hu : ∀ w, F w = Fu (Complex.exp (2 / 3 * w)) * (2 / 3 * ‖Complex.exp (2 / 3 * w)‖) ^ 2) :
    Integrable Fu ↔ IntegrableOn F (openHorizontalStrip (-(3 * Real.pi / 2)) (3 * Real.pi / 2)) := by
  rw [← integrableOn_slitPlane_iff_integrable, ← exp_two_div_three_mul_image_strip, integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    (measurableSet_openHorizontalStrip _ _) (f' := fun w => mulRealCLM (Complex.exp (2 / 3 * w) * (2 / 3)))
    (fun w _ => ((hasDerivAt_exp_two_div_three_mul w).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt) injOn_exp_two_div_three_mul_strip Fu]
  have : (fun x => |(mulRealCLM (Complex.exp (2 / 3 * x) * (2 / 3))).det| • Fu (Complex.exp (2 / 3 * x))) = F := by
    funext x
    rw [det_mulRealCLM, hu, abs_of_nonneg (sq_nonneg _), smul_eq_mul, norm_mul, norm_two_div_three]
    ring
  rw [this]

end ExponentialStripIntegrability

namespace PlanarFieldEquations
open ExponentialStripIntegrability

theorem planeIntegrabilityEquivalence_true : PlaneIntegrabilityEquivalence := by
  intro F Fz Fu _ hp hz hu
  rw [show puncturedPlane = ({0}ᶜ : Set ℂ) from rfl, integrableOn_compl_zero_iff_integrableOn_strip_of_exp hz, integrable_iff_integrableOn_strip_of_exp_two_div_three_mul (F := F) (Fu := Fu) (fun w => hu w)]
  exact integrableOn_strip_two_pi_iff_three_pi hp

instance instFactPlaneIntegrabilityEquivalence : Fact PlaneIntegrabilityEquivalence := ⟨planeIntegrabilityEquivalence_true⟩

end PlanarFieldEquations
end MonopoleEquations
