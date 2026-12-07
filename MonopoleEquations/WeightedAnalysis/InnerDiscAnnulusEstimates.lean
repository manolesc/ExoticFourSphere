import MonopoleEquations.WeightedAnalysis.PuncturedPlaneCutoffs
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
open WeightedPuncturedPlane
namespace PuncturedPlaneCutoffEstimates

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

def innerDisc : Set ℂ := {z : ℂ | ‖z‖ < 1 / 4}
def middleAnnulus : Set ℂ := {z : ℂ | 1 / 8 ≤ ‖z‖ ∧ ‖z‖ ≤ 2}
theorem measurableSet_innerDisc : MeasurableSet innerDisc := measurableSet_lt measurable_norm measurable_const
theorem measurableSet_middleAnnulus : MeasurableSet middleAnnulus :=
  (measurableSet_le measurable_const measurable_norm).inter (measurableSet_le measurable_norm measurable_const)

theorem differentiableAt_of_isRapidlyDecaying {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {f : ℂ → A} (hf : IsRapidlyDecaying f)
    {z : ℂ} (hz : z ∈ originComplement) : DifferentiableAt ℝ f z :=
  ((hf 0).contDiffOn.contDiffAt (isOpen_puncturedPlane.mem_nhds hz)).differentiableAt (by simp)

theorem fderiv_smul_apply {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {φ : ℂ → ℝ} {f : ℂ → A}
    {z : ℂ} (hφ : DifferentiableAt ℝ φ z) (hf : DifferentiableAt ℝ f z) (v : ℂ) :
    fderiv ℝ (fun w => φ w • f w) z v = φ z • fderiv ℝ f z v + fderiv ℝ φ z v • f z := by
  rw [show (fun w => φ w • f w) = φ • f from rfl, (hφ.hasFDerivAt.smul hf.hasFDerivAt).fderiv]
  simp

theorem fderiv_norm_sq_comp_apply {g : ℂ → W} {z : ℂ} (hg : DifferentiableAt ℝ g z) (v : ℂ) :
    fderiv ℝ (fun w => ‖g w‖ ^ 2) z v = 2 * ⟪g z, fderiv ℝ g z v⟫ := by
  rw [hg.hasFDerivAt.norm_sq.fderiv]
  simp

theorem norm_add_smul_sq_sub_mul_inner (a b : W) (η : ℝ) :
    ‖a + η • b‖ ^ 2 - η * (2 * ⟪b, a⟫) = ‖a‖ ^ 2 + η ^ 2 * ‖b‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, inner_smul_right, real_inner_comm, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

theorem norm_add_sq_le (a b : W) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  nlinarith [norm_add_le a b, norm_nonneg (a + b), sq_nonneg (‖a‖ - ‖b‖), norm_nonneg a, norm_nonneg b]

theorem norm_apply_add_smul_sq_div_le (L : ℂ →L[ℝ] W) (b : W) (η : ℝ) {z : ℂ} (hz : z ≠ 0) :
    ‖L z + η • b‖ ^ 2 / ‖z‖ ^ 2 ≤ 2 * ‖L‖ ^ 2 + 2 * η ^ 2 * (‖b‖ ^ 2 / ‖z‖ ^ 2) := by
  have ht : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have e1 := norm_add_sq_le (L z) (η • b)
  have e2 : ‖L z‖ ≤ ‖L‖ * ‖z‖ := L.le_opNorm z
  have e3 : ‖L z‖ ^ 2 ≤ ‖L‖ ^ 2 * ‖z‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) e2 2
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at e1
  rw [div_le_iff₀ (by positivity)]
  have : (2 * ‖L‖ ^ 2 + 2 * η ^ 2 * (‖b‖ ^ 2 / ‖z‖ ^ 2)) * ‖z‖ ^ 2 =
      2 * ‖L‖ ^ 2 * ‖z‖ ^ 2 + 2 * η ^ 2 * ‖b‖ ^ 2 := by
    field_simp
  rw [this]; nlinarith

theorem lengthScale_eq_norm_of_norm_lt [Fact ScaleFunctionsProperties] {z : ℂ} (hz : z ∈ originComplement) (h : ‖z‖ < 1 / 4) : lengthScale z = ‖z‖ := by
  obtain ⟨-, -, -, h4, -⟩ := (Fact.out : ScaleFunctionsProperties)
  exact ((h4 z hz).2.2 (by linarith)).1

theorem sq_mul_integral_div_norm_sq_le_of_small_support [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] [Fact IntegralDerivVanishes] (η : ℝ) {g : ℂ → W} (hg : IsRapidlyDecaying g)
    (hs : ∀ z, 1 / 4 ≤ ‖z‖ → g z = 0) :
    Integrable (fun z => ‖g z‖ ^ 2 / ‖z‖ ^ 2) ∧
    Integrable (fun z => ‖fderiv ℝ g z z + η • g z‖ ^ 2 / ‖z‖ ^ 2) ∧
    η ^ 2 * ∫ z, ‖g z‖ ^ 2 / ‖z‖ ^ 2 ≤ ∫ z, ‖fderiv ℝ g z z + η • g z‖ ^ 2 / ‖z‖ ^ 2 := by
  have hJ := integrable_weightedJetDensity hg
  have hsm := (hg 0).contDiffOn
  have hgc : ContinuousOn g originComplement := hsm.continuousOn
  have hDc : ContinuousOn (fderiv ℝ g) originComplement := hsm.continuousOn_fderiv_of_isOpen isOpen_puncturedPlane (by simp)
  have hrc : ContinuousOn (fun z : ℂ => ‖z‖ ^ 2) originComplement := (continuous_norm.pow 2).continuousOn
  have hr0 : ∀ z ∈ originComplement, ‖z‖ ^ 2 ≠ 0 := fun z hz => pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  have hh := isRapidlyDecaying_norm_sq hg
  have hhD : ContinuousOn (fderiv ℝ fun w => ‖g w‖ ^ 2) originComplement :=
    (hh 0).contDiffOn.continuousOn_fderiv_of_isOpen isOpen_puncturedPlane (by simp)
  have p1 : ∀ z ∈ originComplement, ‖g z‖ ^ 2 / ‖z‖ ^ 2 ≤ weightedJetDensity g z := by
    intro z hz
    by_cases h0 : g z = 0
    · rw [h0, norm_zero]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
      exact weightedJetDensity_nonneg g z
    · have ht : ‖z‖ < 1 / 4 := by by_contra hc; exact h0 (hs z (not_lt.mp hc))
      rw [← lengthScale_eq_norm_of_norm_lt hz ht]; exact norm_sq_div_lengthScale_sq_le_weightedJetDensity g z
  have i1 : Integrable (fun z => ‖g z‖ ^ 2 / ‖z‖ ^ 2) := by
    refine hJ.mono' (aestronglyMeasurable_of_continuousOn_puncturedPlane ((hgc.norm.pow 2).div hrc hr0)) ?_
    filter_upwards [ae_mem_puncturedPlane] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact p1 z hz
  have i2 : Integrable (fun z => ‖fderiv ℝ g z z + η • g z‖ ^ 2 / ‖z‖ ^ 2) := by
    refine (hJ.const_mul (2 + 2 * η ^ 2)).mono' (aestronglyMeasurable_of_continuousOn_puncturedPlane
      ((((hDc.clm_apply continuousOn_id).add (hgc.const_smul η)).norm.pow 2).div hrc hr0)) ?_
    filter_upwards [ae_mem_puncturedPlane] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have e := norm_apply_add_smul_sq_div_le (fderiv ℝ g z) (g z) η hz
    have e1 := norm_fderiv_sq_le_weightedJetDensity g z
    have e2 := mul_le_mul_of_nonneg_left (p1 z hz) (sq_nonneg η)
    nlinarith [sq_nonneg η]
  have pG : ∀ z ∈ originComplement, |fderiv ℝ (fun w => ‖g w‖ ^ 2) z z / ‖z‖ ^ 2| ≤ weightedJetDensity g z := by
    intro z hz
    rw [fderiv_norm_sq_comp_apply (differentiableAt_of_isRapidlyDecaying hg hz)]
    by_cases h0 : g z = 0
    · rw [h0]; simp only [inner_zero_left, mul_zero, zero_div, abs_zero]; exact weightedJetDensity_nonneg g z
    · have ht : ‖z‖ < 1 / 4 := by by_contra hc; exact h0 (hs z (not_lt.mp hc))
      have htp : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hJe : weightedJetDensity g z = ‖g z‖ ^ 2 / ‖z‖ ^ 2 + ‖fderiv ℝ g z‖ ^ 2 := by rw [weightedJetDensity, lengthScale_eq_norm_of_norm_lt hz ht]
      rw [hJe, abs_div, abs_of_pos (by positivity : (0:ℝ) < ‖z‖ ^ 2), div_le_iff₀ (by positivity)]
      have e1 : |⟪g z, fderiv ℝ g z z⟫| ≤ ‖g z‖ * (‖fderiv ℝ g z‖ * ‖z‖) :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left ((fderiv ℝ g z).le_opNorm z) (norm_nonneg _))
      have e2 : (‖g z‖ ^ 2 / ‖z‖ ^ 2 + ‖fderiv ℝ g z‖ ^ 2) * ‖z‖ ^ 2 =
          ‖g z‖ ^ 2 + ‖fderiv ℝ g z‖ ^ 2 * ‖z‖ ^ 2 := by
        field_simp
      rw [e2, abs_mul, abs_two]
      nlinarith [sq_nonneg (‖g z‖ - ‖fderiv ℝ g z‖ * ‖z‖), norm_nonneg (g z)]
  have i3 : Integrable (fun z => fderiv ℝ (fun w => ‖g w‖ ^ 2) z z / ‖z‖ ^ 2) := by
    refine hJ.mono' (aestronglyMeasurable_of_continuousOn_puncturedPlane ((hhD.clm_apply continuousOn_id).div hrc hr0)) ?_
    filter_upwards [ae_mem_puncturedPlane] with z hz
    rw [Real.norm_eq_abs]; exact pG z hz
  have pI : ∀ z ∈ originComplement, η ^ 2 * (‖g z‖ ^ 2 / ‖z‖ ^ 2) ≤ ‖fderiv ℝ g z z + η • g z‖ ^ 2 / ‖z‖ ^ 2 -
      η * (fderiv ℝ (fun w => ‖g w‖ ^ 2) z z / ‖z‖ ^ 2) := by
    intro z hz
    rw [fderiv_norm_sq_comp_apply (differentiableAt_of_isRapidlyDecaying hg hz)]
    have htp : 0 < ‖z‖ ^ 2 := by have := norm_pos_iff.mpr hz; positivity
    have e := norm_add_smul_sq_sub_mul_inner (fderiv ℝ g z z) (g z) η
    have e2 : ‖fderiv ℝ g z z + η • g z‖ ^ 2 / ‖z‖ ^ 2 - η * (2 * ⟪g z, fderiv ℝ g z z⟫ / ‖z‖ ^ 2) =
        (‖fderiv ℝ g z z‖ ^ 2 + η ^ 2 * ‖g z‖ ^ 2) / ‖z‖ ^ 2 := by
      rw [← e]; ring
    rw [e2, mul_div_assoc']
    gcongr
    nlinarith [sq_nonneg ‖fderiv ℝ g z z‖]
  have hG0 : ∫ z, fderiv ℝ (fun w => ‖g w‖ ^ 2) z z / ‖z‖ ^ 2 = 0 :=
    ((Fact.out : IntegralDerivVanishes).2 _ hh (fun z hz => by simp [hs z (by linarith)])).1
  refine ⟨i1, i2, ?_⟩
  calc η ^ 2 * ∫ z, ‖g z‖ ^ 2 / ‖z‖ ^ 2 = ∫ z, η ^ 2 * (‖g z‖ ^ 2 / ‖z‖ ^ 2) :=
        (integral_const_mul _ _).symm
    _ ≤ ∫ z, (‖fderiv ℝ g z z + η • g z‖ ^ 2 / ‖z‖ ^ 2 -
          η * (fderiv ℝ (fun w => ‖g w‖ ^ 2) z z / ‖z‖ ^ 2)) :=
        integral_mono_ae (i1.const_mul _) (i2.sub (i3.const_mul η))
          (by filter_upwards [ae_mem_puncturedPlane] with z hz; exact pI z hz)
    _ = _ := by rw [integral_sub i2 (i3.const_mul η), integral_const_mul, hG0]; ring

end PuncturedPlaneCutoffEstimates
end MonopoleEquations
