import MonopoleEquations.RadialAndCylinderGauges.CylinderChartDecay
import MonopoleEquations.ExponentialDecay.ExteriorUnitaryGaugeDecay
open scoped ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations
namespace ExteriorDiscDefect

lemma norm_div_four_le_coshWeight (z : ℂ) : ‖z‖ / 4 ≤ coshWeight z := by
  have hc : ∀ x : ℝ, (1 + |x|) / 2 ≤ Real.cosh x := by
    intro x
    rw [← Real.cosh_abs, Real.cosh_eq]
    have := Real.add_one_le_exp |x|
    have := Real.exp_pos (-|x|)
    linarith
  have h1 := Real.one_le_cosh z.re
  have h2 := Real.one_le_cosh z.im
  have hre := hc z.re
  have him := hc z.im
  have hn := Complex.norm_le_abs_re_add_abs_im z
  unfold coshWeight
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]

lemma one_le_coshWeight (z : ℂ) : 1 ≤ coshWeight z := by
  unfold coshWeight
  have h1 := Real.one_le_cosh z.re
  have h2 := Real.one_le_cosh z.im
  nlinarith

lemma continuous_coshWeight : Continuous coshWeight :=
  (Real.continuous_cosh.comp Complex.continuous_re).mul (Real.continuous_cosh.comp Complex.continuous_im)

lemma openExterior_subset_of_le {R R' : ℝ} (h : R ≤ R') : openExterior R' ⊆ openExterior R := fun _ hz => lt_of_le_of_lt h hz

lemma inSlice_mono {δ δ' : ℝ} (h : δ ≤ δ') {v : MatterSpace} (hv : InSlice δ v) : InSlice δ' v := ⟨hv.1.trans h, hv.2⟩

lemma ball_subset_openExterior_and_integral_le {f : ℂ → ℝ} {R I b : ℝ} (hR : 0 ≤ R) (hf0 : ∀ z, 0 ≤ f z)
    (hi : IntegrableOn (fun z => f z * coshWeight z) (openExterior R)) (hI : ∫ z in openExterior R, f z * coshWeight z ≤ I) (hI0 : 0 ≤ I)
    (hb : 0 < b) (z₀ : ℂ) (hz : R + 10 + 4 * (I / b) ≤ ‖z₀‖) :
    ball z₀ 5 ⊆ openExterior R ∧ IntegrableOn f (ball z₀ 5) ∧ ∫ z in ball z₀ 5, f z ≤ b := by
  have hIb : 0 ≤ I / b := div_nonneg hI0 hb.le
  have hfar : ∀ z ∈ ball z₀ 5, ‖z₀‖ - 5 ≤ ‖z‖ := by
    intro z hz'
    have h1 : ‖z - z₀‖ < 5 := by rw [← dist_eq_norm]; exact hz'
    have h2 := norm_sub_norm_le z₀ z
    rw [norm_sub_rev] at h2
    linarith
  have sub : ball z₀ 5 ⊆ openExterior R := by
    intro z hz'
    have := hfar z hz'
    show R < ‖z‖
    linarith
  have hB : IntegrableOn (fun z => f z * coshWeight z) (ball z₀ 5) := hi.mono_set sub
  have hfB : IntegrableOn f (ball z₀ 5) := by
    have heq : f = fun z => (coshWeight z)⁻¹ * (f z * coshWeight z) := by
      funext z
      have : coshWeight z ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos (one_le_coshWeight z))
      field_simp
    rw [heq]
    refine Integrable.bdd_mul (c := 1) hB ?_ ?_
    · exact (continuous_coshWeight.inv₀ fun z => ne_of_gt (lt_of_lt_of_le one_pos (one_le_coshWeight z))).aestronglyMeasurable
    · refine ae_of_all _ fun z => ?_
      have h1 := one_le_coshWeight z
      rw [Real.norm_eq_abs, abs_inv, abs_of_pos (lt_of_lt_of_le one_pos h1)]
      exact inv_le_one_of_one_le₀ h1
  refine ⟨sub, hfB, ?_⟩
  set w := (‖z₀‖ - 5) / 4 with hw
  have hwW : ∀ z ∈ ball z₀ 5, w ≤ coshWeight z := by
    intro z hz'
    have := hfar z hz'
    have := norm_div_four_le_coshWeight z
    rw [hw]; linarith
  have hwpos : 1 + I / b ≤ w := by rw [hw]; linarith
  have step1 : ∫ z in ball z₀ 5, w * f z ≤ ∫ z in ball z₀ 5, f z * coshWeight z :=
    setIntegral_mono_on (hfB.const_mul w) hB measurableSet_ball fun z hz' => by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hwW z hz') (hf0 z)
  have step2 : ∫ z in ball z₀ 5, f z * coshWeight z ≤ ∫ z in openExterior R, f z * coshWeight z :=
    setIntegral_mono_set hi (ae_of_all _ fun z => mul_nonneg (hf0 z) (by linarith [one_le_coshWeight z]))
      sub.eventuallyLE
  rw [integral_const_mul] at step1
  have key : w * ∫ z in ball z₀ 5, f z ≤ I := by linarith
  have hbI : b * (I / b) = I := mul_div_cancel₀ I (ne_of_gt hb)
  by_contra hcon
  replace hcon := not_le.mp hcon
  have : w * b < w * ∫ z in ball z₀ 5, f z := mul_lt_mul_of_pos_left hcon (by linarith)
  nlinarith

lemma isEquivariant_zero : (0 : BoundedPolynomialMap).IsEquivariant := by
  intro g _
  funext d
  ext v
  simp [BoundedPolynomialMap.conjugate]

lemma smallDefectDiscSolution_zero_of_norm_ge {t₀ t' R I b δ : ℝ} {c : ℂ → FieldSpace} (hR : 0 ≤ R) (hb : 0 < b)
    (hsm : ContDiffOn ℝ ∞ c (openExterior R))
    (hsol : ∀ z ∈ openExterior R, fieldEquations (doubletCouplings t₀ t') hyperbolicPlaneProductMetric c z = 0 ∧ InSlice δ (spinorField c z))
    (hdf0 : ∀ z, 0 ≤ planarDefectDensity t₀ t' hyperbolicPlaneProductMetric c z)
    (hint : IntegrableOn (fun z => planarDefectDensity t₀ t' hyperbolicPlaneProductMetric c z * coshWeight z) (openExterior R))
    (hI : ∫ z in openExterior R, planarDefectDensity t₀ t' hyperbolicPlaneProductMetric c z * coshWeight z ≤ I) (hI0 : 0 ≤ I) (z₀ : ℂ)
    (hz : R + 10 + 4 * (I / b) ≤ ‖z₀‖) :
    SmallDefectDiscSolution t₀ t' (‖basePointSpinor‖ + δ) b z₀ c (fun _ => 0) := by
  obtain ⟨sub, hfB, hsmall⟩ := ball_subset_openExterior_and_integral_le hR hdf0 hint hI hI0 hb z₀ hz
  refine ⟨hsm.mono sub, contDiffOn_const, fun _ _ => isEquivariant_zero, ?_, ?_, hfB, hsmall⟩
  · intro i _ x _
    simp only [iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
    exact hb.le
  · intro z hz'
    obtain ⟨he, hs⟩ := hsol z (sub hz')
    refine ⟨?_, ?_⟩
    · simp [perturbedEquations, BoundedPolynomialMap.eval, he]
    · have h1 := norm_sub_norm_le (spinorField c z) basePointSpinor
      have h2 := hs.1
      linarith

end ExteriorDiscDefect
open ExteriorDiscDefect

theorem exteriorSolutionExpDecay_of_uniformDecay [Fact UniformExpDecayInUnitaryGauge] [Fact FarDiscNearOrbitBounds] [Fact UnitaryGaugeDerivBoundsTransfer] [Fact CutoffSeedEquationEstimate] : ExteriorSolutionExpDecay := by
  intro t₀ t' ht₀ ht'
  obtain ⟨δ₁, hδ₁, hU⟩ := (Fact.out : UniformExpDecayInUnitaryGauge) t₀ t' ht₀ ht'
  obtain ⟨δ₂, hδ₂, ⟨C₂, hC₂⟩, -⟩ := (Fact.out : UnitaryGaugeDerivBoundsTransfer)
  obtain ⟨Cq, -, -, hdf0, -⟩ := (Fact.out : CutoffSeedEquationEstimate) t₀ t' ht₀ ht'
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  intro R c hR hsm hsol hint
  have hR0 : 0 ≤ R := by linarith
  have hsm' : ContDiffOn ℝ ∞ c (openExterior R) := hsm
  have hsol' : ∀ z ∈ openExterior R, fieldEquations (doubletCouplings t₀ t') hyperbolicPlaneProductMetric c z = 0 ∧ InSlice (min δ₁ δ₂) (spinorField c z) := hsol
  have hint' : IntegrableOn (fun z => planarDefectDensity t₀ t' hyperbolicPlaneProductMetric c z * coshWeight z) (openExterior R) := hint
  have hdf : ∀ z, 0 ≤ planarDefectDensity t₀ t' hyperbolicPlaneProductMetric c z := hdf0 hyperbolicPlaneProductMetric c
  set I := ∫ z in openExterior R, planarDefectDensity t₀ t' hyperbolicPlaneProductMetric c z * coshWeight z with hIdef
  have hI0 : 0 ≤ I := integral_nonneg fun z => mul_nonneg (hdf z) (by linarith [one_le_coshWeight z])
  obtain ⟨M, hM⟩ := (Fact.out : FarDiscNearOrbitBounds) t₀ t' ht₀ ht' (‖basePointSpinor‖ + min δ₁ δ₂)
  have hD : ∀ b > 0, ∀ z₀ : ℂ, R + 10 + 4 * (I / b) ≤ ‖z₀‖ →
      SmallDefectDiscSolution t₀ t' (‖basePointSpinor‖ + min δ₁ δ₂) b z₀ c (fun _ => 0) := fun b hb z₀ hz =>
    smallDefectDiscSolution_zero_of_norm_ge hR0 hb hsm' hsol' hdf hint' le_rfl hI0 z₀ hz
  obtain ⟨b₁, hb₁, hM1⟩ := hM 1 one_pos
  set R₃ := R + 10 + 4 * (I / b₁) with hR₃
  have hR₃R : R ≤ R₃ := by have := div_nonneg hI0 hb₁.le; rw [hR₃]; linarith
  have hR₃0 : 0 ≤ R₃ := le_trans hR0 hR₃R
  have hlim : Tendsto (spinorField c) (cocompact ℂ) (𝓝 basePointSpinor) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set δ' := min δ₂ (ε / (2 * (|C₂| + 1))) with hδ'
    have hδ'pos : 0 < δ' := lt_min hδ₂ (by positivity)
    obtain ⟨b', hb', hM'⟩ := hM δ' hδ'pos
    filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop (R + 10 + 4 * (I / b'))] with z hz
    have hzR : z ∈ openExterior R := by
      have := div_nonneg hI0 hb'.le
      show R < ‖z‖
      linarith
    have hnear := (hM' z c (fun _ => 0) (hD b' hb' z hz)).1
    have hsl : InSlice δ₂ (spinorField c z) := inSlice_mono (min_le_right _ _) (hsol' z hzR).2
    have hb := hC₂ δ' hδ'pos (min_le_left _ _) (spinorField c z) hsl hnear
    rw [dist_eq_norm]
    have h1 : C₂ * δ' ≤ |C₂| * δ' := mul_le_mul_of_nonneg_right (le_abs_self _) hδ'pos.le
    have h2 : |C₂| * δ' ≤ (|C₂| + 1) * (ε / (2 * (|C₂| + 1))) :=
      mul_le_mul (by linarith) (min_le_right _ _) hδ'pos.le (by positivity)
    have h3 : (|C₂| + 1) * (ε / (2 * (|C₂| + 1))) = ε / 2 := by
      have : |C₂| + 1 ≠ 0 := by positivity
      field_simp
    linarith
  obtain ⟨d, hd, hUd⟩ := hU M
  refine ⟨R₃ + 3, d, hd, fun j => ?_⟩
  obtain ⟨C, hC⟩ := hUd (∫ z in openExterior R₃, planarDefectDensity t₀ t' hyperbolicPlaneProductMetric c z * coshWeight z) R₃ j hR₃0
  refine ⟨C, hC c (hsm'.mono (openExterior_subset_of_le hR₃R)) ?_ hlim (hint'.mono_set (openExterior_subset_of_le hR₃R)) le_rfl⟩
  intro z hz
  have hzR : z ∈ openExterior R := openExterior_subset_of_le hR₃R hz
  have hz3 : R + 10 + 4 * (I / b₁) ≤ ‖z‖ := le_of_lt hz
  obtain ⟨-, ha1, ha3⟩ := hM1 z c (fun _ => 0) (hD b₁ hb₁ z hz3)
  exact ⟨(hsol' z hzR).1, inSlice_mono (min_le_left _ _) (hsol' z hzR).2, ha1, ha3⟩

instance instFactExteriorSolutionExpDecay [Fact UniformExpDecayInUnitaryGauge] [Fact FarDiscNearOrbitBounds]
    [Fact UnitaryGaugeDerivBoundsTransfer] [Fact CutoffSeedEquationEstimate] : Fact ExteriorSolutionExpDecay := ⟨exteriorSolutionExpDecay_of_uniformDecay⟩

end MonopoleEquations
