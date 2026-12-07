import MonopoleEquations.RadialAndCylinderGauges.WeightedVariationGaugeInvariance
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter
noncomputable section
namespace MonopoleEquations
namespace FieldGaugeAction
open PlanarFieldEquations

theorem potentialRe_sub (m : WarpedMetric) (f f' : ℂ → FieldSpace) (z : ℂ) : potentialRe m (f - f') z = potentialRe m f z - potentialRe m f' z := by
  simp [potentialRe, smul_sub]
theorem potentialIm_sub (m : WarpedMetric) (f f' : ℂ → FieldSpace) (z : ℂ) : potentialIm m (f - f') z = potentialIm m f z - potentialIm m f' z := by
  simp [potentialIm, smul_sub]
theorem firstFiberPotential_sub (f f' : ℂ → FieldSpace) (z : ℂ) : firstFiberPotential (f - f') z = firstFiberPotential f z - firstFiberPotential f' z := by simp [firstFiberPotential]
theorem secondFiberPotential_sub (f f' : ℂ → FieldSpace) (z : ℂ) : secondFiberPotential (f - f') z = secondFiberPotential f z - secondFiberPotential f' z := by simp [secondFiberPotential]
theorem spinorField_sub (f f' : ℂ → FieldSpace) (z : ℂ) : spinorField (f - f') z = spinorField f z - spinorField f' z := by simp [spinorField]

theorem inv_smul_ofGaugeAlgebra_mul_star_eq_add {G : GaugeAmbientAlgebra 2 2} (hG : G * star G = 1) (D : GaugeAmbientAlgebra 2 2) (T : GaugeAlgebra) {r : ℝ} (hr : r ≠ 0) (s : ℝ) :
    r⁻¹ • InfinitesimalGaugeAlgebra.ofGaugeAlgebra ((r • D + (s / r) • (InfinitesimalGaugeAlgebra.toGaugeAlgebra T * G - G * InfinitesimalGaugeAlgebra.toGaugeAlgebra T)) * star G) =
      InfinitesimalGaugeAlgebra.ofGaugeAlgebra (D * star G) + (s / r ^ 2) • (T - InfinitesimalGaugeAlgebra.adjointAction G T) := by
  have e1 : (InfinitesimalGaugeAlgebra.toGaugeAlgebra T * G - G * InfinitesimalGaugeAlgebra.toGaugeAlgebra T) * star G = InfinitesimalGaugeAlgebra.toGaugeAlgebra T - G * InfinitesimalGaugeAlgebra.toGaugeAlgebra T * star G := by
    rw [sub_mul, mul_assoc, hG, mul_one]
  rw [add_mul, smul_mul_assoc, smul_mul_assoc, e1, map_add, map_smul, map_smul, map_sub, InfinitesimalGaugeAlgebra.ofGaugeAlgebra_toGaugeAlgebra,
    ← GaugeAlgebraBracketFormulas.adjointAction_def, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hr, one_smul]
  congr 2
  field_simp

theorem gaugeAction_congr [Fact FrameChangeActionProperties] [Fact GaugeActionCoordFormulas] {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) {g g' : ℂ → GaugeAmbientAlgebra 2 2}
    (hg : IsSmoothUnitaryGauge U g) (hg' : IsSmoothUnitaryGauge U g') {c c' : ℂ → FieldSpace} (hc : ContDiffOn ℝ ∞ c U) (hc' : ContDiffOn ℝ ∞ c' U)
    {z : ℂ} (hz : z ∈ U) (hgg : ∀ x ∈ U, g' x = g x) (hcc : c' z = c z) : planarGaugeAction m g' c' z = planarGaugeAction m g c z := by
  have hev : g' =ᶠ[𝓝 z] g := Filter.eventually_of_mem (hm.isOpen.mem_nhds hz) hgg
  rw [gaugeAction_eq hm hg' hc' hz, gaugeAction_eq hm hg hc hz, hgg z hz, hcc]
  simp only [derivAlongReal, derivAlongImag, hev.fderiv_eq]

section
variable [Fact InterpolatedMetricFamilyProperties]
theorem warpedMetric_isSmoothPositiveOn {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : (warpedMetric τ).IsSmoothPositiveOn puncturedPlane := by
  obtain ⟨-, -, -, -, -, hτs, -⟩ := (Fact.out : InterpolatedMetricFamilyProperties)
  exact (hτs τ hτ).1
theorem conformalCoordChange_neg_warpedMetric {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    ConformalCoordChange puncturedPlane (warpedMetric τ) puncturedPlane (warpedMetric τ) (fun z => -z) (fun _ => -Real.pi) := by
  obtain ⟨-, -, -, -, -, hτs, -⟩ := (Fact.out : InterpolatedMetricFamilyProperties)
  exact (hτs τ hτ).2.2.2.1
theorem radialCutoff_eq_one_of_norm_le {z : ℂ} (h : ‖z‖ ≤ 1 / 2) : radialCutoff z = 1 := by
  obtain ⟨-, hchi, -⟩ := (Fact.out : InterpolatedMetricFamilyProperties)
  exact (hchi z).2.2.1 h
theorem allDerivsBoundedAwayFromOrigin_logConformalFactor {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : AllDerivsBoundedAwayFromOrigin (warpedMetric τ).logConformalFactor := by
  obtain ⟨-, -, -, -, -, -, -, hD, -⟩ := (Fact.out : InterpolatedMetricFamilyProperties)
  intro j
  obtain ⟨C, hC⟩ := hD j
  exact ⟨C, fun z hz => (hC τ hτ z).2.2.2.2.1 (by linarith)⟩
end

theorem contDiffOn_and_tendsto_sub_seed_of_weightedConfiguration [Fact WeightedVariationCharacterization] {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {y : Fin 4 → ℝ} {c : ℂ → FieldSpace}
    (hc : WeightedConfiguration τ y c) : ContDiffOn ℝ ∞ c puncturedPlane ∧ (∀ z ∈ puncturedPlane, c z = fieldSymmetryAction negationLift (c (-z))) ∧ AllDerivsBoundedAwayFromOrigin c ∧
      Tendsto (fun z => c z - hyperbolicProductSeed z) (cocompact ℂ) (𝓝 0) := by
  obtain ⟨h1, h2, -, h4, -, -, h7, -⟩ := ((Fact.out : WeightedVariationCharacterization) τ hτ).2.2 y c hc
  exact ⟨h1, h2, h4, h7⟩

theorem neg_mem_puncturedPlane {z : ℂ} (hz : z ∈ puncturedPlane) : -z ∈ puncturedPlane := by simpa [puncturedPlane] using hz

theorem rotationLift_neg_pi_imaginaryUnitGauge [Fact FrameChangeActionProperties] : rotationLift (-Real.pi) imaginaryUnitGauge = negationLift := by
  obtain ⟨-, -, -, -, -, -, hz, -⟩ := (Fact.out : FrameChangeActionProperties)
  exact hz.symm

theorem gaugeAction_eq_fieldSymmetryAction_neg [Fact ConformalCoordChangeCovariance] [Fact InterpolatedMetricFamilyProperties] [Fact FrameChangeActionProperties] [Fact GaugeActionCoordFormulas] {τ : ℝ}
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {g : ℂ → GaugeAmbientAlgebra 2 2} (hg : IsSmoothUnitaryGauge puncturedPlane g) (hgeq : ∀ z ∈ puncturedPlane, g z * imaginaryUnitGauge = imaginaryUnitGauge * g (-z))
    {c : ℂ → FieldSpace} (hc : ContDiffOn ℝ ∞ c puncturedPlane) (hceq : ∀ z ∈ puncturedPlane, c z = fieldSymmetryAction negationLift (c (-z))) {z : ℂ}
    (hz : z ∈ puncturedPlane) : planarGaugeAction (warpedMetric τ) g c z = fieldSymmetryAction negationLift (planarGaugeAction (warpedMetric τ) g c (-z)) := by
  have hm := warpedMetric_isSmoothPositiveOn hτ
  obtain ⟨hpsm, hH⟩ := (Fact.out : ConformalCoordChangeCovariance) puncturedPlane (warpedMetric τ) puncturedPlane (warpedMetric τ) (fun z => -z) (fun _ => -Real.pi) (conformalCoordChange_neg_warpedMetric hτ)
    imaginaryUnitGauge imaginaryUnitGauge_mem_unitary c hc
  obtain ⟨-, -, -, hgact, -⟩ := hH z hz
  have hg' : IsSmoothUnitaryGauge puncturedPlane (fun y => imaginaryUnitGauge * g (-y) * star imaginaryUnitGauge) := by
    refine ⟨(contDiffOn_const.mul (hg.contDiffOn.comp contDiff_neg.contDiffOn fun y hy => neg_mem_puncturedPlane hy)).mul
      contDiffOn_const, fun y hy => mul_mem (mul_mem imaginaryUnitGauge_mem_unitary (hg.mem_unitary _ (neg_mem_puncturedPlane hy))) (Unitary.star_mem imaginaryUnitGauge_mem_unitary)⟩
  have key := hgact g hg
  have hgg : ∀ x ∈ puncturedPlane, imaginaryUnitGauge * g (-x) * star imaginaryUnitGauge = g x := fun x hx => by
    rw [← hgeq x hx, mul_assoc, Unitary.mul_star_self_of_mem imaginaryUnitGauge_mem_unitary, mul_one]
  have hcc : fieldPullback (fun z => -z) (fun _ => rotationLift (-Real.pi) imaginaryUnitGauge) c z = c z := by
    simp only [fieldPullback, rotationLift_neg_pi_imaginaryUnitGauge]; exact (hceq z hz).symm
  rw [gaugeAction_congr hm hg hg' hc hpsm hz hgg hcc] at key
  rw [key]
  show fieldSymmetryAction (rotationLift (-Real.pi) imaginaryUnitGauge) _ = _
  rw [rotationLift_neg_pi_imaginaryUnitGauge]

end FieldGaugeAction
end MonopoleEquations
