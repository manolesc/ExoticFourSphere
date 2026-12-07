import MonopoleEquations.WeightedAnalysis.QuaternionicSymbolAdjointPairings
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations.DeformationCoefficientAlgebra
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem isOpen_outsideUnitDisk : IsOpen outsideUnitDisk := isOpen_lt continuous_const continuous_norm

theorem cutoff_eq_zero_of_mem_outsideUnitDisk (hMZ : InterpolatedMetricFamilyProperties) {z : ℂ} (hz : z ∈ outsideUnitDisk) : WeightedPuncturedPlane.diskCutoff z = 0 :=
  (hMZ.2.1 z).2.2.2.1 (le_of_lt hz)

theorem lengthScale_eq_one_of_mem_outsideUnitDisk (hMZ : InterpolatedMetricFamilyProperties) {z : ℂ} (hz : z ∈ outsideUnitDisk) : lengthScale z = 1 := by
  simp [lengthScale, cutoff_eq_zero_of_mem_outsideUnitDisk hMZ hz]

theorem tauAt_mem_Icc {D : CouplingPath} (hD : D.IsAdmissible) (s : ℝ) : D.path.tauAt s ∈ Set.Icc (0 : ℝ) 1 := (hD.path_isAdmissible.admissibleAt s).mem_unitInterval

theorem warpedMetric_fiberWarps_eq_cosh_of_mem_outsideUnitDisk (hMZ : InterpolatedMetricFamilyProperties) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {x : ℂ} (hx : x ∈ outsideUnitDisk) :
    (warpedMetric τ).firstFiberWarp x = Real.cosh x.re ∧ (warpedMetric τ).secondFiberWarp x = Real.cosh x.im := by
  have := ((hMZ.2.2.2.2.2.1 τ hτ).2.2.2.2 x).1 (le_of_lt hx)
  exact ⟨this.2.1, this.2.2⟩

theorem hasDerivAt_log_cosh (t : ℝ) : HasDerivAt (fun u => Real.log (Real.cosh u)) (Real.tanh t) t := by
  have h := (Real.hasDerivAt_cosh t).log (Real.cosh_pos t).ne'
  rwa [← Real.tanh_eq_sinh_div_cosh] at h

theorem hasFDerivAt_log_cosh_re (z : ℂ) : HasFDerivAt (fun x : ℂ => Real.log (Real.cosh x.re))
    (Real.tanh z.re • Complex.reCLM) z :=
  (hasDerivAt_log_cosh z.re).comp_hasFDerivAt z Complex.reCLM.hasFDerivAt

theorem hasFDerivAt_log_cosh_im (z : ℂ) : HasFDerivAt (fun x : ℂ => Real.log (Real.cosh x.im))
    (Real.tanh z.im • Complex.imCLM) z :=
  (hasDerivAt_log_cosh z.im).comp_hasFDerivAt z Complex.imCLM.hasFDerivAt

theorem logFirstFiberWarp_eventuallyEq_log_cosh_re (hMZ : InterpolatedMetricFamilyProperties) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {z : ℂ} (hz : z ∈ outsideUnitDisk) :
    logFirstFiberWarp (warpedMetric τ) =ᶠ[𝓝 z] fun x => Real.log (Real.cosh x.re) := by
  filter_upwards [isOpen_outsideUnitDisk.mem_nhds hz] with x hx
  simp only [logFirstFiberWarp, (warpedMetric_fiberWarps_eq_cosh_of_mem_outsideUnitDisk hMZ hτ hx).1]

theorem logSecondFiberWarp_eventuallyEq_log_cosh_im (hMZ : InterpolatedMetricFamilyProperties) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {z : ℂ} (hz : z ∈ outsideUnitDisk) :
    logSecondFiberWarp (warpedMetric τ) =ᶠ[𝓝 z] fun x => Real.log (Real.cosh x.im) := by
  filter_upwards [isOpen_outsideUnitDisk.mem_nhds hz] with x hx
  simp only [logSecondFiberWarp, (warpedMetric_fiberWarps_eq_cosh_of_mem_outsideUnitDisk hMZ hτ hx).2]

theorem derivAlong_logFiberWarp_eq_tanh (hMZ : InterpolatedMetricFamilyProperties) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {z : ℂ} (hz : z ∈ outsideUnitDisk) :
    derivAlongReal (logFirstFiberWarp (warpedMetric τ)) z = Real.tanh z.re ∧ derivAlongImag (logFirstFiberWarp (warpedMetric τ)) z = 0 ∧
    derivAlongReal (logSecondFiberWarp (warpedMetric τ)) z = 0 ∧ derivAlongImag (logSecondFiberWarp (warpedMetric τ)) z = Real.tanh z.im := by
  simp only [derivAlongReal, derivAlongImag, (logFirstFiberWarp_eventuallyEq_log_cosh_re hMZ hτ hz).fderiv_eq, (logSecondFiberWarp_eventuallyEq_log_cosh_im hMZ hτ hz).fderiv_eq, (hasFDerivAt_log_cosh_re z).fderiv,
    (hasFDerivAt_log_cosh_im z).fderiv]
  simp

theorem fiberPotential_referenceConfiguration_eq_tanh (hSd : SeedReferenceProperties) (hMZ : InterpolatedMetricFamilyProperties) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (y : Fin 4 → ℝ) {z : ℂ}
    (hz : z ∈ outsideUnitDisk) : firstFiberPotential (referenceConfiguration τ y) z = (Real.tanh z.re / 2) • diagonalBasisSum ∧
      secondFiberPotential (referenceConfiguration τ y) z = (Real.tanh z.im / 2) • diagonalBasisSum := by
  have hO : z ∈ WeightedPuncturedPlane.originComplement := by
    show z ≠ 0
    intro h0; have : (1 : ℝ) < ‖z‖ := hz; rw [h0, norm_zero] at this; linarith
  have h := (hSd.2.2.2.2.2.1 τ hτ y).2.2 z hO
  have hc : PlanarFieldEquations.radialCutoff z = 0 := cutoff_eq_zero_of_mem_outsideUnitDisk hMZ hz
  rw [h.2.2.2.2.1, h.2.2.2.2.2.1, hc]
  simp

theorem deformationTarget_eq_mkDeformation (w : DeformationTarget) : w = mkDeformation (deformationGaugeProj w) (fun k => equationComponent k (deformationEquationProj w)) (equationSpinorComponent (deformationEquationProj w)) := rfl

theorem deformationTarget_ext {w w' : DeformationTarget} (h0 : deformationGaugeProj w = deformationGaugeProj w') (h1 : ∀ k, equationComponent k (deformationEquationProj w) = equationComponent k (deformationEquationProj w'))
    (h2 : equationSpinorComponent (deformationEquationProj w) = equationSpinorComponent (deformationEquationProj w')) : w = w' := by
  rw [deformationTarget_eq_mkDeformation w, deformationTarget_eq_mkDeformation w', h0, h2]; simp only [h1]

@[simp] theorem deformationGaugeProj_mkDeformationCLM (m : FieldSpace →L[ℝ] GaugeAlgebra) (y : Fin 3 → FieldSpace →L[ℝ] GaugeAlgebra) (φ : FieldSpace →L[ℝ] MatterSpace) (a : FieldSpace) :
    deformationGaugeProj (mkDeformationCLM m y φ a) = m a := rfl
@[simp] theorem equationComponent_deformationEquationProj_mkDeformationCLM (m : FieldSpace →L[ℝ] GaugeAlgebra) (y : Fin 3 → FieldSpace →L[ℝ] GaugeAlgebra) (φ : FieldSpace →L[ℝ] MatterSpace) (a : FieldSpace) (k : Fin 3) :
    equationComponent k (deformationEquationProj (mkDeformationCLM m y φ a)) = y k a := rfl
@[simp] theorem equationSpinorComponent_equationProj_mkDeformationCLM (m : FieldSpace →L[ℝ] GaugeAlgebra) (y : Fin 3 → FieldSpace →L[ℝ] GaugeAlgebra) (φ : FieldSpace →L[ℝ] MatterSpace) (a : FieldSpace) :
    equationSpinorComponent (deformationEquationProj (mkDeformationCLM m y φ a)) = φ a := rfl
@[simp] theorem connectionComponent_apply (i : Fin 4) (v : FieldSpace) : connectionComponent i v = v.fst i := rfl
@[simp] theorem spinorComponent_apply (v : FieldSpace) : spinorComponent v = v.snd := rfl

theorem fiberDirectionPart_eq_of_mem_outsideUnitDisk (hMZ : InterpolatedMetricFamilyProperties) (hSd : SeedReferenceProperties) {D : CouplingPath} (hD : D.IsAdmissible) (s : ℝ) {z : ℂ} (hz : z ∈ outsideUnitDisk) :
    D.fiberDirectionPart s z = Real.tanh z.re • coeffFirstAxis + Real.tanh z.im • coeffThirdAxis := by
  have hτ := tauAt_mem_Icc hD s
  obtain ⟨hPt, hPh, hQt, hQh⟩ := derivAlong_logFiberWarp_eq_tanh hMZ hτ hz
  obtain ⟨ha1, ha3⟩ := fiberPotential_referenceConfiguration_eq_tanh hSd hMZ hτ (D.path.exponentsAt s) hz
  have e1 := lengthScale_eq_one_of_mem_outsideUnitDisk hMZ hz
  ext1 v
  apply deformationTarget_ext
  all_goals simp only [fiberDirectionPart, CouplingPath.warpedMetricAt, CouplingPath.referenceConfigurationAt, hPt, hPh, hQt, hQh, ha1, ha3, e1, Real.one_rpow, map_smul,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply, map_add, deformationGaugeProj_mkDeformationCLM, equationComponent_deformationEquationProj_mkDeformationCLM,
    equationSpinorComponent_equationProj_mkDeformationCLM, ContinuousLinearMap.neg_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply, connectionComponent_apply, spinorComponent_apply, one_smul, zero_add, add_zero, sub_zero, zero_sub, zero_smul,
    map_neg, map_sub]
  · show _ = Real.tanh z.re • deformationGaugeProj (coeffFirstAxis v) + Real.tanh z.im • deformationGaugeProj (coeffThirdAxis v)
    rw [deformationGaugeProj_coeffFirstAxis, deformationGaugeProj_coeffThirdAxis]
    module
  · intro k
    fin_cases k
    · show _ = Real.tanh z.re • (deformationEquationProj (coeffFirstAxis v)).fst 0 + Real.tanh z.im • (deformationEquationProj (coeffThirdAxis v)).fst 0
      rw [deformationEquationProj_coeffFirstAxis_fst_zero, deformationEquationProj_coeffThirdAxis_fst_zero]; simp; module
    · show _ = Real.tanh z.re • (deformationEquationProj (coeffFirstAxis v)).fst 1 + Real.tanh z.im • (deformationEquationProj (coeffThirdAxis v)).fst 1
      rw [deformationEquationProj_coeffFirstAxis_fst_one, deformationEquationProj_coeffThirdAxis_fst_one]; simp; module
    · show _ = Real.tanh z.re • (deformationEquationProj (coeffFirstAxis v)).fst 2 + Real.tanh z.im • (deformationEquationProj (coeffThirdAxis v)).fst 2
      rw [deformationEquationProj_coeffFirstAxis_fst_two, deformationEquationProj_coeffThirdAxis_fst_two]; simp; module
  · show _ = Real.tanh z.re • (deformationEquationProj (coeffFirstAxis v)).snd + Real.tanh z.im • (deformationEquationProj (coeffThirdAxis v)).snd
    rw [deformationEquationProj_coeffFirstAxis_snd, deformationEquationProj_coeffThirdAxis_snd]
    simp only [ContinuousLinearMap.zero_apply, smul_zero, zero_add, map_smul, ContinuousLinearMap.coe_smul', Pi.smul_apply, smul_neg]
    module

end MonopoleEquations.DeformationCoefficientAlgebra
