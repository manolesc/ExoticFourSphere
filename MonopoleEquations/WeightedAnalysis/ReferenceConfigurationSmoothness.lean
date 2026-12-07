import MonopoleEquations.WeightedAnalysis.JointSmoothness
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath
namespace FieldEquationSmoothness

theorem eq_exp_neg_smul_of_exp_smul_eq {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (a : ℝ) {x y : A}
    (h : Real.exp a • x = y) : x = Real.exp (-a) • y := by
  rw [← h, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]

section
variable [Fact InterpolatedMetricFamilyProperties] [Fact SeedReferenceProperties] [Fact WeightProperties] {D : CouplingPath} (hD : D.IsAdmissible)
include hD

theorem path_tauAt_mem_Icc (s : ℝ) : D.path.tauAt s ∈ Icc (0 : ℝ) 1 := (((Fact.out : WeightProperties).2.2.2.2.2.2 D hD).2.2.2.1 s).1
theorem contDiff_tauAt : ContDiff ℝ ∞ D.path.tauAt := ((Fact.out : WeightProperties).2.2.2.2.2.2 D hD).2.1
theorem contDiff_exponentsAt : ContDiff ℝ ∞ D.path.exponentsAt := ((Fact.out : WeightProperties).2.2.2.2.2.2 D hD).2.2.1

theorem jointlySmooth_warpedMetric : JointlySmooth (fun s z => ((D.warpedMetricAt s).logConformalFactor z, (D.warpedMetricAt s).firstFiberWarp z, (D.warpedMetricAt s).secondFiberWarp z)) :=
  (Fact.out : InterpolatedMetricFamilyProperties).2.2.2.2.2.2.2.2.comp (((contDiff_tauAt hD).comp contDiff_fst).prodMk contDiff_snd).contDiffOn
    fun _ hq => ⟨mem_univ _, hq.2⟩
theorem jointlySmooth_logConformalFactor : JointlySmooth (fun s z => (D.warpedMetricAt s).logConformalFactor z) := (jointlySmooth_warpedMetric hD).continuousLinearMap_apply (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))
theorem jointlySmooth_firstFiberWarp : JointlySmooth (fun s z => (D.warpedMetricAt s).firstFiberWarp z) :=
  (jointlySmooth_warpedMetric hD).continuousLinearMap_apply ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
theorem jointlySmooth_secondFiberWarp : JointlySmooth (fun s z => (D.warpedMetricAt s).secondFiberWarp z) :=
  (jointlySmooth_warpedMetric hD).continuousLinearMap_apply ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
theorem one_le_firstFiberWarp_and_secondFiberWarp (s : ℝ) (z : ℂ) : 1 ≤ (D.warpedMetricAt s).firstFiberWarp z ∧ 1 ≤ (D.warpedMetricAt s).secondFiberWarp z := by
  have h := ((Fact.out : InterpolatedMetricFamilyProperties).2.2.2.2.2.1 _ (path_tauAt_mem_Icc hD s)).2.2.2.2 z
  exact ⟨h.2.2.2.2.1, h.2.2.2.2.2.1⟩
theorem jointlySmooth_logFirstFiberWarp : JointlySmooth (fun s z => logFirstFiberWarp (D.warpedMetricAt s) z) :=
  (jointlySmooth_firstFiberWarp hD).log fun s z _ => by linarith [(one_le_firstFiberWarp_and_secondFiberWarp hD s z).1]
theorem jointlySmooth_logSecondFiberWarp : JointlySmooth (fun s z => logSecondFiberWarp (D.warpedMetricAt s) z) :=
  (jointlySmooth_secondFiberWarp hD).log fun s z _ => by linarith [(one_le_firstFiberWarp_and_secondFiberWarp hD s z).2]
theorem jointlySmooth_logConformalWarpProduct : JointlySmooth (fun s z => logConformalWarpProduct (D.warpedMetricAt s) z) :=
  (jointlySmooth_logConformalFactor hD).add (((jointlySmooth_firstFiberWarp hD).mul (jointlySmooth_secondFiberWarp hD)).log fun s z _ => by
    have := one_le_firstFiberWarp_and_secondFiberWarp hD s z; nlinarith)

theorem referenceConfigurationAt_components_eq (s : ℝ) {z : ℂ} (hz : z ∈ originComplement) :
    potentialRe (D.warpedMetricAt s) (D.referenceConfigurationAt s) z = (diskCutoff z * z.im / ‖z‖ ^ 2) • torusVector (D.path.exponentsAt s) ∧
    potentialIm (D.warpedMetricAt s) (D.referenceConfigurationAt s) z = -(diskCutoff z * z.re / ‖z‖ ^ 2) • torusVector (D.path.exponentsAt s) ∧
    firstFiberPotential (D.referenceConfigurationAt s) z = ((1 - diskCutoff z) * Real.tanh z.re / 2) • diagonalBasisSum ∧
    secondFiberPotential (D.referenceConfigurationAt s) z = ((1 - diskCutoff z) * Real.tanh z.im / 2) • diagonalBasisSum ∧ spinorField (D.referenceConfigurationAt s) z = (1 - diskCutoff z) • basePointSpinor := by
  have h := ((Fact.out : SeedReferenceProperties).2.2.2.2.2.1 _ (path_tauAt_mem_Icc hD s) (D.path.exponentsAt s)).2.2 z hz
  exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
theorem contDiffOn_referenceConfigurationAt (s : ℝ) : ContDiffOn ℝ ∞ (D.referenceConfigurationAt s) originComplement :=
  ((Fact.out : SeedReferenceProperties).2.2.2.2.2.1 _ (path_tauAt_mem_Icc hD s) (D.path.exponentsAt s)).1
theorem contDiff_cutoff : ContDiff ℝ ∞ diskCutoff := (Fact.out : InterpolatedMetricFamilyProperties).1

theorem jointlySmooth_potentialRe : JointlySmooth (fun s z => potentialRe (D.warpedMetricAt s) (D.referenceConfigurationAt s) z) :=
  ((JointlySmooth.of_contDiffOn_puncturedPlane (contDiffOn_div_norm_sq ((contDiff_cutoff hD).mul Complex.imCLM.contDiff))).smul
    (JointlySmooth.of_contDiff_time (contDiff_torusVector.comp (contDiff_exponentsAt hD)))).congr_on_domain fun s _ hz => (referenceConfigurationAt_components_eq hD s hz).1
theorem jointlySmooth_potentialIm : JointlySmooth (fun s z => potentialIm (D.warpedMetricAt s) (D.referenceConfigurationAt s) z) :=
  ((JointlySmooth.of_contDiffOn_puncturedPlane (contDiffOn_div_norm_sq ((contDiff_cutoff hD).mul Complex.reCLM.contDiff))).neg.smul
    (JointlySmooth.of_contDiff_time (contDiff_torusVector.comp (contDiff_exponentsAt hD)))).congr_on_domain fun s _ hz => (referenceConfigurationAt_components_eq hD s hz).2.1
theorem jointlySmooth_firstFiberPotential : JointlySmooth (fun s z => firstFiberPotential (D.referenceConfigurationAt s) z) :=
  ((JointlySmooth.of_contDiffOn_puncturedPlane ((((contDiff_const.sub (contDiff_cutoff hD)).mul (contDiff_tanh.comp Complex.reCLM.contDiff)).div_const
    (2 : ℝ)).contDiffOn)).smul (JointlySmooth.const diagonalBasisSum)).congr_on_domain fun s _ hz => (referenceConfigurationAt_components_eq hD s hz).2.2.1
theorem jointlySmooth_secondFiberPotential : JointlySmooth (fun s z => secondFiberPotential (D.referenceConfigurationAt s) z) :=
  ((JointlySmooth.of_contDiffOn_puncturedPlane ((((contDiff_const.sub (contDiff_cutoff hD)).mul (contDiff_tanh.comp Complex.imCLM.contDiff)).div_const
    (2 : ℝ)).contDiffOn)).smul (JointlySmooth.const diagonalBasisSum)).congr_on_domain fun s _ hz => (referenceConfigurationAt_components_eq hD s hz).2.2.2.1
theorem jointlySmooth_spinorField : JointlySmooth (fun s z => spinorField (D.referenceConfigurationAt s) z) :=
  ((JointlySmooth.of_contDiffOn_puncturedPlane ((contDiff_const.sub (contDiff_cutoff hD)).contDiffOn)).smul (JointlySmooth.const basePointSpinor)).congr_on_domain
    fun s _ hz => (referenceConfigurationAt_components_eq hD s hz).2.2.2.2

end
end FieldEquationSmoothness
end MonopoleEquations
