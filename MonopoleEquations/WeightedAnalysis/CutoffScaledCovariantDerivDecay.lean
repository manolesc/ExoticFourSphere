import MonopoleEquations.WeightedAnalysis.GaugeIntertwiningDefectDecay
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath
namespace PlanarGaugeVariationDecay

theorem contDiff_im : ContDiff ℝ ∞ (fun z : ℂ => z.im) := Complex.imCLM.contDiff
theorem contDiff_re : ContDiff ℝ ∞ (fun z : ℂ => z.re) := Complex.reCLM.contDiff

theorem contDiffOn_scaledCovariantDeriv (y : Fin 4 → ℝ) (g : ℂ → GaugeAmbientAlgebra 2 2) (hg : ContDiffOn ℝ ∞ g originComplement) :
    ContDiffOn ℝ ∞ (scaledCovariantDeriv y g) originComplement := by
  have hf := contDiffOn_fderiv_puncturedPlane hg
  have hn := contDiffOn_norm_puncturedPlane
  have hne : ∀ z ∈ originComplement, ‖z‖ ≠ 0 := fun z hz => norm_ne_zero_iff.2 hz
  have hcom : ContDiffOn ℝ ∞ (fun z => InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y) * g z - g z * InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y)) originComplement :=
    (contDiffOn_const.mul hg).sub (hg.mul contDiffOn_const)
  unfold scaledCovariantDeriv
  exact ((hn.smul (hf.clm_apply contDiffOn_const)).add
      ((contDiff_im.contDiffOn.div hn hne).smul hcom)).prodMk
    ((hn.smul (hf.clm_apply contDiffOn_const)).sub ((contDiff_re.contDiffOn.div hn hne).smul hcom))

theorem exists_mem_nearZero_or_far_of_slowWeight_gt [Fact ScaleFunctionsProperties] : ∃ R, ∀ z ∈ originComplement, R < slowWeight z → z ∈ (originComplement ∩ {z : ℂ | ‖z‖ < 1 / 4}) ∪ {z : ℂ | 1 < ‖z‖} := by
  obtain ⟨R, hR⟩ := exists_forall_slowWeight_lt_mem_union
  exact ⟨R, fun z hz h => (hR z hz h).elim (fun h1 => Or.inl ⟨hz, h1⟩) Or.inr⟩

theorem isOpen_puncturedPlane_inter_norm_lt_quarter : IsOpen (originComplement ∩ {z : ℂ | ‖z‖ < 1 / 4}) :=
  isOpen_puncturedPlane.inter (isOpen_lt continuous_norm continuous_const)
theorem isOpen_one_lt_norm : IsOpen {z : ℂ | 1 < ‖z‖} := isOpen_lt continuous_const continuous_norm

theorem isRapidlyDecaying_cutoff_smul_scaledCovariantDeriv [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] [Fact ScaledJetPointwiseBound] [Fact ScaledDerivBoundedCalculus] [Fact WeightClassProperties] [Fact WeightProperties] [Fact GaugeActionCoordFormulas]
    [Fact InterpolatedMetricFamilyProperties] [Fact SeedReferenceProperties] (D : CouplingPath) (hD : D.IsAdmissible) (s : ℝ) (g : ℂ → GaugeAmbientAlgebra 2 2) (hW : WeightedGauge (D.torusParameter s) g)
    (u u' : ℂ → FieldSpace) (hu : IsRapidlyDecaying u) (hu' : IsRapidlyDecaying u') (hc : ContDiffOn ℝ ∞ (D.configuration s u) originComplement)
    (hgu : ∀ z ∈ originComplement, D.configuration s u' z = planarGaugeAction (D.warpedMetricAt s) g (D.configuration s u) z) :
    IsRapidlyDecaying (fun z => (diskCutoff z * (doubledLengthScale z ^ (1 / 10 : ℝ))⁻¹) • scaledCovariantDeriv (D.torusParameter s) g z) := by
  have hWG := (Fact.out : ScaleFunctionsProperties)
  have hg : IsSmoothUnitaryGauge originComplement g := ⟨hW.1.contDiffOn, hW.2⟩
  have hQ := isRapidlyDecaying_gaugeIntertwiningDefect D g u u' (isScaledDerivBounded_zero_of_weightedAlgebraMap _ g hW.1) hu hu'
  have hl1 : IsWeight fun z => doubledLengthScale z ^ (1 / 10 : ℝ) := (Fact.out : WeightClassProperties).2.2.1 doubledLengthScale _ (Fact.out : WeightProperties).1
  refine isRapidlyDecaying_of_eqOn_cover _ (fun z => (slowWeight z * √(coshWeight z))⁻¹ • gaugeIntertwiningDefect D g u u' z) 0 _ _ ?_ isOpen_puncturedPlane_inter_norm_lt_quarter isOpen_one_lt_norm exists_mem_nearZero_or_far_of_slowWeight_gt
    ?_ ?_ (isRapidlyDecaying_smul_of_isScaledDerivBounded _ _ isScaledDerivBounded_inv_slowWeight_mul_sqrt_coshWeight hQ) (fun p => IsScaledDerivBounded.zero p)
  · exact ((hWG.1.contDiffOn.mul (hl1.contDiffOn.inv fun z hz => (hl1.pos z hz).ne')).smul
      (contDiffOn_scaledCovariantDeriv _ g hW.1.contDiffOn))
  · rintro z ⟨hzO, hz4⟩
    have hz4' : ‖z‖ < 1 / 4 := hz4
    have hchi : diskCutoff z = 1 := (hWG.2.1 z).2.2.1 (by linarith)
    obtain ⟨e1, e2⟩ := derivAlongReal_derivAlongImag_of_gaugeAction D hD s g hg u u' hc hgu z hzO
    have hl : lengthScale z = ‖z‖ := ((hWG.2.2.2.1 z hzO).2.2 (by linarith)).1
    have hexp := ((Fact.out : WeightProperties).2.2.2.2.2.2 D hD).2.2.2.2.2.1 s z
    have hn : 0 < ‖z‖ := norm_pos_iff.2 hzO
    have hl1p : 0 < doubledLengthScale z ^ (1 / 10 : ℝ) := hl1.pos z hzO
    have hρ : 0 < slowWeight z := slowWeight_pos z
    have hs : 0 < √(coshWeight z) := Real.sqrt_pos.2 (by linarith [one_le_coshWeight z])
    have hk : 0 < ‖z‖ ^ D.coneExponentAt s := Real.rpow_pos_of_pos hn _
    have hsc : diskCutoff z * (doubledLengthScale z ^ (1 / 10 : ℝ))⁻¹ * (‖z‖ * expConformalWeight D s z) = (slowWeight z * √(coshWeight z))⁻¹ := by
      simp only [expConformalWeight, CouplingPath.baseConnectionWeight, CouplingPath.commonWeight]
      rw [hexp, hl, hchi, Real.rpow_sub_one hn.ne']
      field_simp
    have hq : ‖z‖ * (1 * z.im / ‖z‖ ^ 2) = z.im / ‖z‖ := by field_simp
    have hq' : ‖z‖ * (1 * z.re / ‖z‖ ^ 2) = z.re / ‖z‖ := by field_simp
    have hnab : scaledCovariantDeriv (D.torusParameter s) g z = (‖z‖ * expConformalWeight D s z) • gaugeIntertwiningDefect D g u u' z := by
      have e1' : fderiv ℝ g z 1 = derivAlongReal g z := rfl
      have e2' : fderiv ℝ g z Complex.I = derivAlongImag g z := rfl
      simp only [scaledCovariantDeriv, gaugeIntertwiningDefect, Prod.smul_mk, e1', e2', e1, e2, hchi]
      refine Prod.ext ?_ ?_
      · simp only [smul_add, smul_smul, hq, torusElementAt]; module
      · simp only [smul_sub, smul_smul, hq', torusElementAt]; module
    show (diskCutoff z * (doubledLengthScale z ^ (1 / 10 : ℝ))⁻¹) • scaledCovariantDeriv (D.torusParameter s) g z = (slowWeight z * √(coshWeight z))⁻¹ • gaugeIntertwiningDefect D g u u' z
    rw [hnab, smul_smul, hsc]
  · intro z hz
    have hz' : 1 < ‖z‖ := hz
    have hchi : diskCutoff z = 0 := (hWG.2.1 z).2.2.2 hz'.le
    simp [hchi]

theorem isRapidlyDecaying_sqrt_coshWeight_smul_fderiv [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] [Fact ScaledJetPointwiseBound] [Fact ScaledDerivBoundedCalculus] [Fact WeightClassProperties] [Fact WeightProperties] [Fact GaugeActionCoordFormulas]
    [Fact InterpolatedMetricFamilyProperties] [Fact SeedReferenceProperties] (D : CouplingPath) (hD : D.IsAdmissible) (s : ℝ) (g : ℂ → GaugeAmbientAlgebra 2 2) (hW : WeightedGauge (D.torusParameter s) g)
    (u u' : ℂ → FieldSpace) (hu : IsRapidlyDecaying u) (hu' : IsRapidlyDecaying u') (hc : ContDiffOn ℝ ∞ (D.configuration s u) originComplement)
    (hgu : ∀ z ∈ originComplement, D.configuration s u' z = planarGaugeAction (D.warpedMetricAt s) g (D.configuration s u) z) :
    IsRapidlyDecaying (fun z => (√(coshWeight z) * (1 - diskCutoff z)) • fderiv ℝ g z) := by
  have hWG := (Fact.out : ScaleFunctionsProperties)
  have hg : IsSmoothUnitaryGauge originComplement g := ⟨hW.1.contDiffOn, hW.2⟩
  have hQ := isRapidlyDecaying_gaugeIntertwiningDefect D g u u' (isScaledDerivBounded_zero_of_weightedAlgebraMap _ g hW.1) hu hu'
  refine isRapidlyDecaying_of_eqOn_cover _ 0 (fun z => (slowWeight z)⁻¹ • partialDerivsToFDeriv (gaugeIntertwiningDefect D g u u' z)) _ _ ?_ isOpen_puncturedPlane_inter_norm_lt_quarter isOpen_one_lt_norm exists_mem_nearZero_or_far_of_slowWeight_gt
    ?_ ?_ (fun p => IsScaledDerivBounded.zero p) (isRapidlyDecaying_smul_of_isScaledDerivBounded _ _ isScaledDerivBounded_inv_slowWeight (isRapidlyDecaying_continuousLinearMap_apply partialDerivsToFDeriv _ hQ))
  · exact (isWeight_sqrt_coshWeight.contDiffOn.mul (contDiffOn_const.sub hWG.1.contDiffOn)).smul (contDiffOn_fderiv_puncturedPlane hW.1.contDiffOn)
  · rintro z ⟨hzO, hz4⟩
    have hz4' : ‖z‖ < 1 / 4 := hz4
    have hchi : diskCutoff z = 1 := (hWG.2.1 z).2.2.1 (by linarith)
    simp [hchi]
  · intro z hz
    have hz' : 1 < ‖z‖ := hz
    have hzO : z ∈ originComplement := by
      show z ≠ 0
      intro h; rw [h, norm_zero] at hz'; linarith
    have hchi : diskCutoff z = 0 := (hWG.2.1 z).2.2.2 hz'.le
    obtain ⟨e1, e2⟩ := derivAlongReal_derivAlongImag_of_gaugeAction D hD s g hg u u' hc hgu z hzO
    have hl : lengthScale z = 1 := ((hWG.2.2.1 z).2.2.2.2.2.2 hz'.le).1
    have hl1 : doubledLengthScale z = 1 := ((Fact.out : WeightProperties).2.2.2.2.2.1 z).2.2.2.2.2.1 (by linarith)
    have hexp := ((Fact.out : WeightProperties).2.2.2.2.2.2 D hD).2.2.2.2.2.1 s z
    have hρ : 0 < slowWeight z := slowWeight_pos z
    have hs : 0 < √(coshWeight z) := Real.sqrt_pos.2 (by linarith [one_le_coshWeight z])
    have hsc : √(coshWeight z) * (1 - diskCutoff z) * expConformalWeight D s z = (slowWeight z)⁻¹ := by
      simp only [expConformalWeight, CouplingPath.baseConnectionWeight, CouplingPath.commonWeight]
      rw [hexp, hl, hl1, hchi, sub_zero, Real.one_rpow, Real.one_rpow, Real.one_rpow]
      field_simp
    have hdd : (derivAlongReal g z, derivAlongImag g z) = expConformalWeight D s z • gaugeIntertwiningDefect D g u u' z := by
      rw [e1, e2, hchi]; simp [gaugeIntertwiningDefect]
    show (√(coshWeight z) * (1 - diskCutoff z)) • fderiv ℝ g z = (slowWeight z)⁻¹ • partialDerivsToFDeriv (gaugeIntertwiningDefect D g u u' z)
    rw [fderiv_eq_partialDerivsToFDeriv, hdd, map_smul, smul_smul, hsc]
end PlanarGaugeVariationDecay
end MonopoleEquations
