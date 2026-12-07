import MonopoleEquations.WeightedAnalysis.ScaledDerivativeComponents
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations.ScaledConfigurationCalculus
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem infinitesimalGaugeAction_fst (hLF : LinearizationCoordFormulas) {m : WarpedMetric} (hm : m.IsSmoothPositiveOn originComplement) {c : ℂ → FieldSpace} {ξ : ℂ → GaugeAlgebra} {z : ℂ} (hz : z ∈ originComplement)
    (hc : DifferentiableAt ℝ c z) (hξ : DifferentiableAt ℝ ξ z) (i : Fin 4) :
    (planarInfinitesimalGaugeAction m c ξ z).fst i = -(scaledDerivComponents m ξ z i) - InfinitesimalGaugeAlgebra.bracket ((c z).fst i) (ξ z) := by
  have h8 := (hLF m originComplement hm 0 c c z hz hc hc).2.2.2.2.2.2.2 ξ hξ
  rw [h8]
  have ee : Real.exp (-m.logConformalFactor z) * Real.exp (m.logConformalFactor z) = 1 := by rw [← Real.exp_add]; simp
  fin_cases i
  · simp only [scaledDerivComponents, adjointCovDerivRe, potentialRe, Fin.zero_eta, Matrix.cons_val_zero, map_smul, smul_add, ContinuousLinearMap.smul_apply,
      smul_smul, ee, one_smul]
    change -(Real.exp (-m.logConformalFactor z) • derivAlongReal ξ z + (InfinitesimalGaugeAlgebra.bracket ((c z).fst 0)) (ξ z)) = _
    abel
  · change -(InfinitesimalGaugeAlgebra.bracket ((c z).fst 1)) (ξ z) = _
    simp [scaledDerivComponents]
  · simp only [scaledDerivComponents, adjointCovDerivIm, potentialIm, Fin.reduceFinMk, Matrix.cons_val, map_smul, smul_add, ContinuousLinearMap.smul_apply,
      smul_smul, ee, one_smul]
    change -(Real.exp (-m.logConformalFactor z) • derivAlongImag ξ z + (InfinitesimalGaugeAlgebra.bracket ((c z).fst 2)) (ξ z)) = _
    abel
  · change -(InfinitesimalGaugeAlgebra.bracket ((c z).fst 3)) (ξ z) = _
    simp [scaledDerivComponents]

theorem infinitesimalGaugeAction_snd (hLF : LinearizationCoordFormulas) {m : WarpedMetric} (hm : m.IsSmoothPositiveOn originComplement) {c : ℂ → FieldSpace} {ξ : ℂ → GaugeAlgebra} {z : ℂ} (hz : z ∈ originComplement)
    (hc : DifferentiableAt ℝ c z) (hξ : DifferentiableAt ℝ ξ z) :
    (planarInfinitesimalGaugeAction m c ξ z).snd = infinitesimalRepresentation (ξ z) (c z).snd := by
  rw [(hLF m originComplement hm 0 c c z hz hc hc).2.2.2.2.2.2.2 ξ hξ]; rfl

theorem configuration_fst (D : CouplingPath) (s : ℝ) (u : ℂ → FieldSpace) (z : ℂ) (i : Fin 4) :
    (D.configuration s u z).fst i = (D.referenceConfigurationAt s z).fst i + connectionWeights D s z i • InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling ((u z).fst i) := by
  simp only [CouplingPath.configuration, CouplingPath.variation, Pi.add_apply, orthogonalSum_fst_add, PiLp.add_apply, fieldNormalization_fst]

theorem configuration_snd (D : CouplingPath) (s : ℝ) (u : ℂ → FieldSpace) (z : ℂ) :
    (D.configuration s u z).snd = (D.referenceConfigurationAt s z).snd + D.spinorWeight s z • (u z).snd := by
  simp only [CouplingPath.configuration, CouplingPath.variation, Pi.add_apply, orthogonalSum_snd_add, fieldNormalization_snd]

theorem variation_fst (D : CouplingPath) (s : ℝ) (u : ℂ → FieldSpace) (z : ℂ) (i : Fin 4) :
    (D.variation s u z).fst i = connectionWeights D s z i • InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling ((u z).fst i) := fieldNormalization_fst _ _ _ _ _

theorem variation_snd (D : CouplingPath) (s : ℝ) (u : ℂ → FieldSpace) (z : ℂ) : (D.variation s u z).snd = D.spinorWeight s z • (u z).snd := rfl

section
variable (hF : FieldComponentProperties) (hMW : WeightProperties) {D : CouplingPath} (hD : D.IsAdmissible) {𝒮 : D.GaugeSliceSystem} (h𝒮 : D.IsConcreteRealization 𝒮)
include hF hMW hD h𝒮

theorem configuration_gaugeAct_eq_gaugeAction (hGF : GaugeActionCoordFormulas) (hMZ : InterpolatedMetricFamilyProperties) (hPA : TipParallelSectionProperties) (hMA : RealizationAlgebraicIdentities) (hSd : SeedReferenceProperties)
    (s : ℝ) (u : rapidEquivariantSubmodule fieldNegationSymmetry) {g : D.FibreAlgebraSectionSpace} (hg : g ∈ 𝒮.gaugeGroup) {z : ℂ} (hz : z ∈ originComplement) :
    D.configuration s (𝒮.gaugeAct s g u).1 z = planarGaugeAction (D.warpedMetricAt s) (gaugeTransformation g) (D.configuration s u.1) z := by
  obtain ⟨hc1, hGz⟩ := (h𝒮.mem_gaugeGroup_iff g).1 hg
  obtain ⟨hun, hG⟩ := hGz z hz
  have hh : gaugeTransformation g z * star (gaugeTransformation g z) = 1 := Unitary.mul_star_self_of_mem hun
  have hIsG : IsSmoothUnitaryGauge originComplement (gaugeTransformation g) := ((hMA D hD 𝒮 h𝒮).2.2.2.2.2.2.2.2.2.2.2.2.2 g hg).1
  have hGd : DifferentiableAt ℝ (fibreAlgebraFunction g) z := differentiableAt_of_contDiffOn_puncturedPlane ((hPA D hD).2.2.2.2.2.1 g).1.contDiffOn hz
  have hS := sqrtTwiceCoupling_mul_invSqrtTwiceCoupling hMW hD
  have e : (𝒮.gaugeAct s g u).1 z = (𝒮.configAction g u).1 z + (𝒮.inhomogeneousTerm (𝒮.covariantDeriv s g) g).1 z := rfl
  have hb := h𝒮.formMap_apply (𝒮.covariantDeriv s g) g z hz
  rw [h𝒮.covariantDerivative_apply s g z hz] at hb
  refine fieldSpace_ext (fun i => ?_) ?_
  · rw [gaugeAction_fst hGF (warpedMetricAt_isSmoothPositiveOn hMW hMZ hD s) hIsG (contDiffOn_configuration hMW hSd hD s u) hz i, configuration_fst, configuration_fst, e,
      h𝒮.configAction_apply g u z hz, hb, orthogonalSum_fst_add, PiLp.add_apply, actOnConfig_eq_mkField hF, mkField_fst, mkField_fst, gaugeCovariantDerivative_fst, hG,
      gaugePart_smul, gaugePart_add, fibreCommutator_eq_mul_sub_mul hF, gaugePart_sub, gaugePart_mul, gaugePart_mul, gaugePart_infinitesimalToFibreAlgebra, gaugePart_gaugeToFibreAlgebra, adjointPart_gaugeToFibreAlgebra, gaugePart_scaledDerivComponents _ hGd]
    exact couplingScale_gauge_transform_eq hh hS (connectionWeights_ne_zero hMW hD s hz i) _ _ _
  · rw [gaugeAction_snd, configuration_snd, configuration_snd, e, h𝒮.configAction_apply g u z hz, hb, orthogonalSum_snd_add, actOnConfig_eq_mkField hF, mkField_snd, mkField_snd, gaugeCovariantDerivative_snd,
      hG, hc1, positivePart_gaugeToFibreAlgebra]
    have hw : D.spinorWeight s z ≠ 0 := ((isWeightFamily_spinorWeight hMW hD).pos s z hz).ne'
    simp only [one_smul, smul_add, smul_sub, smul_smul, one_mul, mul_inv_cancel₀ hw, map_add, map_smul]
    abel

theorem variation_configAction (s : ℝ) (u : rapidEquivariantSubmodule fieldNegationSymmetry) {g : D.FibreAlgebraSectionSpace} (hg : g ∈ 𝒮.gaugeGroup) {z : ℂ} (hz : z ∈ originComplement) :
    D.variation s (𝒮.configAction g u).1 z = fieldSymmetryAction (1, 1, gaugeTransformation g z) (D.variation s u.1 z) := by
  obtain ⟨-, hGz⟩ := (h𝒮.mem_gaugeGroup_iff g).1 hg
  obtain ⟨hun, hG⟩ := hGz z hz
  rw [← gaugeToFibreAlgebra_actOnConfig_eq_fieldSymmetryAction hF hun, actOnConfig_eq_mkField hF]
  refine fieldSpace_ext (fun i => ?_) ?_
  · rw [variation_fst, h𝒮.configAction_apply g u z hz, hG, actOnConfig_eq_mkField hF, mkField_fst, mkField_fst, variation_fst, adjointPart_gaugeToFibreAlgebra, map_smul, InfinitesimalGaugeAlgebra.couplingScale_adjointAction]
  · rw [variation_snd, h𝒮.configAction_apply g u z hz, hG, actOnConfig_eq_mkField hF, mkField_snd, mkField_snd, variation_snd, positivePart_gaugeToFibreAlgebra, map_smul]

end

end MonopoleEquations.ScaledConfigurationCalculus
