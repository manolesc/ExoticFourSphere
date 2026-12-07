import MonopoleEquations.WeightedAnalysis.ConfigurationComponents
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations.ScaledConfigurationCalculus
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem variation_infinitesimalAction (hF : FieldComponentProperties) (hMW : WeightProperties) {D : CouplingPath} (hD : D.IsAdmissible) {𝒮 : D.GaugeSliceSystem} (h𝒮 : D.IsConcreteRealization 𝒮) (hLF : LinearizationCoordFormulas)
    (hMZ : InterpolatedMetricFamilyProperties) (hPA : TipParallelSectionProperties) (hMA : RealizationAlgebraicIdentities) (hSd : SeedReferenceProperties) (s : ℝ) (u : rapidEquivariantSubmodule fieldNegationSymmetry) (ξ : D.GaugeAlgebraSectionSpace) {z : ℂ}
    (hz : z ∈ originComplement) : D.variation s (𝒮.infinitesimalAction s u ξ).1 z = planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.configuration s u.1) (gaugeAlgebraFunction ξ) z := by
  have e : (𝒮.infinitesimalAction s u ξ).1 z = (𝒮.configAction (𝒮.ofInfinitesimalGauge ξ) u).1 z + (𝒮.inhomogeneousTerm (𝒮.covariantDeriv s (𝒮.ofInfinitesimalGauge ξ)) 𝒮.one).1 z := rfl
  have hA := (hMA D hD 𝒮 h𝒮).2.1
  have hone := (hA z hz).1
  have hjξ := (hA z hz).2.2.1 ξ
  have hcj := (h𝒮.ofInfinitesimalGauge_eq ξ).1
  have hc1 := h𝒮.one_eq.1
  have hg1 : gaugeTransformation 𝒮.one z = 1 := by
    show (fibreAlgebraFunction 𝒮.one z).gaugePart = 1
    rw [hone, gaugePart_one]
  have hb := h𝒮.formMap_apply (𝒮.covariantDeriv s (𝒮.ofInfinitesimalGauge ξ)) 𝒮.one z hz
  rw [h𝒮.covariantDerivative_apply s (𝒮.ofInfinitesimalGauge ξ) z hz, hcj] at hb
  have hLd : DifferentiableAt ℝ (gaugeAlgebraFunction ξ) z := differentiableAt_of_contDiffOn_puncturedPlane ((hPA D hD).2.2.2.2.2.2.1 ξ).1.contDiffOn hz
  have hS := sqrtTwiceCoupling_mul_invSqrtTwiceCoupling hMW hD
  have hYv : ∀ i, scaledDerivComponents (D.warpedMetricAt s) (fibreAlgebraFunction (𝒮.ofInfinitesimalGauge ξ)) z i = bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra (scaledDerivComponents (D.warpedMetricAt s) (gaugeAlgebraFunction ξ) z i) := by
    obtain ⟨L, hL⟩ := exists_continuousLinear_infinitesimalToFibreAlgebra
    have hev : fibreAlgebraFunction (𝒮.ofInfinitesimalGauge ξ) =ᶠ[𝓝 z] fun x => L (gaugeAlgebraFunction ξ x) :=
      Filter.eventually_of_mem (isOpen_puncturedPlane.mem_nhds hz) (fun x hx => by show fibreAlgebraFunction (𝒮.ofInfinitesimalGauge ξ) x = L (gaugeAlgebraFunction ξ x); rw [hL]; exact (hA x hx).2.2.1 ξ)
    have hfd : fderiv ℝ (fibreAlgebraFunction (𝒮.ofInfinitesimalGauge ξ)) z = L.comp (fderiv ℝ (gaugeAlgebraFunction ξ) z) := by
      rw [hev.fderiv_eq]; exact (L.hasFDerivAt.comp z hLd.hasFDerivAt).fderiv
    intro i
    fin_cases i <;> simp [scaledDerivComponents, derivAlongReal, derivAlongImag, hfd, ← hL]
  have hm := warpedMetricAt_isSmoothPositiveOn hMW hMZ hD s
  have hcd := differentiableAt_of_contDiffOn_puncturedPlane (contDiffOn_configuration hMW hSd hD s u) hz
  refine fieldSpace_ext (fun i => ?_) ?_
  · rw [infinitesimalGaugeAction_fst hLF hm hz hcd hLd i, configuration_fst, variation_fst, e, h𝒮.configAction_apply _ u z hz, hb, orthogonalSum_fst_add, PiLp.add_apply,
      actOnConfig_eq_mkField hF, mkField_fst, mkField_fst, hg1, star_one, mul_one, gaugeCovariantDerivative_fst, hYv, hjξ, gaugePart_smul, gaugePart_add, fibreCommutator_eq_mul_sub_mul hF, gaugePart_sub,
      gaugePart_mul, gaugePart_mul, gaugePart_infinitesimalToFibreAlgebra, gaugePart_infinitesimalToFibreAlgebra, gaugePart_infinitesimalToFibreAlgebra, adjointPart_infinitesimalToFibreAlgebra, couplingScale_infinitesimal_gauge_eq hS (connectionWeights_ne_zero hMW hD s hz i), InfinitesimalGaugeAlgebra.ofGaugeAlgebra_toGaugeAlgebra]
  · rw [infinitesimalGaugeAction_snd hLF hm hz hcd hLd, configuration_snd, variation_snd, e, h𝒮.configAction_apply _ u z hz, hb, orthogonalSum_snd_add, actOnConfig_eq_mkField hF, mkField_snd,
      mkField_snd, gaugeCovariantDerivative_snd, hjξ, hc1, positivePart_infinitesimalToFibreAlgebra]
    have hw : D.spinorWeight s z ≠ 0 := ((isWeightFamily_spinorWeight hMW hD).pos s z hz).ne'
    simp only [zero_smul, sub_zero, one_smul, smul_add, smul_smul, one_mul, mul_inv_cancel₀ hw, map_add, map_smul]
    abel

end MonopoleEquations.ScaledConfigurationCalculus
