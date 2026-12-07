import MonopoleEquations.WeightedAnalysis.RadialFluxWeightedInner
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace RadialFluxEstimates
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem tauAt_mem_Icc [Fact WeightProperties] {D : CouplingPath} (hD : D.IsAdmissible) (s : ℝ) : D.path.tauAt s ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨-, -, -, -, -, -, hDD⟩ := (Fact.out : WeightProperties)
  obtain ⟨-, -, -, hτ, -⟩ := hDD D hD
  exact (hτ s).1

theorem couplings_pos [Fact WeightProperties] {D : CouplingPath} (hD : D.IsAdmissible) : ∀ f, 0 < D.couplings f := by
  obtain ⟨-, -, -, -, -, -, hDD⟩ := (Fact.out : WeightProperties)
  obtain ⟨-, -, -, -, ht, -⟩ := hDD D hD
  exact fun f => (ht f).1

theorem warpedMetricAt_isSmoothPositiveOn [Fact WeightProperties] [Fact InterpolatedMetricFamilyProperties] {D : CouplingPath} (hD : D.IsAdmissible) (s : ℝ) : (D.warpedMetricAt s).IsSmoothPositiveOn originComplement := by
  obtain ⟨-, -, -, -, -, hτ, -⟩ := (Fact.out : InterpolatedMetricFamilyProperties)
  exact (hτ _ (tauAt_mem_Icc hD s)).1

theorem one_le_fiberWarp_and_fiberWarpProduct_le_coshWeight [Fact WeightProperties] [Fact InterpolatedMetricFamilyProperties] {D : CouplingPath} (hD : D.IsAdmissible) (s : ℝ) (z : ℂ) :
    1 ≤ (D.warpedMetricAt s).firstFiberWarp z ∧ 1 ≤ (D.warpedMetricAt s).secondFiberWarp z ∧ (D.warpedMetricAt s).fiberWarpProduct z ≤ coshWeight z := by
  obtain ⟨-, -, -, -, -, hτ, -⟩ := (Fact.out : InterpolatedMetricFamilyProperties)
  obtain ⟨-, -, -, -, hz⟩ := (hτ _ (tauAt_mem_Icc hD s))
  obtain ⟨-, -, -, -, h1, h2, h3, -⟩ := hz z
  exact ⟨h1, h2, h3⟩

theorem fiberWarpProduct_pos [Fact WeightProperties] [Fact InterpolatedMetricFamilyProperties] {D : CouplingPath} (hD : D.IsAdmissible) (s : ℝ) (z : ℂ) : 0 < (D.warpedMetricAt s).fiberWarpProduct z := by
  obtain ⟨h1, h2, -⟩ := one_le_fiberWarp_and_fiberWarpProduct_le_coshWeight hD s z
  exact mul_pos (by linarith) (by linarith)

theorem volumeDensity_eq_exp_mul_fiberWarpProduct (m : WarpedMetric) (z : ℂ) : m.volumeDensity z = Real.exp (2 * m.logConformalFactor z) * m.fiberWarpProduct z := rfl

theorem contDiffOn_referenceConfigurationAt [Fact WeightProperties] [Fact SeedReferenceProperties] {D : CouplingPath} (hD : D.IsAdmissible) (s : ℝ) : ContDiffOn ℝ ∞ (D.referenceConfigurationAt s) originComplement := by
  obtain ⟨-, -, -, -, -, hcr, -⟩ := (Fact.out : SeedReferenceProperties)
  exact (hcr _ (tauAt_mem_Icc hD s) (D.path.exponentsAt s)).1

theorem potential_referenceConfigurationAt_eq_torusVector [Fact WeightProperties] [Fact SeedReferenceProperties] {D : CouplingPath} (hD : D.IsAdmissible) (s : ℝ) : ∀ z ∈ originComplement,
    potentialRe (D.warpedMetricAt s) (D.referenceConfigurationAt s) z = (diskCutoff z * z.im / ‖z‖ ^ 2) • torusVector (D.path.exponentsAt s) ∧
    potentialIm (D.warpedMetricAt s) (D.referenceConfigurationAt s) z = -(diskCutoff z * z.re / ‖z‖ ^ 2) • torusVector (D.path.exponentsAt s) := by
  obtain ⟨-, -, -, -, -, hcr, -⟩ := (Fact.out : SeedReferenceProperties)
  intro z hz
  obtain ⟨-, -, h⟩ := hcr _ (tauAt_mem_Icc hD s) (D.path.exponentsAt s)
  obtain ⟨-, -, h1, h2, -⟩ := h z hz
  exact ⟨h1, h2⟩

theorem referenceConfigurationAt_eq_fieldSymmetryAction_neg [Fact WeightProperties] [Fact SeedReferenceProperties] {D : CouplingPath} (hD : D.IsAdmissible) (s : ℝ) : ∀ z ∈ originComplement,
    D.referenceConfigurationAt s z = fieldSymmetryAction negationLift (D.referenceConfigurationAt s (-z)) := by
  obtain ⟨-, -, -, -, -, hcr, -⟩ := (Fact.out : SeedReferenceProperties)
  intro z hz
  obtain ⟨-, -, h⟩ := hcr _ (tauAt_mem_Icc hD s) (D.path.exponentsAt s)
  exact (h z hz).1

theorem contDiffOn_potentialRe_potentialIm [Fact WeightProperties] [Fact InterpolatedMetricFamilyProperties] [Fact SeedReferenceProperties] {D : CouplingPath} (hD : D.IsAdmissible) (s : ℝ) :
    ContDiffOn ℝ ∞ (potentialRe (D.warpedMetricAt s) (D.referenceConfigurationAt s)) originComplement ∧ ContDiffOn ℝ ∞ (potentialIm (D.warpedMetricAt s) (D.referenceConfigurationAt s)) originComplement :=
  ⟨(Real.contDiff_exp.comp_contDiffOn (warpedMetricAt_isSmoothPositiveOn hD s).contDiffOn_logConformalFactor).smul (contDiffOn_fst_apply (contDiffOn_referenceConfigurationAt hD s) 0),
   (Real.contDiff_exp.comp_contDiffOn (warpedMetricAt_isSmoothPositiveOn hD s).contDiffOn_logConformalFactor).smul (contDiffOn_fst_apply (contDiffOn_referenceConfigurationAt hD s) 2)⟩

theorem contDiffOn_adjointCovDerivRe_adjointCovDerivIm [Fact WeightProperties] [Fact InterpolatedMetricFamilyProperties] [Fact SeedReferenceProperties] {D : CouplingPath} (hD : D.IsAdmissible) (s : ℝ) {ξ : ℂ → GaugeAlgebra}
    (hξ : ContDiffOn ℝ ∞ ξ originComplement) : ContDiffOn ℝ ∞ (adjointCovDerivRe (D.warpedMetricAt s) (D.referenceConfigurationAt s) ξ) originComplement ∧
      ContDiffOn ℝ ∞ (adjointCovDerivIm (D.warpedMetricAt s) (D.referenceConfigurationAt s) ξ) originComplement :=
  ⟨(contDiffOn_fderiv_apply hξ isOpen_puncturedPlane 1).add (contDiffOn_bracket (contDiffOn_potentialRe_potentialIm hD s).1 hξ),
   (contDiffOn_fderiv_apply hξ isOpen_puncturedPlane Complex.I).add (contDiffOn_bracket (contDiffOn_potentialRe_potentialIm hD s).2 hξ)⟩

theorem infinitesimalGaugeAction_eq_mkField [Fact WeightProperties] [Fact InterpolatedMetricFamilyProperties] [Fact SeedReferenceProperties] [Fact LinearizationCoordFormulas] {D : CouplingPath} (hD : D.IsAdmissible) (s : ℝ)
    {ξ : ℂ → GaugeAlgebra} {z : ℂ} (hz : z ∈ originComplement) (hξ : DifferentiableAt ℝ ξ z) :
    planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.referenceConfigurationAt s) ξ z = mkField ![-(Real.exp (-(D.warpedMetricAt s).logConformalFactor z) • adjointCovDerivRe (D.warpedMetricAt s) (D.referenceConfigurationAt s) ξ z),
      -InfinitesimalGaugeAlgebra.bracket (firstFiberPotential (D.referenceConfigurationAt s) z) (ξ z), -(Real.exp (-(D.warpedMetricAt s).logConformalFactor z) • adjointCovDerivIm (D.warpedMetricAt s) (D.referenceConfigurationAt s) ξ z),
      -InfinitesimalGaugeAlgebra.bracket (secondFiberPotential (D.referenceConfigurationAt s) z) (ξ z)] (infinitesimalRepresentation (ξ z) (spinorField (D.referenceConfigurationAt s) z)) := by
  have hc := differentiableAt_of_contDiffOn_of_isOpen (contDiffOn_referenceConfigurationAt hD s) isOpen_puncturedPlane hz
  exact ((Fact.out : LinearizationCoordFormulas) (D.warpedMetricAt s) originComplement (warpedMetricAt_isSmoothPositiveOn hD s) D.couplings (D.referenceConfigurationAt s) (D.referenceConfigurationAt s) z hz hc hc).2.2.2.2.2.2.2 ξ hξ

theorem contDiffOn_infinitesimalGaugeAction [Fact WeightProperties] [Fact InterpolatedMetricFamilyProperties] [Fact SeedReferenceProperties] [Fact LinearizationCoordFormulas] {D : CouplingPath} (hD : D.IsAdmissible) (s : ℝ)
    {ξ : ℂ → GaugeAlgebra} (hξ : ContDiffOn ℝ ∞ ξ originComplement) : ContDiffOn ℝ ∞ (planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.referenceConfigurationAt s) ξ) originComplement := by
  have he : ContDiffOn ℝ ∞ (fun z => Real.exp (-(D.warpedMetricAt s).logConformalFactor z)) originComplement :=
    Real.contDiff_exp.comp_contDiffOn (warpedMetricAt_isSmoothPositiveOn hD s).contDiffOn_logConformalFactor.neg
  have h := contDiffOn_mkField (U := originComplement) ![fun z => -(Real.exp (-(D.warpedMetricAt s).logConformalFactor z) • adjointCovDerivRe (D.warpedMetricAt s) (D.referenceConfigurationAt s) ξ z),
      fun z => -InfinitesimalGaugeAlgebra.bracket (firstFiberPotential (D.referenceConfigurationAt s) z) (ξ z), fun z => -(Real.exp (-(D.warpedMetricAt s).logConformalFactor z) • adjointCovDerivIm (D.warpedMetricAt s) (D.referenceConfigurationAt s) ξ z),
      fun z => -InfinitesimalGaugeAlgebra.bracket (secondFiberPotential (D.referenceConfigurationAt s) z) (ξ z)] (fun z => infinitesimalRepresentation (ξ z) (spinorField (D.referenceConfigurationAt s) z)) (fun i => by
        fin_cases i
        · exact (he.smul (contDiffOn_adjointCovDerivRe_adjointCovDerivIm hD s hξ).1).neg
        · exact (contDiffOn_bracket (contDiffOn_fst_apply (contDiffOn_referenceConfigurationAt hD s) 1) hξ).neg
        · exact (he.smul (contDiffOn_adjointCovDerivRe_adjointCovDerivIm hD s hξ).2).neg
        · exact (contDiffOn_bracket (contDiffOn_fst_apply (contDiffOn_referenceConfigurationAt hD s) 3) hξ).neg)
      ((infinitesimalRepresentation.contDiff.comp_contDiffOn hξ).clm_apply (contDiffOn_fieldSnd_comp (contDiffOn_referenceConfigurationAt hD s)))
  refine h.congr fun z hz => ?_
  rw [infinitesimalGaugeAction_eq_mkField hD s hz (differentiableAt_of_contDiffOn_of_isOpen hξ isOpen_puncturedPlane hz)]
  congr 1
  funext i; fin_cases i <;> rfl

end RadialFluxEstimates
end MonopoleEquations
