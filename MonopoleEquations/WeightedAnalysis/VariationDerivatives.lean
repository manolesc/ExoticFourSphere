import MonopoleEquations.WeightedAnalysis.ModelCoefficientProperties
import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
import MonopoleEquations.WeightedAnalysis.NormalizingMapMassPart
open scoped Quaternion Topology RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace NormalizedDeformationOperator
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

def connectionVariationWeight (D : CouplingPath) (s : ℝ) (z : ℂ) : ℝ := Real.exp ((D.warpedMetricAt s).logConformalFactor z) * D.baseConnectionWeight s z

section
variable (D : CouplingPath) (hD : D.IsAdmissible) (s : ℝ) (u : ℂ → FieldSpace)
include hD

theorem differentiableAt_variation [Fact WeightProperties] [Fact FieldComponentProperties] {z : ℂ} (hz : z ∈ originComplement) (hu : DifferentiableAt ℝ u z) :
    DifferentiableAt ℝ (D.variation s u) z := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hL, -⟩ := (Fact.out : FieldComponentProperties)
  obtain ⟨L, hL⟩ := hL
  obtain ⟨ha, hh, hf⟩ := isWeightFamily_weights D hD
  have e : D.variation s u = fun x => L (D.baseConnectionWeight s x, D.fiberConnectionWeight s x, D.spinorWeight s x) (fieldCouplingScale D.sqrtTwiceCoupling (u x)) := by
    funext x; simp [CouplingPath.variation, CouplingPath.fieldNormalization, hL]
  rw [e]
  exact (L.differentiableAt.comp z ((differentiableAt_of_isWeightFamily ha s hz).prodMk ((differentiableAt_of_isWeightFamily hh s hz).prodMk
    (differentiableAt_of_isWeightFamily hf s hz)))).clm_apply ((fieldCouplingScale D.sqrtTwiceCoupling).differentiableAt.comp z hu)

theorem components_variation [Fact WeightProperties] : potentialRe (D.warpedMetricAt s) (D.variation s u) = (fun x => connectionVariationWeight D s x • (InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling ∘L connectionComponent 0) (u x)) ∧
    potentialIm (D.warpedMetricAt s) (D.variation s u) = (fun x => connectionVariationWeight D s x • (InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling ∘L connectionComponent 2) (u x)) ∧
    firstFiberPotential (D.variation s u) = (fun x => D.fiberConnectionWeight s x • (InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling ∘L connectionComponent 1) (u x)) ∧
    secondFiberPotential (D.variation s u) = (fun x => D.fiberConnectionWeight s x • (InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling ∘L connectionComponent 3) (u x)) ∧
    spinorField (D.variation s u) = (fun x => D.spinorWeight s x • spinorComponent (u x)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> funext x
  · simp only [potentialRe, variation_fst_zero, connectionVariationWeight, smul_smul]; rfl
  · simp only [potentialIm, variation_fst_two, connectionVariationWeight, smul_smul]; rfl
  · simp only [firstFiberPotential, variation_fst_one]; rfl
  · simp only [secondFiberPotential, variation_fst_three]; rfl
  · simp only [spinorField, variation_snd]; rfl

theorem weights_differentiableAt_and_ne_zero [Fact WeightProperties] [Fact InterpolatedMetricFamilyProperties] {z : ℂ} (hz : z ∈ originComplement) :
    (DifferentiableAt ℝ (connectionVariationWeight D s) z ∧ connectionVariationWeight D s z ≠ 0) ∧ (DifferentiableAt ℝ (D.fiberConnectionWeight s) z ∧ D.fiberConnectionWeight s z ≠ 0) ∧
    (DifferentiableAt ℝ (D.spinorWeight s) z ∧ D.spinorWeight s z ≠ 0) ∧ 0 < D.baseConnectionWeight s z := by
  obtain ⟨ha, hh, hf⟩ := isWeightFamily_weights D hD
  have hσ := (differentiableAt_of_isSmoothPositiveOn (warpedMetricAt_isSmoothPositiveOn D hD s) hz).1
  refine ⟨⟨hσ.exp.mul (differentiableAt_of_isWeightFamily ha s hz), (mul_pos (Real.exp_pos _) (ha.pos s z hz)).ne'⟩,
    ⟨differentiableAt_of_isWeightFamily hh s hz, (hh.pos s z hz).ne'⟩, ⟨differentiableAt_of_isWeightFamily hf s hz, (hf.pos s z hz).ne'⟩, ha.pos s z hz⟩

theorem deriv_components_variation [Fact WeightProperties] [Fact InterpolatedMetricFamilyProperties] {z : ℂ} (hz : z ∈ originComplement) (hu : DifferentiableAt ℝ u z) :
    derivAlongReal (potentialRe (D.warpedMetricAt s) (D.variation s u)) z = (connectionVariationWeight D s z * partialLogDeriv (connectionVariationWeight D s) z 0) • InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling ((u z).fst 0) +
      connectionVariationWeight D s z • InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling ((derivAlongReal u z).fst 0) ∧
    derivAlongImag (potentialRe (D.warpedMetricAt s) (D.variation s u)) z = (connectionVariationWeight D s z * partialLogDeriv (connectionVariationWeight D s) z 1) • InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling ((u z).fst 0) +
      connectionVariationWeight D s z • InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling ((derivAlongImag u z).fst 0) ∧
    derivAlongReal (potentialIm (D.warpedMetricAt s) (D.variation s u)) z = (connectionVariationWeight D s z * partialLogDeriv (connectionVariationWeight D s) z 0) • InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling ((u z).fst 2) +
      connectionVariationWeight D s z • InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling ((derivAlongReal u z).fst 2) ∧
    derivAlongImag (potentialIm (D.warpedMetricAt s) (D.variation s u)) z = (connectionVariationWeight D s z * partialLogDeriv (connectionVariationWeight D s) z 1) • InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling ((u z).fst 2) +
      connectionVariationWeight D s z • InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling ((derivAlongImag u z).fst 2) ∧
    derivAlongReal (firstFiberPotential (D.variation s u)) z = (D.fiberConnectionWeight s z * partialLogDeriv (D.fiberConnectionWeight s) z 0) • InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling ((u z).fst 1) +
      D.fiberConnectionWeight s z • InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling ((derivAlongReal u z).fst 1) ∧
    derivAlongImag (firstFiberPotential (D.variation s u)) z = (D.fiberConnectionWeight s z * partialLogDeriv (D.fiberConnectionWeight s) z 1) • InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling ((u z).fst 1) +
      D.fiberConnectionWeight s z • InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling ((derivAlongImag u z).fst 1) ∧
    derivAlongReal (secondFiberPotential (D.variation s u)) z = (D.fiberConnectionWeight s z * partialLogDeriv (D.fiberConnectionWeight s) z 0) • InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling ((u z).fst 3) +
      D.fiberConnectionWeight s z • InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling ((derivAlongReal u z).fst 3) ∧
    derivAlongImag (secondFiberPotential (D.variation s u)) z = (D.fiberConnectionWeight s z * partialLogDeriv (D.fiberConnectionWeight s) z 1) • InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling ((u z).fst 3) +
      D.fiberConnectionWeight s z • InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling ((derivAlongImag u z).fst 3) ∧
    derivAlongReal (spinorField (D.variation s u)) z = (D.spinorWeight s z * partialLogDeriv (D.spinorWeight s) z 0) • (u z).snd + D.spinorWeight s z • (derivAlongReal u z).snd ∧
    derivAlongImag (spinorField (D.variation s u)) z = (D.spinorWeight s z * partialLogDeriv (D.spinorWeight s) z 1) • (u z).snd + D.spinorWeight s z • (derivAlongImag u z).snd := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := components_variation D hD s u
  obtain ⟨⟨fa, fa0⟩, ⟨fh, fh0⟩, ⟨ff, ff0⟩, -⟩ := weights_differentiableAt_and_ne_zero D hD s hz
  rw [h1, h2, h3, h4, h5]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [derivAlongReal_smul_clm_comp fa fa0 hu]; rfl
  · rw [derivAlongImag_smul_clm_comp fa fa0 hu]; rfl
  · rw [derivAlongReal_smul_clm_comp fa fa0 hu]; rfl
  · rw [derivAlongImag_smul_clm_comp fa fa0 hu]; rfl
  · rw [derivAlongReal_smul_clm_comp fh fh0 hu]; rfl
  · rw [derivAlongImag_smul_clm_comp fh fh0 hu]; rfl
  · rw [derivAlongReal_smul_clm_comp fh fh0 hu]; rfl
  · rw [derivAlongImag_smul_clm_comp fh fh0 hu]; rfl
  · rw [derivAlongReal_smul_clm_comp ff ff0 hu]; rfl
  · rw [derivAlongImag_smul_clm_comp ff ff0 hu]; rfl

theorem deriv_logWarps [Fact WeightProperties] [Fact InterpolatedMetricFamilyProperties] {z : ℂ} (hz : z ∈ originComplement) :
    derivAlongReal (logFirstFiberWarp (D.warpedMetricAt s)) z = partialLogDeriv (D.warpedMetricAt s).firstFiberWarp z 0 ∧ derivAlongImag (logFirstFiberWarp (D.warpedMetricAt s)) z = partialLogDeriv (D.warpedMetricAt s).firstFiberWarp z 1 ∧
    derivAlongReal (logSecondFiberWarp (D.warpedMetricAt s)) z = partialLogDeriv (D.warpedMetricAt s).secondFiberWarp z 0 ∧ derivAlongImag (logSecondFiberWarp (D.warpedMetricAt s)) z = partialLogDeriv (D.warpedMetricAt s).secondFiberWarp z 1 ∧
    derivAlongReal (logConformalWarpProduct (D.warpedMetricAt s)) z = derivAlongReal (D.warpedMetricAt s).logConformalFactor z + (partialLogDeriv (D.warpedMetricAt s).firstFiberWarp z 0 + partialLogDeriv (D.warpedMetricAt s).secondFiberWarp z 0) ∧
    derivAlongImag (logConformalWarpProduct (D.warpedMetricAt s)) z = derivAlongImag (D.warpedMetricAt s).logConformalFactor z + (partialLogDeriv (D.warpedMetricAt s).firstFiberWarp z 1 + partialLogDeriv (D.warpedMetricAt s).secondFiberWarp z 1) := by
  obtain ⟨hσ, hP, hQ⟩ := differentiableAt_of_isSmoothPositiveOn (warpedMetricAt_isSmoothPositiveOn D hD s) hz
  obtain ⟨P1, Q1⟩ := one_le_fiberWarps D hD s z
  have P0 : (D.warpedMetricAt s).firstFiberWarp z ≠ 0 := by linarith
  have Q0 : (D.warpedMetricAt s).secondFiberWarp z ≠ 0 := by linarith
  have hW : (D.warpedMetricAt s).fiberWarpProduct = fun x => (D.warpedMetricAt s).firstFiberWarp x * (D.warpedMetricAt s).secondFiberWarp x := rfl
  have hWd : DifferentiableAt ℝ (D.warpedMetricAt s).fiberWarpProduct z := by rw [hW]; exact hP.mul hQ
  have W0 : (D.warpedMetricAt s).fiberWarpProduct z ≠ 0 := by rw [hW]; exact mul_ne_zero P0 Q0
  have hdW : ∀ j, partialLogDeriv (D.warpedMetricAt s).fiberWarpProduct z j = partialLogDeriv (D.warpedMetricAt s).firstFiberWarp z j + partialLogDeriv (D.warpedMetricAt s).secondFiberWarp z j := by
    intro j; rw [hW]; exact partialLogDeriv_mul hP hQ P0 Q0 j
  have hL : logConformalWarpProduct (D.warpedMetricAt s) = fun x => (D.warpedMetricAt s).logConformalFactor x + Real.log ((D.warpedMetricAt s).fiberWarpProduct x) := rfl
  have hlogW : DifferentiableAt ℝ (fun x => Real.log ((D.warpedMetricAt s).fiberWarpProduct x)) z := hWd.log W0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fderiv_log_eq_partialLogDeriv hP P0 0
  · exact fderiv_log_eq_partialLogDeriv hP P0 1
  · exact fderiv_log_eq_partialLogDeriv hQ Q0 0
  · exact fderiv_log_eq_partialLogDeriv hQ Q0 1
  · rw [hL, ← hdW]; unfold derivAlongReal; rw [fderiv_fun_add hσ hlogW]
    simpa [coordDirection] using congrArg (fun r => fderiv ℝ (D.warpedMetricAt s).logConformalFactor z 1 + r) (fderiv_log_eq_partialLogDeriv hWd W0 0)
  · rw [hL, ← hdW]; unfold derivAlongImag; rw [fderiv_fun_add hσ hlogW]
    simpa [coordDirection] using congrArg (fun r => fderiv ℝ (D.warpedMetricAt s).logConformalFactor z Complex.I + r) (fderiv_log_eq_partialLogDeriv hWd W0 1)

end
end NormalizedDeformationOperator
end MonopoleEquations
