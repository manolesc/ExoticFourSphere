import MonopoleEquations.WeightedAnalysis.ModelCoefficientProperties
import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
import MonopoleEquations.WeightedAnalysis.PartialLogDerivCalculus
open scoped Quaternion Topology RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace NormalizedDeformationOperator
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem exp_two_mul_eq_mul_self (x : ℝ) : Real.exp (2 * x) = Real.exp x * Real.exp x := by
  rw [two_mul, Real.exp_add]

section
variable (D : CouplingPath) (hD : D.IsAdmissible) (s : ℝ)
include hD

theorem tauAt_mem_Icc [Fact WeightProperties] : D.path.tauAt s ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨-, -, -, -, -, -, h⟩ := (Fact.out : WeightProperties)
  obtain ⟨-, -, -, h3, -⟩ := h D hD
  exact (h3 s).1

theorem warpedMetricAt_isSmoothPositiveOn [Fact WeightProperties] [Fact InterpolatedMetricFamilyProperties] : (D.warpedMetricAt s).IsSmoothPositiveOn originComplement := by
  obtain ⟨-, -, -, -, -, h, -⟩ := (Fact.out : InterpolatedMetricFamilyProperties)
  exact (h _ (tauAt_mem_Icc D hD s)).1

theorem one_le_fiberWarps [Fact WeightProperties] [Fact InterpolatedMetricFamilyProperties] (z : ℂ) : 1 ≤ (D.warpedMetricAt s).firstFiberWarp z ∧ 1 ≤ (D.warpedMetricAt s).secondFiberWarp z := by
  obtain ⟨-, -, -, -, -, h, -⟩ := (Fact.out : InterpolatedMetricFamilyProperties)
  obtain ⟨-, -, -, -, hz⟩ := h _ (tauAt_mem_Icc D hD s)
  obtain ⟨-, -, -, -, h1, h2, -⟩ := hz z
  exact ⟨h1, h2⟩

theorem referenceConfigurationAt_components [Fact WeightProperties] [Fact SeedReferenceProperties] {z : ℂ} (hz : z ∈ originComplement) :
    DifferentiableAt ℝ (D.referenceConfigurationAt s) z ∧ firstFiberPotential (D.referenceConfigurationAt s) z = ((1 - diskCutoff z) * Real.tanh z.re / 2) • diagonalBasisSum ∧
    secondFiberPotential (D.referenceConfigurationAt s) z = ((1 - diskCutoff z) * Real.tanh z.im / 2) • diagonalBasisSum ∧ spinorField (D.referenceConfigurationAt s) z = (1 - diskCutoff z) • basePointSpinor := by
  obtain ⟨-, -, -, -, -, h, -⟩ := (Fact.out : SeedReferenceProperties)
  obtain ⟨h1, -, h3⟩ := h _ (tauAt_mem_Icc D hD s) (D.path.exponentsAt s)
  obtain ⟨-, -, -, -, e1, e3, e4⟩ := h3 z hz
  refine ⟨(h1.contDiffAt (isOpen_puncturedPlane.mem_nhds hz)).differentiableAt (by simp), e1, e3, e4⟩

theorem isWeightFamily_weights [Fact WeightProperties] : IsWeightFamily D.baseConnectionWeight ∧ IsWeightFamily D.fiberConnectionWeight ∧ IsWeightFamily D.spinorWeight := by
  obtain ⟨-, -, -, -, -, -, h⟩ := (Fact.out : WeightProperties)
  obtain ⟨-, -, -, -, -, -, ha, hh, hf, -⟩ := h D hD
  exact ⟨ha, hh, hf⟩

theorem lengthScale_rpow_coneExponentAt [Fact WeightProperties] (z : ℂ) : lengthScale z ^ D.coneExponentAt s = lengthScale z * Real.exp ((D.warpedMetricAt s).logConformalFactor z) := by
  obtain ⟨-, -, -, -, -, -, h⟩ := (Fact.out : WeightProperties)
  obtain ⟨-, -, -, -, -, he, -⟩ := h D hD
  rw [he s z, show lengthScale z * lengthScale z ^ (D.coneExponentAt s - 1) = lengthScale z ^ (1 + (D.coneExponentAt s - 1)) by
    rw [Real.rpow_add (lengthScale_pos z), Real.rpow_one]]
  congr 1; ring

theorem invSqrtTwiceCoupling_mul_sqrtTwiceCoupling [Fact WeightProperties] (f : GaugeFactor 2 2) : D.invSqrtTwiceCoupling f * D.sqrtTwiceCoupling f = 1 := by
  obtain ⟨-, -, -, -, -, -, h⟩ := (Fact.out : WeightProperties)
  obtain ⟨-, -, -, -, h4, -⟩ := h D hD
  rw [mul_comm]; exact (h4 f).2.1

theorem couplingScale_invSqrtTwiceCoupling_sqrtTwiceCoupling [Fact WeightProperties] (y : GaugeAlgebra) : InfinitesimalGaugeAlgebra.couplingScale D.invSqrtTwiceCoupling (InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling y) = y := by
  ext α; simp [InfinitesimalGaugeAlgebra.couplingScale, ← mul_assoc, invSqrtTwiceCoupling_mul_sqrtTwiceCoupling D hD]

end

theorem doubledLengthScale_eq_one_or_cutoff_eq_one [Fact WeightProperties] [Fact ScaleFunctionsProperties] (z : ℂ) : doubledLengthScale z = 1 ∨ diskCutoff z = 1 := by
  obtain ⟨-, -, -, -, -, h, -⟩ := (Fact.out : WeightProperties)
  obtain ⟨-, hc, -⟩ := (Fact.out : ScaleFunctionsProperties)
  by_cases hn : ‖z‖ ≤ 1 / 2
  · exact Or.inr ((hc z).2.2.1 hn)
  · exact Or.inl ((h z).2.2.2.2.2.1 (by linarith))

theorem slowWeight_pos [Fact ScaleFunctionsProperties] (z : ℂ) : 0 < slowWeight z := by
  obtain ⟨-, -, hc, -⟩ := (Fact.out : ScaleFunctionsProperties)
  linarith [(hc z).2.2.1]

theorem modelWeight_isWeight [Fact WeightProperties] (a : ℝ) : IsWeight (modelWeight a) := by
  obtain ⟨-, -, -, -, h, -⟩ := (Fact.out : WeightProperties)
  exact h a

theorem bracket_couplingScale [Fact FieldComponentProperties] (a : GaugeFactor 2 2 → ℝ) (ξ ζ : GaugeAlgebra) : InfinitesimalGaugeAlgebra.bracket ξ (InfinitesimalGaugeAlgebra.couplingScale a ζ) = InfinitesimalGaugeAlgebra.couplingScale a (InfinitesimalGaugeAlgebra.bracket ξ ζ) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := (Fact.out : FieldComponentProperties)
  exact (h a).2.2.2.2.2.1 ξ ζ

section
variable (D : CouplingPath) (s : ℝ) (u : ℂ → FieldSpace)
theorem variation_fst_zero (x : ℂ) : (D.variation s u x).fst 0 = D.baseConnectionWeight s x • InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling ((u x).fst 0) := by
  simp [CouplingPath.variation, CouplingPath.fieldNormalization, fieldDiagonal, fieldCouplingScale, mkFieldCLM, connectionComponent, spinorComponent, orthogonalSumProd, piLpCLM, piLpProj, orthogonalSumFst, orthogonalSumSnd]
theorem variation_fst_one (x : ℂ) : (D.variation s u x).fst 1 = D.fiberConnectionWeight s x • InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling ((u x).fst 1) := by
  simp [CouplingPath.variation, CouplingPath.fieldNormalization, fieldDiagonal, fieldCouplingScale, mkFieldCLM, connectionComponent, spinorComponent, orthogonalSumProd, piLpCLM, piLpProj, orthogonalSumFst, orthogonalSumSnd]
theorem variation_fst_two (x : ℂ) : (D.variation s u x).fst 2 = D.baseConnectionWeight s x • InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling ((u x).fst 2) := by
  simp [CouplingPath.variation, CouplingPath.fieldNormalization, fieldDiagonal, fieldCouplingScale, mkFieldCLM, connectionComponent, spinorComponent, orthogonalSumProd, piLpCLM, piLpProj, orthogonalSumFst, orthogonalSumSnd]
theorem variation_fst_three (x : ℂ) : (D.variation s u x).fst 3 = D.fiberConnectionWeight s x • InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling ((u x).fst 3) := by
  simp [CouplingPath.variation, CouplingPath.fieldNormalization, fieldDiagonal, fieldCouplingScale, mkFieldCLM, connectionComponent, spinorComponent, orthogonalSumProd, piLpCLM, piLpProj, orthogonalSumFst, orthogonalSumSnd]
theorem variation_snd (x : ℂ) : (D.variation s u x).snd = D.spinorWeight s x • (u x).snd := by
  simp [CouplingPath.variation, CouplingPath.fieldNormalization, fieldDiagonal, fieldCouplingScale, mkFieldCLM, connectionComponent, spinorComponent, orthogonalSumProd, piLpCLM, piLpProj, orthogonalSumFst, orthogonalSumSnd]
end
end NormalizedDeformationOperator
end MonopoleEquations
