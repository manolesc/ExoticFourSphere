import MonopoleEquations.WeightedAnalysis.FibreAlgebraGaugePart
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations.ScaledConfigurationCalculus
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex

theorem couplingScale_gauge_transform_eq {h : GaugeAmbientAlgebra 2 2} (hh : h * star h = 1) {S Si : GaugeFactor 2 2 → ℝ} (hS : ∀ f, S f * Si f = 1)
    {w : ℝ} (hw : w ≠ 0) (c u : GaugeAlgebra) (Y : GaugeAmbientAlgebra 2 2) :
    c + w • InfinitesimalGaugeAlgebra.couplingScale S (InfinitesimalGaugeAlgebra.adjointAction h u + -InfinitesimalGaugeAlgebra.couplingScale Si (InfinitesimalGaugeAlgebra.ofGaugeAlgebra ((w⁻¹ • (Y + (InfinitesimalGaugeAlgebra.toGaugeAlgebra c * h - h * InfinitesimalGaugeAlgebra.toGaugeAlgebra c))) * star h))) =
      InfinitesimalGaugeAlgebra.adjointAction h (c + w • InfinitesimalGaugeAlgebra.couplingScale S u) - InfinitesimalGaugeAlgebra.ofGaugeAlgebra (Y * star h) := by
  have e1 : InfinitesimalGaugeAlgebra.ofGaugeAlgebra ((Y + (InfinitesimalGaugeAlgebra.toGaugeAlgebra c * h - h * InfinitesimalGaugeAlgebra.toGaugeAlgebra c)) * star h) = InfinitesimalGaugeAlgebra.ofGaugeAlgebra (Y * star h) + c - InfinitesimalGaugeAlgebra.adjointAction h c := by
    rw [← add_sub_assoc, sub_mul, add_mul, mul_assoc (InfinitesimalGaugeAlgebra.toGaugeAlgebra c), hh, mul_one, map_sub, map_add, InfinitesimalGaugeAlgebra.ofGaugeAlgebra_toGaugeAlgebra]; rfl
  rw [smul_mul_assoc, map_smul, e1]
  simp only [map_smul, map_add, map_sub, map_neg, couplingScale_couplingScale_of_mul_eq_one hS, smul_add, smul_sub, smul_neg, smul_smul,
    mul_inv_cancel₀ hw, one_smul, InfinitesimalGaugeAlgebra.couplingScale_adjointAction]
  abel

theorem couplingScale_infinitesimal_gauge_eq {S Si : GaugeFactor 2 2 → ℝ} (hS : ∀ f, S f * Si f = 1) {w : ℝ} (hw : w ≠ 0) (c u ζ : GaugeAlgebra) (X : GaugeAmbientAlgebra 2 2) :
    w • InfinitesimalGaugeAlgebra.couplingScale S (InfinitesimalGaugeAlgebra.bracket ζ u + -InfinitesimalGaugeAlgebra.couplingScale Si
      (InfinitesimalGaugeAlgebra.ofGaugeAlgebra (w⁻¹ • (X + (InfinitesimalGaugeAlgebra.toGaugeAlgebra c * InfinitesimalGaugeAlgebra.toGaugeAlgebra ζ - InfinitesimalGaugeAlgebra.toGaugeAlgebra ζ * InfinitesimalGaugeAlgebra.toGaugeAlgebra c))))) =
      -InfinitesimalGaugeAlgebra.ofGaugeAlgebra X - InfinitesimalGaugeAlgebra.bracket (c + w • InfinitesimalGaugeAlgebra.couplingScale S u) ζ := by
  have e1 : InfinitesimalGaugeAlgebra.ofGaugeAlgebra (X + (InfinitesimalGaugeAlgebra.toGaugeAlgebra c * InfinitesimalGaugeAlgebra.toGaugeAlgebra ζ - InfinitesimalGaugeAlgebra.toGaugeAlgebra ζ * InfinitesimalGaugeAlgebra.toGaugeAlgebra c)) = InfinitesimalGaugeAlgebra.ofGaugeAlgebra X + InfinitesimalGaugeAlgebra.bracket c ζ := by
    rw [map_add]; rfl
  rw [map_smul, e1]
  simp only [map_smul, map_add, map_neg, couplingScale_couplingScale_of_mul_eq_one hS, smul_add, smul_neg, smul_smul,
    mul_inv_cancel₀ hw, one_smul, InfinitesimalGaugeAlgebra.couplingScale_bracket, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
  rw [InfinitesimalGaugeAlgebra.bracket_anticomm (InfinitesimalGaugeAlgebra.couplingScale S u) ζ, smul_neg]
  abel

section
variable (hMW : WeightProperties) {D : CouplingPath} (hD : D.IsAdmissible)
include hMW hD
theorem tauAt_mem_Icc (s : ℝ) : D.path.tauAt s ∈ Set.Icc (0 : ℝ) 1 := ((hMW.2.2.2.2.2.2 D hD).2.2.2.1 s).1
theorem sqrtTwiceCoupling_mul_invSqrtTwiceCoupling (f : GaugeFactor 2 2) : D.sqrtTwiceCoupling f * D.invSqrtTwiceCoupling f = 1 := ((hMW.2.2.2.2.2.2 D hD).2.2.2.2.1 f).2.1
theorem isWeightFamily_baseConnectionWeight : IsWeightFamily D.baseConnectionWeight := (hMW.2.2.2.2.2.2 D hD).2.2.2.2.2.2.1
theorem isWeightFamily_fiberConnectionWeight : IsWeightFamily D.fiberConnectionWeight := (hMW.2.2.2.2.2.2 D hD).2.2.2.2.2.2.2.1
theorem isWeightFamily_spinorWeight : IsWeightFamily D.spinorWeight := (hMW.2.2.2.2.2.2 D hD).2.2.2.2.2.2.2.2.1
theorem isWeightFamily_baseConnectionDualWeight : IsWeightFamily D.baseConnectionDualWeight := (hMW.2.2.2.2.2.2 D hD).2.2.2.2.2.2.2.2.2.1
theorem isWeightFamily_fiberConnectionDualWeight : IsWeightFamily D.fiberConnectionDualWeight := (hMW.2.2.2.2.2.2 D hD).2.2.2.2.2.2.2.2.2.2.1
theorem isWeightFamily_spinorDualWeight : IsWeightFamily D.spinorDualWeight := (hMW.2.2.2.2.2.2 D hD).2.2.2.2.2.2.2.2.2.2.2.1
theorem connectionWeights_ne_zero (s : ℝ) {z : ℂ} (hz : z ∈ originComplement) (i : Fin 4) : connectionWeights D s z i ≠ 0 := by
  fin_cases i
  · exact ((isWeightFamily_baseConnectionWeight hMW hD).pos s z hz).ne'
  · exact ((isWeightFamily_fiberConnectionWeight hMW hD).pos s z hz).ne'
  · exact ((isWeightFamily_baseConnectionWeight hMW hD).pos s z hz).ne'
  · exact ((isWeightFamily_fiberConnectionWeight hMW hD).pos s z hz).ne'

theorem contDiffOn_variation (s : ℝ) (u : rapidEquivariantSubmodule fieldNegationSymmetry) : ContDiffOn ℝ ∞ (D.variation s u.1) originComplement := by
  have hu : ContDiffOn ℝ ∞ u.1 originComplement := (u.2.1 0).contDiffOn
  have hsu : ContDiffOn ℝ ∞ (fun z => fieldCouplingScale D.sqrtTwiceCoupling (u.1 z)) originComplement := (fieldCouplingScale D.sqrtTwiceCoupling).contDiff.comp_contDiffOn hu
  have e : D.variation s u.1 = fun z => D.baseConnectionWeight s z • fieldDiagonal 1 0 0 (fieldCouplingScale D.sqrtTwiceCoupling (u.1 z)) + D.fiberConnectionWeight s z • fieldDiagonal 0 1 0 (fieldCouplingScale D.sqrtTwiceCoupling (u.1 z)) +
      D.spinorWeight s z • fieldDiagonal 0 0 1 (fieldCouplingScale D.sqrtTwiceCoupling (u.1 z)) := by
    funext z
    simp only [CouplingPath.variation, CouplingPath.fieldNormalization, ContinuousLinearMap.comp_apply]
    rw [fieldDiagonal_eq_sum_smul]; rfl
  rw [e]
  exact (((contDiffOn_of_isWeightFamily (isWeightFamily_baseConnectionWeight hMW hD) s).smul ((fieldDiagonal 1 0 0).contDiff.comp_contDiffOn hsu)).add
    ((contDiffOn_of_isWeightFamily (isWeightFamily_fiberConnectionWeight hMW hD) s).smul ((fieldDiagonal 0 1 0).contDiff.comp_contDiffOn hsu))).add
    ((contDiffOn_of_isWeightFamily (isWeightFamily_spinorWeight hMW hD) s).smul ((fieldDiagonal 0 0 1).contDiff.comp_contDiffOn hsu))
end

theorem contDiffOn_referenceConfigurationAt (hMW : WeightProperties) (hSd : SeedReferenceProperties) {D : CouplingPath} (hD : D.IsAdmissible) (s : ℝ) : ContDiffOn ℝ ∞ (D.referenceConfigurationAt s) originComplement :=
  (hSd.2.2.2.2.2.1 _ (tauAt_mem_Icc hMW hD s) (D.path.exponentsAt s)).1
theorem warpedMetricAt_isSmoothPositiveOn (hMW : WeightProperties) (hMZ : InterpolatedMetricFamilyProperties) {D : CouplingPath} (hD : D.IsAdmissible) (s : ℝ) : (D.warpedMetricAt s).IsSmoothPositiveOn originComplement :=
  (hMZ.2.2.2.2.2.1 _ (tauAt_mem_Icc hMW hD s)).1
theorem contDiffOn_configuration (hMW : WeightProperties) (hSd : SeedReferenceProperties) {D : CouplingPath} (hD : D.IsAdmissible) (s : ℝ) (u : rapidEquivariantSubmodule fieldNegationSymmetry) :
    ContDiffOn ℝ ∞ (D.configuration s u.1) originComplement :=
  (contDiffOn_referenceConfigurationAt hMW hSd hD s).add (contDiffOn_variation hMW hD s u)

theorem differentiableAt_of_contDiffOn_puncturedPlane {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f originComplement) {z : ℂ}
    (hz : z ∈ originComplement) : DifferentiableAt ℝ f z :=
  (hf.contDiffAt (isOpen_puncturedPlane.mem_nhds hz)).differentiableAt (by simp)

end MonopoleEquations.ScaledConfigurationCalculus
