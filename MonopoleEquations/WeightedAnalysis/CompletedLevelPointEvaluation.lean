import MonopoleEquations.WeightedAnalysis.CompletedLevelProjections
import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath
namespace CompletedGaugeAlgebraEvaluation

theorem norm_fst_le_and_norm_snd_le {D : CouplingPath} (a : OrthogonalSum ℝ D.fibreAlgebraLimitSubspace) : ‖a.fst‖ ≤ ‖a‖ ∧ ‖(a.snd : ModelFibreAlgebra)‖ ≤ ‖a‖ := by
  have h := WithLp.prod_norm_sq_eq_of_L2 a
  have h1 : ‖(a.snd : ModelFibreAlgebra)‖ = ‖a.snd‖ := rfl
  rw [h1]
  constructor
  · nlinarith [norm_nonneg a, norm_nonneg a.fst, norm_nonneg a.snd, sq_nonneg ‖a.snd‖]
  · nlinarith [norm_nonneg a, norm_nonneg a.fst, norm_nonneg a.snd, sq_nonneg ‖a.fst‖]

theorem orthogonalSum_eq_zero_of_fst_of_snd {D : CouplingPath} (a : OrthogonalSum ℝ D.fibreAlgebraLimitSubspace) (h1 : a.fst = 0) (h2 : (a.snd : ModelFibreAlgebra) = 0) : a = 0 := by
  have h := WithLp.prod_norm_sq_eq_of_L2 a
  have h3 : a.snd = 0 := Subtype.ext h2
  rw [h1, h3, norm_zero, norm_zero] at h
  exact norm_eq_zero.1 (by nlinarith [norm_nonneg a])

theorem exists_norm_limitPartCLM_le [Fact ScaleFunctionsProperties] [Fact TipParallelSectionProperties] (D : CouplingPath) (hD : D.IsAdmissible) :
    ∃ C, 0 ≤ C ∧ ∀ z, ‖limitPartCLM D z‖ ≤ C := by
  obtain ⟨Cp, hCp⟩ := ((Fact.out : TipParallelSectionProperties) D hD).2.2.2.2.1
  refine ⟨‖fibreOne‖ + max Cp 0, by positivity, fun z => ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a => ?_
  obtain ⟨ha1, ha2⟩ := norm_fst_le_and_norm_snd_le a
  have hc := (Fact.out : ScaleFunctionsProperties).2.1 z
  have hp := (hCp a.snd.1 z).1
  have e1 : |diskCutoff z| ≤ 1 := by rw [abs_of_nonneg hc.1]; exact hc.2.1
  have e2 : ‖D.fibreAlgebraAngularTransport a.snd.1 z‖ ≤ max Cp 0 * ‖a‖ :=
    hp.trans (mul_le_mul (le_max_left _ _) ha2 (norm_nonneg _) (le_max_right _ _))
  show ‖a.fst • fibreOne + diskCutoff z • D.fibreAlgebraAngularTransport a.snd.1 z‖ ≤ _
  calc _ ≤ ‖a.fst • fibreOne‖ + ‖diskCutoff z • D.fibreAlgebraAngularTransport a.snd.1 z‖ := norm_add_le _ _
    _ = ‖a.fst‖ * ‖fibreOne‖ + |diskCutoff z| * ‖D.fibreAlgebraAngularTransport a.snd.1 z‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs (diskCutoff z)]
    _ ≤ ‖a‖ * ‖fibreOne‖ + 1 * (max Cp 0 * ‖a‖) :=
        add_le_add (mul_le_mul_of_nonneg_right ha1 (norm_nonneg _)) (mul_le_mul e1 e2 (norm_nonneg _) zero_le_one)
    _ = _ := by ring

theorem exists_abs_connectionWeight_le [Fact ScaledDerivBoundedCalculus] [Fact WeightProperties] : ∃ C, 0 ≤ C ∧ ∀ z ∈ originComplement, |connectionWeight z| ≤ C := by
  obtain ⟨C, hC⟩ := (((Fact.out : ScaledDerivBoundedCalculus) ℝ ℝ ℝ).2.2.2.1 0 connectionWeight (Fact.out : WeightProperties).2.2.2.1).2.1
  refine ⟨max C 0, le_max_right _ _, fun z hz => ?_⟩
  have := hC z hz
  rw [Real.rpow_zero, mul_one, Real.norm_eq_abs] at this
  exact this.trans (le_max_left _ _)

theorem one_le_slowWeight [Fact ScaleFunctionsProperties] (z : ℂ) : 1 ≤ slowWeight z := ((Fact.out : ScaleFunctionsProperties).2.2.1 z).2.2.1

theorem exists_norm_evalAt_section_le_mul_inv_slowWeight [Fact ScaleFunctionsProperties] [Fact StandardScaleEvaluation] (s : InnerProductScale (rapidEquivariantSubmodule fibreNegationSymmetry)) (hs : IsStandardScale s) (m : ℕ) (hm : 4 ≤ m) :
    ∃ C, 0 ≤ C ∧ ∀ z ∈ originComplement, ‖evalAt s m z‖ ≤ C * (slowWeight z)⁻¹ := by
  obtain ⟨C, hC⟩ := ((Fact.out : StandardScaleEvaluation) ModelFibreAlgebra fibreNegationSymmetry s hs m hm).2.1
  refine ⟨max C 0, le_max_right _ _, fun z hz => ?_⟩
  have h1 := one_le_slowWeight z
  have h2 : slowWeight z ^ (-(m : ℝ)) ≤ (slowWeight z)⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by
      have : (4 : ℝ) ≤ m := by exact_mod_cast hm
      linarith)
  have h3 : 0 ≤ slowWeight z ^ (-(m : ℝ)) := Real.rpow_nonneg (by linarith) _
  calc ‖evalAt s m z‖ ≤ C * slowWeight z ^ (-(m : ℝ)) := hC z hz
    _ ≤ max C 0 * slowWeight z ^ (-(m : ℝ)) := mul_le_mul_of_nonneg_right (le_max_left _ _) h3
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (le_max_right _ _)

def weightSmulCLM (z : ℂ) : ModelFibreAlgebra →L[ℝ] ModelFibreAlgebra := connectionWeight z • ContinuousLinearMap.id ℝ ModelFibreAlgebra
theorem weightSmulCLM_apply (z : ℂ) (w : ModelFibreAlgebra) : weightSmulCLM z w = connectionWeight z • w := rfl
theorem norm_weightSmulCLM_le (z : ℂ) : ‖weightSmulCLM z‖ ≤ |connectionWeight z| :=
  ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun w => by
    rw [weightSmulCLM_apply, norm_smul, Real.norm_eq_abs (connectionWeight z)]

section
variable {D : CouplingPath} (𝒮 : D.GaugeSliceSystem) (s : InnerProductScale (rapidEquivariantSubmodule fibreNegationSymmetry)) (m : ℕ)

def evalCompletedAt (z : ℂ) : 𝒮.algebraScale.CompletedLevel m →L[ℝ] ModelFibreAlgebra := limitPartCLM D z ∘L limitProjection 𝒮 m + weightSmulCLM z ∘L (evalAt s m z ∘L sectionProjection 𝒮 s m)
def limitScalarComponent : 𝒮.algebraScale.CompletedLevel m →L[ℝ] ℝ := fstCLM D ∘L limitProjection 𝒮 m

theorem evalAt_apply (z : ℂ) (x : 𝒮.algebraScale.CompletedLevel m) :
    evalCompletedAt 𝒮 s m z x = limitPartCLM D z (limitProjection 𝒮 m x) + connectionWeight z • evalAt s m z (sectionProjection 𝒮 s m x) := rfl

variable [Fact ContinuousExtensionProperties] {s} (hσ : 𝒮.algebraScale = (InnerProductScale.ofInnerProductSpace (OrthogonalSum ℝ D.fibreAlgebraLimitSubspace)).orthogonalProd s)
include hσ

theorem limitScalarComponent_toCompletedLevel (g : D.FibreAlgebraSectionSpace) : limitScalarComponent 𝒮 m (𝒮.algebraScale.toCompletedLevel m g) = scalarPart g := by
  rw [limitScalarComponent, ContinuousLinearMap.comp_apply, limitProjection_toCompletedLevel 𝒮 m hσ, firstCoord_apply]; rfl

theorem evalAt_sectionProjection_toCompletedLevel [Fact StandardScaleEvaluation] (hs : IsStandardScale s) (hm : 4 ≤ m) (z : ℂ) (hz : z ∈ originComplement) (g : D.FibreAlgebraSectionSpace) :
    evalAt s m z (sectionProjection 𝒮 s m (𝒮.algebraScale.toCompletedLevel m g)) = g.2.1 z := by
  have h2 := sectionProjection_toCompletedLevel 𝒮 m hσ g
  have h3 := ((Fact.out : StandardScaleEvaluation) ModelFibreAlgebra fibreNegationSymmetry s hs m hm).1 z hz g.2
  exact (congrArg (evalAt s m z) h2).trans h3

theorem evalAt_toCompletedLevel [Fact StandardScaleEvaluation] (hs : IsStandardScale s) (hm : 4 ≤ m) (z : ℂ) (hz : z ∈ originComplement) (g : D.FibreAlgebraSectionSpace) :
    evalCompletedAt 𝒮 s m z (𝒮.algebraScale.toCompletedLevel m g) = fibreAlgebraFunction g z := by
  have h1 := limitProjection_toCompletedLevel 𝒮 m hσ g
  have h4 := evalAt_sectionProjection_toCompletedLevel 𝒮 m hσ hs hm z hz g
  rw [evalAt_apply, h1, h4]
  exact (fibreAlgebraFunction_eq_add g z).symm

theorem exists_norm_evalAt_le [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] [Fact WeightProperties] [Fact TipParallelSectionProperties] [Fact StandardScaleEvaluation] (hD : D.IsAdmissible)
    (hs : IsStandardScale s) (hm : 4 ≤ m) : ∃ C, ∀ z ∈ originComplement, ‖evalCompletedAt 𝒮 s m z‖ ≤ C := by
  obtain ⟨Cf, hCf0, hCf⟩ := exists_norm_limitPartCLM_le D hD
  obtain ⟨Cw, hCw0, hCw⟩ := exists_abs_connectionWeight_le
  obtain ⟨Ce, hCe0, hCe⟩ := exists_norm_evalAt_section_le_mul_inv_slowWeight s hs m hm
  refine ⟨Cf * 1 + Cw * (Ce * 1), fun z hz => ?_⟩
  have h1 := one_le_slowWeight z
  have hr : (slowWeight z)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  have hev : ‖evalAt s m z‖ ≤ Ce := (hCe z hz).trans (by nlinarith [inv_nonneg.2 (show (0:ℝ) ≤ slowWeight z by linarith)])
  have hP1 := norm_limitProjection_le_one 𝒮 m hσ
  have hproj := norm_sectionProjection_le_one 𝒮 m hσ
  have a1 : ‖limitPartCLM D z ∘L limitProjection 𝒮 m‖ ≤ Cf * 1 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hCf z) hP1 (norm_nonneg _) hCf0)
  have a2 : ‖evalAt s m z ∘L sectionProjection 𝒮 s m‖ ≤ Ce * 1 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hev hproj (norm_nonneg _) hCe0)
  have a3 : ‖weightSmulCLM z ∘L (evalAt s m z ∘L sectionProjection 𝒮 s m)‖ ≤ Cw * (Ce * 1) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul ((norm_weightSmulCLM_le z).trans (hCw z hz)) a2 (norm_nonneg _) hCw0)
  have a0 : evalCompletedAt 𝒮 s m z = limitPartCLM D z ∘L limitProjection 𝒮 m + weightSmulCLM z ∘L (evalAt s m z ∘L sectionProjection 𝒮 s m) := rfl
  exact (le_of_eq (congrArg norm a0)).trans ((norm_add_le _ _).trans (add_le_add a1 a3))
end

end CompletedGaugeAlgebraEvaluation
end MonopoleEquations
