import MonopoleEquations.WeightedAnalysis.CutoffParallelSection
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

namespace CovariantDerivCoefficient
theorem pairedSlotProjection_firstOrderOperator (B : ℂ → ModelFibreAlgebra →L[ℝ] FibreTensorSpace) (u : ℂ → ModelFibreAlgebra) (z : ℂ) (i : Fin 2) :
    pairedSlotProjection i (firstOrderOperator pairedSlotInclusion B u z) = lengthScale z • fderiv ℝ u z (coordDirection i) + pairedSlotProjection i (B z (u z)) := by
  fin_cases i <;> simp [firstOrderOperator_fst, evenSlot, coordDirection]

theorem covariantDeriv_connectionWeight_smul_eq [Fact ScaleFunctionsProperties] [Fact WeightProperties] [Fact SeedReferenceProperties] [Fact FieldComponentProperties] [Fact FibreAlgebraOperationsContinuousLinear] {D : CouplingPath} (hD : D.IsAdmissible)
    (s : ℝ) (z : ℂ) (hz : z ∈ originComplement) (v : ModelFibreAlgebra) : D.gaugeCovariantDerivative s 0 (fun x => connectionWeight x • v) z = slowWeight z • covariantDerivCoeff D s z v := by
  rw [gaugeCovariantDerivative_connectionWeight_smul hD s (fun _ => v) z hz (differentiableAt_const v)]
  simp [firstOrderOperator]

theorem covariantDerivCoeff_comp_fibreNegationSymmetry [Fact ScaleFunctionsProperties] [Fact WeightProperties] [Fact SeedReferenceProperties] [Fact FieldComponentProperties] [Fact FibreAlgebraOperationsContinuousLinear] {D : CouplingPath} (hD : D.IsAdmissible)
    (s : ℝ) (z : ℂ) (hz : z ∈ originComplement) : covariantDerivCoeff D s z ∘L fibreNegationSymmetry = fibreTensorNegationSymmetry ∘L covariantDerivCoeff D s (-z) := by
  ext1 w
  have hz' : -z ∈ originComplement := by
    simp only [originComplement, Set.mem_compl_iff, Set.mem_singleton_iff, neg_eq_zero] at hz ⊢; exact hz
  have h := gaugeCovariantDerivative_comp_neg hD s (fun x => connectionWeight x • w) (fun x => connectionWeight x • fibreNegationSymmetry w)
    (fun x _ => by simp only [map_smul, (doubledLengthScale_spec x).2.2.1]) z hz ((differentiableAt_connectionWeight hz').smul_const w)
  rw [covariantDeriv_connectionWeight_smul_eq hD s z hz, covariantDeriv_connectionWeight_smul_eq hD s (-z) hz', map_smul, (lengthScale_slowWeight_bounds z).2.2.2.2.2.1] at h
  have hr : slowWeight z ≠ 0 := (lt_of_lt_of_le one_pos (lengthScale_slowWeight_bounds z).2.2.1).ne'
  exact smul_right_injective FibreTensorSpace hr h

theorem basePotential_eq_of_mem_puncturedPlane [Fact WeightProperties] [Fact SeedReferenceProperties] {D : CouplingPath} (hD : D.IsAdmissible) (s : ℝ) (z : ℂ) (hz : z ∈ originComplement) :
    D.basePotential s z 0 = (PlanarFieldEquations.radialCutoff z * z.im / ‖z‖ ^ 2) • torusVector (D.path.exponentsAt s) ∧
    D.basePotential s z 1 = -(PlanarFieldEquations.radialCutoff z * z.re / ‖z‖ ^ 2) • torusVector (D.path.exponentsAt s) := by
  obtain ⟨-, hA, hH, -⟩ := referenceConfiguration_symm_and_components _ ((coneExponentAt_spec_of_isAdmissible hD).2.1 s).1 (D.path.exponentsAt s) z hz
  exact ⟨hA, hH⟩

theorem radial_pairedSlotProjection_covariantDerivCoeff [Fact ScaleFunctionsProperties] [Fact WeightProperties] [Fact SeedReferenceProperties] [Fact FieldComponentProperties] [Fact FibreAlgebraOperationsContinuousLinear] {D : CouplingPath} (hD : D.IsAdmissible)
    (s : ℝ) (z : ℂ) (hz : z ∈ originComplement) (w : ModelFibreAlgebra) :
    (z.re / ‖z‖) • pairedSlotProjection 0 (covariantDerivCoeff D s z w) + (z.im / ‖z‖) • pairedSlotProjection 1 (covariantDerivCoeff D s z w) =
      (lengthScale z * (z.re / ‖z‖ * partialLogDeriv connectionWeight z 0 + z.im / ‖z‖ * partialLogDeriv connectionWeight z 1)) • w := by
  obtain ⟨h0, h1⟩ := basePotential_eq_of_mem_puncturedPlane hD s z hz
  simp only [pairedSlotProjection_apply, evenSlot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.reduceFinMk, covariantDerivCoeff_fst, h0, h1,
    commutatorRep_smul, ContinuousLinearMap.smul_apply, smul_smul, neg_smul, commutatorRep_neg, ContinuousLinearMap.neg_apply]
  module

theorem pairedSlotProjection_covariantDerivCoeff_of_mem_outside [Fact ScaleFunctionsProperties] [Fact WeightProperties] [Fact SeedReferenceProperties] [Fact FieldComponentProperties] [Fact FibreAlgebraOperationsContinuousLinear] {D : CouplingPath} (hD : D.IsAdmissible)
    (s : ℝ) (z : ℂ) (hz : z ∈ outsideUnitDisk) (w : ModelFibreAlgebra) (i : Fin 2) : pairedSlotProjection i (covariantDerivCoeff D s z w) = partialLogDeriv connectionWeight z i • w := by
  have hz1 : 1 < ‖z‖ := hz
  have hz0 : z ∈ originComplement := by
    simp only [originComplement, Set.mem_compl_iff, Set.mem_singleton_iff]; intro h; subst h; norm_num at hz1
  obtain ⟨h0, h1⟩ := basePotential_eq_of_mem_puncturedPlane hD s z hz0
  have hc : PlanarFieldEquations.radialCutoff z = 0 := (cutoff_mem_Icc_and_support z).2.2.2 hz1.le
  have he : lengthScale z = 1 := ((lengthScale_slowWeight_bounds z).2.2.2.2.2.2 hz1.le).1
  fin_cases i <;> simp [pairedSlotProjection_apply, evenSlot, covariantDerivCoeff_fst, h0, h1, hc, he, commutatorRep_zero]
end CovariantDerivCoefficient
open CovariantDerivCoefficient

theorem covariantDeriv_form [Fact ScaleFunctionsProperties] [Fact WeightClassProperties] [Fact ScaledDerivBoundedCalculus] [Fact WeightProperties] [Fact CoefficientsScaledBoundedEquivariant] [Fact FieldComponentProperties]
    [Fact TipParallelSectionProperties] [Fact SeedReferenceProperties] [Fact GradientTypeCoercive] : CovariantDerivExplicitForm := by
  intro D hD
  refine ⟨pairedSlotInclusion, pairedSlotProjection, covariantDerivCoeff D, isScaledDerivBoundedFamily_covariantDerivCoeff hD, pairedSlotInclusion_comp_fibreNegationSymmetry, fun s z hz => covariantDerivCoeff_comp_fibreNegationSymmetry hD s z hz, fun s => ?_, fun i τ => rfl,
    fun s z hz _ w => radial_pairedSlotProjection_covariantDerivCoeff hD s z hz w, fun s z hz w i => pairedSlotProjection_covariantDerivCoeff_of_mem_outside hD s z hz w i,
    fun s u z hz hu => ⟨fun i => pairedSlotProjection_firstOrderOperator _ u z i, gaugeCovariantDerivative_connectionWeight_smul hD s u z hz hu⟩,
    fun s c c' a G G' z _ hG hG' => gaugeCovariantDerivative_add_smul D s c c' a G G' z hG hG', fun s z _ => gaugeCovariantDerivative_fibreOne D s z,
    fun w hw => ⟨fun p => isScaledDerivBoundedFamily_covariantDeriv_cutoffSmulParallel hD hw p, fun s z hz => ⟨gaugeCovariantDerivative_cutoffSmulParallel_eq_negationSymmetry hD hw s z hz, gaugeCovariantDerivative_cutoffSmulParallel_eq_zero_of_not_mem_annulus hD hw s z hz⟩⟩⟩
  refine (Fact.out : GradientTypeCoercive) ModelFibreAlgebra FibreTensorSpace fibreNegationSymmetry pairedSlotInclusion pairedSlotProjection (covariantDerivCoeff D s) (1 / 10) (by norm_num)
    ((isScaledDerivBoundedFamily_closure_properties (A' := ModelFibreAlgebra) (A'' := ModelFibreAlgebra) (isScaledDerivBoundedFamily_covariantDerivCoeff hD)).1 s) isAdjointPair_pairedSlotInclusion pairedSlotProjection_comp_pairedSlotInclusion (fun ε hε => ?_) (fun z hz => ?_)
  · refine ⟨2 - Real.log ε, fun z hz hT hR => ?_⟩
    have hT' : ‖z‖ < 1 / 4 := hT
    have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
    have hρ := ((lengthScale_slowWeight_bounds_of_mem_puncturedPlane z hz).2.2 (by linarith)).2.2
    have hlt : ‖z‖ < ε := by
      rw [← Real.log_lt_log_iff hr hε]; linarith
    have hop : (z.re / ‖z‖) • pairedSlotProjection 0 ∘L covariantDerivCoeff D s z + (z.im / ‖z‖) • pairedSlotProjection 1 ∘L covariantDerivCoeff D s z - (1 / 10 : ℝ) • (1 : ModelFibreAlgebra →L[ℝ] ModelFibreAlgebra) =
        (lengthScale z * (z.re / ‖z‖ * partialLogDeriv connectionWeight z 0 + z.im / ‖z‖ * partialLogDeriv connectionWeight z 1) - 1 / 10) • (1 : ModelFibreAlgebra →L[ℝ] ModelFibreAlgebra) := by
      ext1 w
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.one_apply, radial_pairedSlotProjection_covariantDerivCoeff hD s z hz w, sub_smul]
    rw [hop, radial_partialLogDeriv_connectionWeight_of_norm_lt hz hT']
    have hb : |1 / 10 - (z.re * Real.tanh z.re + z.im * Real.tanh z.im) / 2 - 1 / 10| ≤ ‖z‖ := by
      have a1 : |z.re * Real.tanh z.re| ≤ ‖z‖ := by
        rw [abs_mul]
        calc |z.re| * |Real.tanh z.re| ≤ ‖z‖ * 1 :=
              mul_le_mul (Complex.abs_re_le_norm z) (Real.abs_tanh_lt_one _).le (abs_nonneg _) (norm_nonneg _)
          _ = ‖z‖ := mul_one _
      have a2 : |z.im * Real.tanh z.im| ≤ ‖z‖ := by
        rw [abs_mul]
        calc |z.im| * |Real.tanh z.im| ≤ ‖z‖ * 1 :=
              mul_le_mul (Complex.abs_im_le_norm z) (Real.abs_tanh_lt_one _).le (abs_nonneg _) (norm_nonneg _)
          _ = ‖z‖ := mul_one _
      have : 1 / 10 - (z.re * Real.tanh z.re + z.im * Real.tanh z.im) / 2 - 1 / 10 =
          -((z.re * Real.tanh z.re + z.im * Real.tanh z.im) / 2) := by ring
      rw [this, abs_neg, abs_div, abs_two]
      have := abs_add_le (z.re * Real.tanh z.re) (z.im * Real.tanh z.im)
      linarith
    refine ContinuousLinearMap.opNorm_le_bound _ hε.le (fun w => ?_)
    rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hb.trans hlt.le) (norm_nonneg _)
  · have hz1 : 1 / 2 < ‖z‖ := by have : 1 < ‖z‖ := hz; linarith
    obtain ⟨d0, d1⟩ := partialLogDeriv_connectionWeight_of_half_lt_norm hz1
    constructor
    · ext1 w; rw [ContinuousLinearMap.comp_apply, pairedSlotProjection_covariantDerivCoeff_of_mem_outside hD s z hz w 0, d0]; rfl
    · ext1 w; rw [ContinuousLinearMap.comp_apply, pairedSlotProjection_covariantDerivCoeff_of_mem_outside hD s z hz w 1, d1]; rfl

instance instFactCovariantDerivExplicitForm
    [Fact ScaleFunctionsProperties] [Fact WeightClassProperties] [Fact ScaledDerivBoundedCalculus] [Fact WeightProperties] [Fact CoefficientsScaledBoundedEquivariant] [Fact FieldComponentProperties]
    [Fact TipParallelSectionProperties] [Fact SeedReferenceProperties] [Fact GradientTypeCoercive] : Fact CovariantDerivExplicitForm := ⟨covariantDeriv_form⟩
end MonopoleEquations
