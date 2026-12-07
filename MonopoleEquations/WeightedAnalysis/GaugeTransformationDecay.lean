import MonopoleEquations.WeightedAnalysis.GaugeTransformationBoundNearOrigin
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace GaugeTransformationDecay
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem coshWeight_pos (z : ℂ) : 0 < coshWeight z := mul_pos (Real.cosh_pos _) (Real.cosh_pos _)
theorem continuous_coshWeight : Continuous coshWeight := by unfold coshWeight; fun_prop

theorem weightedL2BoundAwayFromOrigin_clm_comp {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (L : A →L[ℝ] B) {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f originComplement) {d C : ℝ} {j : ℕ} (h : WeightedL2BoundAwayFromOrigin d j C f) :
    WeightedL2BoundAwayFromOrigin d j (‖L‖ ^ 2 * C) (fun z => L (f z)) := by
  set S : Set ℂ := {z | 1 / 2 ≤ ‖z‖}
  have hS : MeasurableSet S := measurableSet_le measurable_const measurable_norm
  have hSO : S ⊆ originComplement := fun z hz => by
    have : z ≠ 0 := fun h0 => by simp [S, h0] at hz; linarith
    exact this
  have hLf : ContDiffOn ℝ ∞ (fun z => L (f z)) originComplement := L.contDiff.comp_contDiffOn hf
  have hbd : ∀ z ∈ S, iteratedFDerivNorm j (fun z => L (f z)) z ≤ ‖L‖ * iteratedFDerivNorm j f z := fun z hz =>
    L.norm_iteratedFDeriv_comp_left (hf.contDiffAt (isOpen_puncturedPlane.mem_nhds (hSO hz))) (by exact_mod_cast le_top)
  have hcontD : ContinuousOn (fun z => iteratedFDerivNorm j (fun z => L (f z)) z) S := fun z hz =>
    ((hLf.contDiffAt (isOpen_puncturedPlane.mem_nhds (hSO hz))).continuousAt_iteratedFDeriv
      (by exact_mod_cast le_top)).norm.continuousWithinAt
  have hcont : ContinuousOn (fun z => coshWeight z * Real.exp (d * ‖z‖) * iteratedFDerivNorm j (fun z => L (f z)) z ^ 2) S :=
    ((continuous_coshWeight.mul (Real.continuous_exp.comp (continuous_const.mul continuous_norm))).continuousOn).mul
      (hcontD.pow 2)
  have hpt : ∀ z ∈ S, coshWeight z * Real.exp (d * ‖z‖) * iteratedFDerivNorm j (fun z => L (f z)) z ^ 2 ≤
      ‖L‖ ^ 2 * (coshWeight z * Real.exp (d * ‖z‖) * iteratedFDerivNorm j f z ^ 2) := fun z hz => by
    have h0 : 0 ≤ coshWeight z * Real.exp (d * ‖z‖) := (mul_pos (coshWeight_pos z) (Real.exp_pos _)).le
    have h1 : iteratedFDerivNorm j (fun z => L (f z)) z ^ 2 ≤ (‖L‖ * iteratedFDerivNorm j f z) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hbd z hz) 2
    calc coshWeight z * Real.exp (d * ‖z‖) * iteratedFDerivNorm j (fun z => L (f z)) z ^ 2
        ≤ coshWeight z * Real.exp (d * ‖z‖) * (‖L‖ * iteratedFDerivNorm j f z) ^ 2 := mul_le_mul_of_nonneg_left h1 h0
      _ = _ := by ring
  have hint : IntegrableOn (fun z => coshWeight z * Real.exp (d * ‖z‖) * iteratedFDerivNorm j (fun z => L (f z)) z ^ 2) S :=
    Integrable.mono' (h.1.const_mul (‖L‖ ^ 2)) (hcont.aestronglyMeasurable hS)
      ((ae_restrict_iff' hS).2 (Filter.Eventually.of_forall fun z hz => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by have := coshWeight_pos z; positivity)]; exact hpt z hz))
  refine ⟨hint, ?_⟩
  calc ∫ z in S, coshWeight z * Real.exp (d * ‖z‖) * iteratedFDerivNorm j (fun z => L (f z)) z ^ 2
      ≤ ∫ z in S, ‖L‖ ^ 2 * (coshWeight z * Real.exp (d * ‖z‖) * iteratedFDerivNorm j f z ^ 2) :=
        setIntegral_mono_on hint (h.1.const_mul _) hS hpt
    _ = ‖L‖ ^ 2 * ∫ z in S, coshWeight z * Real.exp (d * ‖z‖) * iteratedFDerivNorm j f z ^ 2 := integral_const_mul _ _
    _ ≤ ‖L‖ ^ 2 * C := mul_le_mul_of_nonneg_left h.2 (sq_nonneg _)

theorem isRapidlyDecaying_weighted_fibreAlgebraFunction_sub_one [Fact TipParallelSectionProperties] [Fact ScaleFunctionsProperties] [Fact WeightProperties] [Fact ScaledDerivBoundedCalculus] [Fact WeightClassProperties] {D : CouplingPath} (hD : D.IsAdmissible)
    (g : D.FibreAlgebraSectionSpace) (hc : scalarPart g = 1) : IsRapidlyDecaying (fun x => √(coshWeight x) • (1 - diskCutoff (2 * x)) • (fibreAlgebraFunction g x - fibreOne)) := by
  intro p
  have TC := (Fact.out : ScaledDerivBoundedCalculus) ModelFibreAlgebra ModelFibreAlgebra ModelFibreAlgebra
  have hFT := (((Fact.out : TipParallelSectionProperties) D hD).2.2.2.2.2.1 g).1
  have hW : IsWeight coshWeight := (Fact.out : WeightProperties).2.1
  have hsq : ContDiffOn ℝ ∞ (fun x => √(coshWeight x)) originComplement :=
    ((Fact.out : WeightClassProperties).2.2.1 coshWeight (1 / 2) hW).contDiffOn.congr (fun x _ => Real.sqrt_eq_rpow _)
  have hchi2 : ContDiff ℝ ∞ (fun x : ℂ => diskCutoff (2 * x)) :=
    (Fact.out : ScaleFunctionsProperties).1.comp (contDiff_const.mul contDiff_id)
  have hsm : ContDiffOn ℝ ∞ (fun x => √(coshWeight x) • (1 - diskCutoff (2 * x)) • (fibreAlgebraFunction g x - fibreOne)) originComplement :=
    hsq.smul ((contDiffOn_const.sub hchi2.contDiffOn).smul (hFT.contDiffOn.sub contDiffOn_const))
  have hl : IsWeight (fun z => doubledLengthScale z ^ (1 / 10 : ℝ)) := (Fact.out : WeightClassProperties).2.2.1 doubledLengthScale (1 / 10) (Fact.out : WeightProperties).1
  have hl0 : IsScaledDerivBounded 0 (fun z => doubledLengthScale z ^ (1 / 10 : ℝ)) :=
    (Fact.out : WeightClassProperties).2.2.2.2.1 _ 0 1 hl (fun z _ => by
      rw [Real.rpow_zero, mul_one]
      obtain ⟨-, -, -, h0, h1, -⟩ := (Fact.out : WeightProperties).2.2.2.2.2.1 z
      exact Real.rpow_le_one h0.le h1 (by norm_num))
  have hg : IsScaledDerivBounded p (fun z => doubledLengthScale z ^ (1 / 10 : ℝ) • g.2.1 z) := by simpa using isScaledDerivBounded_smul hl0 (g.2.2.1 p)
  refine TC.2.2.2.2.2.2.2.2.2.1 _ p {z | 1 < ‖z‖} {z | ‖z‖ < 1 / 4} _ _ hsm
    (isOpen_lt continuous_const continuous_norm) (isOpen_lt continuous_norm continuous_const)
    ⟨5, fun z _ hr => ?_⟩ (fun z hz => ?_) (fun z hz => ?_) hg (IsScaledDerivBounded.zero p)
  · by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hn
    linarith [slowWeight_le_five z hn.2 hn.1]
  · have hz' : 1 < ‖z‖ := hz
    have hc1 : diskCutoff z = 0 := ((Fact.out : ScaleFunctionsProperties).2.1 z).2.2.2 hz'.le
    have hc2 : diskCutoff (2 * z) = 0 := ((Fact.out : ScaleFunctionsProperties).2.1 (2 * z)).2.2.2 (by
      rw [norm_mul, Complex.norm_two]; linarith)
    have hsW : √(coshWeight z) ≠ 0 := (Real.sqrt_pos.2 (coshWeight_pos z)).ne'
    show √(coshWeight z) • (1 - diskCutoff (2 * z)) • (fibreAlgebraFunction g z - fibreOne) = doubledLengthScale z ^ (1 / 10 : ℝ) • g.2.1 z
    rw [hc2, sub_zero, one_smul, fibreAlgebraFunction, hc, hc1, one_smul, zero_smul, add_zero, add_sub_cancel_left, smul_smul]
    congr 1
    unfold connectionWeight
    field_simp
  · have hz' : ‖z‖ < 1 / 4 := hz
    have hc2 : diskCutoff (2 * z) = 1 := ((Fact.out : ScaleFunctionsProperties).2.1 (2 * z)).2.2.1 (by
      rw [norm_mul, Complex.norm_two]; linarith)
    show √(coshWeight z) • (1 - diskCutoff (2 * z)) • (fibreAlgebraFunction g z - fibreOne) = 0
    rw [hc2, sub_self, zero_smul, smul_zero]

theorem exists_weightedL2BoundAwayFromOrigin_gaugeTransformation_sub_one [Fact TipParallelSectionProperties] [Fact ScaleFunctionsProperties] [Fact WeightProperties] [Fact ScaledDerivBoundedCalculus] [Fact WeightClassProperties] [Fact ScaledJetCharacterization] {D : CouplingPath}
    (hD : D.IsAdmissible) (g : D.FibreAlgebraSectionSpace) (hc : scalarPart g = 1) (j : ℕ) : ∃ C, WeightedL2BoundAwayFromOrigin 0 j C (fun z => gaugeTransformation g z - 1) := by
  have hFT := (((Fact.out : TipParallelSectionProperties) D hD).2.2.2.2.2.1 g).1
  have hsm : ContDiffOn ℝ ∞ (fun z => fibreAlgebraFunction g z - fibreOne) originComplement := hFT.contDiffOn.sub contDiffOn_const
  obtain ⟨C, hC⟩ := ((Fact.out : ScaledJetCharacterization) ModelFibreAlgebra j).2.1 (fun z => fibreAlgebraFunction g z - fibreOne) (isRapidlyDecaying_weighted_fibreAlgebraFunction_sub_one hD g hc) hsm
  have e : (fun z => gaugeTransformation g z - 1) = fun z => toAmbientAlgebraCLM (fibreAlgebraFunction g z - fibreOne) := funext fun z => by
    rw [map_sub, toAmbientAlgebraCLM_apply, toAmbientAlgebraCLM_apply, gaugePart_fibreOne]; rfl
  rw [e]
  exact ⟨_, weightedL2BoundAwayFromOrigin_clm_comp toAmbientAlgebraCLM hsm hC⟩

theorem gaugeTransformation_mul_imaginaryUnitGauge [Fact TipParallelSectionProperties] [Fact FieldComponentProperties] {D : CouplingPath} (hD : D.IsAdmissible) (g : D.FibreAlgebraSectionSpace) :
    ∀ z ∈ originComplement, gaugeTransformation g z * imaginaryUnitGauge = imaginaryUnitGauge * gaugeTransformation g (-z) := by
  intro z hz
  have h1 := (((Fact.out : TipParallelSectionProperties) D hD).2.2.2.2.2.1 g).2.1 z hz
  have h2 := ((Fact.out : FieldComponentProperties).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (fibreAlgebraFunction g (-z))).1
  show (fibreAlgebraFunction g z).gaugePart * imaginaryUnitGauge = imaginaryUnitGauge * (fibreAlgebraFunction g (-z)).gaugePart
  rw [h1, h2, mul_assoc, Unitary.star_mul_self_of_mem imaginaryUnitGauge_mem_unitary, mul_one]

end GaugeTransformationDecay

open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath GaugeTransformationDecay in
theorem gaugeGroupWeighted_of_properties [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] [Fact WeightClassProperties] [Fact ScaledDerivBoundedCalculus] [Fact WeightProperties] [Fact ScaledJetCharacterization]
    [Fact TipParallelSectionProperties] [Fact FieldComponentProperties] : GaugeGroupWeighted := by
  intro D hD 𝒮 h𝒮 s g hg
  have hG := (h𝒮.mem_gaugeGroup_iff g).1 hg
  have hc : scalarPart g = 1 := hG.1
  refine ⟨⟨(isScaledDerivBounded_gaugeTransformation hD g).contDiffOn, gaugeTransformation_mul_imaginaryUnitGauge hD g, fun j => ?_, fun j => exists_weightedL2BoundAwayFromOrigin_gaugeTransformation_sub_one hD g hc j⟩,
    fun z hz => (hG.2 z hz).1⟩
  obtain ⟨C1, h1⟩ := exists_boundNearOrigin_scaledCovariantDeriv_gaugeTransformation hD g hc s j
  obtain ⟨C2, h2⟩ := exists_boundNearOrigin_gaugeTransformation hD g j
  exact ⟨max C1 C2, scaledDerivBoundNearOrigin_mono h1 (le_max_left _ _), scaledDerivBoundNearOrigin_mono h2 (le_max_right _ _)⟩

instance instFactGaugeGroupWeighted
    [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] [Fact WeightClassProperties] [Fact ScaledDerivBoundedCalculus] [Fact WeightProperties] [Fact ScaledJetCharacterization]
    [Fact TipParallelSectionProperties] [Fact FieldComponentProperties] : Fact GaugeGroupWeighted := ⟨gaugeGroupWeighted_of_properties⟩
end MonopoleEquations
