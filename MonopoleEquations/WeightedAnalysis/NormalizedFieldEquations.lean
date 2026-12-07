import MonopoleEquations.WeightedAnalysis.FieldEquationVanishing
import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath
namespace FieldEquationSmoothness

theorem slowWeight_le_four [Fact InterpolatedMetricFamilyProperties] {z : ℂ} (h1 : 1 / 4 ≤ ‖z‖) (h2 : ‖z‖ ≤ 1) : slowWeight z ≤ 4 := by
  have hz : 0 < ‖z‖ := by linarith
  have c0 : 0 ≤ diskCutoff z := ((Fact.out : InterpolatedMetricFamilyProperties).2.1 z).1
  have c1 : diskCutoff z ≤ 1 := ((Fact.out : InterpolatedMetricFamilyProperties).2.1 z).2.1
  have hs : √(1 + ‖z‖ ^ 2) ≤ 2 := (Real.sqrt_le_left (by norm_num)).2 (by nlinarith)
  have hl0 : Real.log ‖z‖ ≤ 0 := Real.log_nonpos hz.le h2
  have hl1 : -Real.log ‖z‖ ≤ 2 := by
    rw [← Real.log_inv]
    have h4 : ‖z‖⁻¹ ≤ 4 := by rw [inv_le_comm₀ hz (by norm_num)]; linarith
    have he : (4 : ℝ) ≤ Real.exp 2 := by
      have := Real.add_one_le_exp 1
      have e2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [e2]; nlinarith
    rw [Real.log_le_iff_le_exp (inv_pos.mpr hz)]; linarith
  have : -(diskCutoff z * Real.log ‖z‖) ≤ -Real.log ‖z‖ := by nlinarith
  unfold slowWeight; linarith

theorem norm_lt_or_one_lt_norm_of_four_lt_slowWeight [Fact InterpolatedMetricFamilyProperties] {z : ℂ} (h : 4 < slowWeight z) : ‖z‖ < 1 / 4 ∨ 1 < ‖z‖ := by
  by_contra hc; push Not at hc
  linarith [slowWeight_le_four hc.1 hc.2]

section
variable [Fact InterpolatedMetricFamilyProperties] [Fact SeedReferenceProperties] [Fact WeightProperties] [Fact FieldEquationsCoordFormulas] [Fact ConformalCoordChangeCovariance] [Fact FrameChangeActionProperties] {D : CouplingPath} (hD : D.IsAdmissible)
include hD

theorem fieldEquations_eq_negationSymmetry_neg (s : ℝ) {z : ℂ} (hz : z ∈ originComplement) :
    fieldEquations D.couplings (D.warpedMetricAt s) (D.referenceConfigurationAt s) z = equationNegationSymmetry (fieldEquations D.couplings (D.warpedMetricAt s) (D.referenceConfigurationAt s) (-z)) := by
  obtain ⟨-, -, -, -, -, -, hzK, -, hnG, -⟩ := (Fact.out : FrameChangeActionProperties)
  have h6 := (Fact.out : InterpolatedMetricFamilyProperties).2.2.2.2.2.1 _ (path_tauAt_mem_Icc hD s)
  have hC := (Fact.out : ConformalCoordChangeCovariance) originComplement (D.warpedMetricAt s) originComplement (D.warpedMetricAt s) (fun z => -z) (fun _ => -Real.pi) h6.2.2.2.1 imaginaryUnitGauge hnG
    (D.referenceConfigurationAt s) (contDiffOn_referenceConfigurationAt hD s)
  have h1 := ((hC.2 z hz).2.2.1 D.firstCoupling D.secondCoupling).1
  have hloc := (Fact.out : SeedReferenceProperties).2.2.2.2.2.2 (D.warpedMetricAt s) (D.warpedMetricAt s)
    (fieldPullback (fun z => -z) (fun _ => rotationLift (-Real.pi) imaginaryUnitGauge) (D.referenceConfigurationAt s)) (D.referenceConfigurationAt s) z ?_
  · rw [show equationNegationSymmetry = equationSymmetryAction negationLift from rfl, hzK]
    exact (hloc.1 D.couplings).1.symm.trans h1
  · filter_upwards [isOpen_puncturedPlane.mem_nhds hz] with x hx
    refine ⟨rfl, rfl, rfl, ?_⟩
    show fieldSymmetryAction (rotationLift (-Real.pi) imaginaryUnitGauge) (D.referenceConfigurationAt s (-x)) = D.referenceConfigurationAt s x
    rw [← hzK]
    exact (((Fact.out : SeedReferenceProperties).2.2.2.2.2.1 _ (path_tauAt_mem_Icc hD s) (D.path.exponentsAt s)).2.2 x hx).1.symm

theorem equationNormalization_fieldEquations_eq_negationSymmetry_neg [Fact FieldComponentProperties] (s : ℝ) {z : ℂ} (hz : z ∈ originComplement) :
    D.equationNormalization s z (fieldEquations D.couplings (D.warpedMetricAt s) (D.referenceConfigurationAt s) z) = equationNegationSymmetry (D.equationNormalization s (-z) (fieldEquations D.couplings (D.warpedMetricAt s) (D.referenceConfigurationAt s) (-z))) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h20, -, -, -, -, -, h26, -⟩ :=
    (Fact.out : FieldComponentProperties)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hev⟩ :=
    (Fact.out : WeightProperties).2.2.2.2.2.2 D hD
  have e2 : D.equationNormalization s (-z) = D.equationNormalization s z := by
    have := hev s z
    unfold ModelDeformationComplex.CouplingPath.equationNormalization
    rw [this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2.1]
  rw [e2, fieldEquations_eq_negationSymmetry_neg hD s hz]
  unfold ModelDeformationComplex.CouplingPath.equationNormalization
  simp only [ContinuousLinearMap.comp_apply]
  rw [← ContinuousLinearMap.comp_apply (equationCouplingScale D.invSqrtTwiceCoupling) equationNegationSymmetry, (h26 D.invSqrtTwiceCoupling).2.1, ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.comp_apply (equationDiagonal _ _ _) equationNegationSymmetry, (h20 _ _ _).2.1, ContinuousLinearMap.comp_apply]

end
end FieldEquationSmoothness

open FieldEquationSmoothness in
theorem normalizedFieldEquations_bounded_symm_zero_off_annulus [Fact ScaledDerivBoundedCalculus] [Fact WeightProperties] [Fact FieldComponentProperties] [Fact SeedReferenceProperties] [Fact InterpolatedMetricFamilyProperties] [Fact FieldEquationsCoordFormulas]
    [Fact ConformalCoordChangeCovariance] [Fact FrameChangeActionProperties] (D : ModelDeformationComplex.CouplingPath) (hD : D.IsAdmissible) :
    (∀ p, WeightedPuncturedPlane.IsScaledDerivBoundedFamily p fun s z => D.equationNormalization s z (PlanarFieldEquations.fieldEquations D.couplings (D.warpedMetricAt s) (D.referenceConfigurationAt s) z)) ∧
    ∀ s, ∀ z ∈ WeightedPuncturedPlane.originComplement, D.equationNormalization s z (PlanarFieldEquations.fieldEquations D.couplings (D.warpedMetricAt s) (D.referenceConfigurationAt s) z) =
      ModelDeformationComplex.equationNegationSymmetry (D.equationNormalization s (-z) (PlanarFieldEquations.fieldEquations D.couplings (D.warpedMetricAt s) (D.referenceConfigurationAt s) (-z))) ∧
      (‖z‖ < 1 / 2 ∨ 1 < ‖z‖ → PlanarFieldEquations.fieldEquations D.couplings (D.warpedMetricAt s) (D.referenceConfigurationAt s) z = 0) := by
  refine ⟨fun p => ?_, fun s z hz => ⟨equationNormalization_fieldEquations_eq_negationSymmetry_neg hD s hz, fun h => h.elim (fieldEquations_eq_zero_of_norm_lt_half hD s hz) (fieldEquations_eq_zero_of_one_lt_norm hD s)⟩⟩
  have hjs : JointlySmooth (fun s z => D.equationNormalization s z (fieldEquations D.couplings (D.warpedMetricAt s) (D.referenceConfigurationAt s) z)) :=
    jointlySmooth_equationNormalization_apply (E := fun s z => fieldEquations D.couplings (D.warpedMetricAt s) (D.referenceConfigurationAt s) z) hD (jointlySmooth_fieldEquations hD)
  have hv : ∀ s, ∀ z ∈ originComplement, (4 : ℝ) < slowWeight z → D.equationNormalization s z (fieldEquations D.couplings (D.warpedMetricAt s) (D.referenceConfigurationAt s) z) = 0 := by
    intro s z hz hR
    rcases norm_lt_or_one_lt_norm_of_four_lt_slowWeight hR with h | h
    · rw [fieldEquations_eq_zero_of_norm_lt_half hD s hz (by linarith), map_zero]
    · rw [fieldEquations_eq_zero_of_one_lt_norm hD s h, map_zero]
  have hT := ((Fact.out : ScaledDerivBoundedCalculus) EquationSpace EquationSpace EquationSpace).2.2.2.2.2.2.2.2.2.2.2.2.2
  exact hT (fun s z => D.equationNormalization s z (fieldEquations D.couplings (D.warpedMetricAt s) (D.referenceConfigurationAt s) z)) 4 p hjs hv

end MonopoleEquations
