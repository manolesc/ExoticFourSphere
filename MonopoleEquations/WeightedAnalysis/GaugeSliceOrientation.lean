import MonopoleEquations.WeightedAnalysis.MassComplexStructureCommutation
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Set
noncomputable section
namespace MonopoleEquations
namespace MassComplexStructureEquivariance
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

variable [Fact ScaleFunctionsProperties] [Fact WeightClassProperties] [Fact ScaledDerivBoundedCalculus] [Fact DeformationTargetSplitting] [Fact CoefficientsScaledBoundedEquivariant] [Fact HomotopyCoercivity] [Fact SymmetricModelIndexZero]
  [Fact SymbolComplexStructureProperties] [Fact MassTermProperties] [Fact FieldComponentProperties] [Fact TipParallelSectionProperties] [Fact ExistsStandardScale] [Fact StandardScaleOperatorBounds] [Fact StandardScaleElliptic]

theorem derivative_zero_eq_base {D : CouplingPath} (𝒮 : D.GaugeSliceSystem) (t : ℝ) : 𝒮.equationDeriv t 0 = 𝒮.equationLinear t := by
  simp [ScaledGaugeSliceSystem.equationDeriv]

theorem gaugeFixing_zero {D : CouplingPath} (𝒮 : D.GaugeSliceSystem) (t : ℝ) : 𝒮.gaugeFixing t 0 = 𝒮.gaugeFixingLinear t := by
  simp [ScaledGaugeSliceSystem.gaugeFixing]

set_option maxHeartbeats 1600000 in
theorem orientation_at_of_isConcreteRealization (D : CouplingPath) (hD : D.IsAdmissible) (𝒮 : D.GaugeSliceSystem) (hM : D.IsConcreteRealization 𝒮) (t : ℝ) : 𝒮.IsComplexOrientableAt t := by
  obtain ⟨sW, hsW⟩ := (Fact.out : ExistsStandardScale) DeformationTarget deformationNegationSymmetry
  obtain ⟨qY, qM, jY, jM, hqY, hqM, hjY, hjM, hG, hSp, hK⟩ := (Fact.out : DeformationTargetSplitting) D hD 𝒮 hM sW hsW
  obtain ⟨K0, -, -, hT, hK0, -⟩ := hK t 0
  have hK0' := hK0 rfl
  subst hK0'
  rw [derivative_zero_eq_base, gaugeFixing_zero] at hT
  set T := jY ∘ₗ 𝒮.equationLinear t + jM ∘ₗ 𝒮.gaugeFixingLinear t with hTdef
  have hTrep : WeightedPuncturedPlane.RepresentsFirstOrderOperator T symbol (D.modelCoefficient t) := fun u z hz => by
    rw [hT u z hz]; simp [firstOrderOperator]
  obtain ⟨hTs, hTp, hTk, -, -, -, -, -, -, hEq⟩ := (Fact.out : CoefficientsScaledBoundedEquivariant) D hD
  obtain ⟨-, -, -, -, -, h6, -, -, -, -, h11, h12, -⟩ := (Fact.out : SymbolComplexStructureProperties)
  obtain ⟨injX, -, -, ex1, bdd, -, -, -⟩ := (Fact.out : StandardScaleOperatorBounds) FieldSpace fieldNegationSymmetry 𝒮.configScale hM.configScale_isStandard DeformationTarget deformationNegationSymmetry sW hsW
  obtain ⟨-, -, ex0XX, -, bddXX, -, -, -⟩ := (Fact.out : StandardScaleOperatorBounds) FieldSpace fieldNegationSymmetry 𝒮.configScale hM.configScale_isStandard FieldSpace fieldNegationSymmetry 𝒮.configScale hM.configScale_isStandard
  obtain ⟨injW, -, ex0WW, -, bddWW, -, -, -⟩ := (Fact.out : StandardScaleOperatorBounds) DeformationTarget deformationNegationSymmetry sW hsW DeformationTarget deformationNegationSymmetry sW hsW
  obtain ⟨-, -, ex0, -, -, -, -, -⟩ := (Fact.out : StandardScaleOperatorBounds) FieldSpace fieldNegationSymmetry 𝒮.configScale hM.configScale_isStandard DeformationTarget deformationNegationSymmetry sW hsW
  obtain ⟨T₀, hT₀⟩ := ex1 symbol (D.symmetricModelPart t) (isScaledDerivBounded_of_family hTs t) (fun i => (h6 i).1) (fun z hz => (hEq t z hz).1)
  have tB : IsScaledDerivBounded 1 (fun z => slowWeight z • D.fiberDirectionPart t z) := by
    have := isScaledDerivBounded_slowWeight_smul (isScaledDerivBounded_of_family hTp t); rwa [zero_add] at this
  obtain ⟨B, hB⟩ := ex0 1 (fun z => slowWeight z • D.fiberDirectionPart t z) tB (fun z hz => by
    rw [slowWeight_neg, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, (hEq t z hz).2.1])
  have tK : IsScaledDerivBounded 0 (fun z => slowWeight z • D.remainderPart t z) := by
    have := isScaledDerivBounded_slowWeight_smul (isScaledDerivBounded_of_family hTk t); rwa [show (-1 : ℝ) + 1 = 0 by norm_num] at this
  have hKr := representsMultiplication_sub_sub D t T T₀ B hTrep hT₀ hB
  obtain ⟨J, hJ⟩ := ex0XX 0 (fun _ => fieldMassComplexStructure) (isScaledDerivBounded_const fieldMassComplexStructure) (fun z _ => h11)
  obtain ⟨J', hJ'⟩ := ex0WW 0 (fun _ => deformationMassComplexStructure) (isScaledDerivBounded_const deformationMassComplexStructure) (fun z _ => h12)
  have e : T₀ + B + (T - T₀ - B) = T := by abel
  refine ⟨rapidEquivariantSubmodule deformationNegationSymmetry, inferInstance, inferInstance, sW, qY, qM, jY, jM, T₀, B, T - T₀ - B, J, J', hG, hSp,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, apply_apply_eq_neg_of_fieldMassComplexStructure injX J hJ, apply_apply_eq_neg_of_deformationMassComplexStructure injW J' hJ', symmetricModelOperator_comm_massComplexStructure D hD t injW T₀ hT₀ J hJ J' hJ',
    fun g hg => ⟨configAction_comm_fieldMassComplexStructure 𝒮 hM injX J hJ g hg, splitAction_comm_deformationMassComplexStructure 𝒮 hM injW qY qM jY jM hqY hqM hjY hjM J' hJ' g hg, ?_⟩⟩
  · rw [e]
    exact LinearMap.ext fun u => by
      simp only [hTdef, LinearMap.comp_apply, LinearMap.add_apply, map_add, hSp.proj_left_incl_left, hSp.proj_left_incl_right, add_zero]
  · rw [e]
    exact LinearMap.ext fun u => by
      simp only [hTdef, LinearMap.comp_apply, LinearMap.add_apply, map_add, hSp.proj_right_incl_left, hSp.proj_right_incl_right, zero_add]
  · exact fun k => bdd _ _ 0 hKr (by rw [Nat.cast_zero]; exact tK) k
  · exact fun k => bdd B _ 1 hB (by rw [Nat.cast_one]; exact tB) k
  · exact fun s _ => hasEllipticRegularity_of_representsFirstOrderOperator D hD 𝒮.configScale sW hM.configScale_isStandard hsW t s _ (representsFirstOrderOperator_add_smul D t T₀ B hT₀ hB s)
  · exact (Fact.out : SymmetricModelIndexZero) D hD 𝒮.configScale sW hM.configScale_isStandard hsW t T₀ hT₀
  · exact fun k => bddXX J _ 0 hJ (by rw [Nat.cast_zero]; exact isScaledDerivBounded_const fieldMassComplexStructure) k
  · exact fun k => bddWW J' _ 0 hJ' (by rw [Nat.cast_zero]; exact isScaledDerivBounded_const deformationMassComplexStructure) k
  · exact fun k => bdd _ _ 0 (representsMultiplication_actionCommutator 𝒮 hM t qY qM jY jM hqY hqM hjY hjM B hB g)
      (by rw [Nat.cast_zero]; exact isScaledDerivBounded_slowWeight_smul_actionCommutator D hD t g) k

end MassComplexStructureEquivariance

open MassComplexStructureEquivariance in
theorem gaugeSliceSystem_orientable [Fact ScaleFunctionsProperties] [Fact WeightClassProperties] [Fact ScaledDerivBoundedCalculus] [Fact DeformationTargetSplitting] [Fact CoefficientsScaledBoundedEquivariant] [Fact HomotopyCoercivity]
    [Fact SymmetricModelIndexZero] [Fact SymbolComplexStructureProperties] [Fact MassTermProperties] [Fact FieldComponentProperties] [Fact TipParallelSectionProperties] [Fact ExistsStandardScale] [Fact StandardScaleOperatorBounds]
    [Fact StandardScaleElliptic] : IsOrientedEverywhere :=
  fun D hD 𝒮 hM t => orientation_at_of_isConcreteRealization D hD 𝒮 hM t

instance instFactRealizationOrientation
    [Fact ScaleFunctionsProperties] [Fact WeightClassProperties] [Fact ScaledDerivBoundedCalculus] [Fact DeformationTargetSplitting] [Fact CoefficientsScaledBoundedEquivariant] [Fact HomotopyCoercivity]
    [Fact SymmetricModelIndexZero] [Fact SymbolComplexStructureProperties] [Fact MassTermProperties] [Fact FieldComponentProperties] [Fact TipParallelSectionProperties] [Fact ExistsStandardScale] [Fact StandardScaleOperatorBounds]
    [Fact StandardScaleElliptic] : Fact IsOrientedEverywhere := ⟨gaugeSliceSystem_orientable⟩

end MonopoleEquations
