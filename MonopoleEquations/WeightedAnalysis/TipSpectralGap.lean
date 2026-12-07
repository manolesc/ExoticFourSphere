import MonopoleEquations.WeightedAnalysis.FieldNegationSymmetryFixedVectors
open scoped Quaternion RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath ExponentialProductFixedVectors

theorem tipWeightNotExponent [Fact FieldComponentProperties] [Fact SymbolComplexStructureProperties] : TipWeightNotExponent := by
  intro D hD s e he
  obtain ⟨hmk, hmk2, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hσ, -, hactP, hdg, -⟩ := (Fact.out : FieldComponentProperties)
  obtain ⟨-, -, -, -, -, -, hJadj, hJsq, -, -, -, -, -, hdgJ, hrep, -⟩ := (Fact.out : SymbolComplexStructureProperties)
  refine ⟨hJadj, hJsq, ?_, ?_, ?_⟩
  · intro v w
    simp only [ModelDeformationComplex.CouplingPath.cylinderModel, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, inner_add_left,
      inner_add_right]
    rw [(hdg (e - 1) (-(1 / 10)) (-(1 / 2))).2.2.1 v w, hJadj, (hrep (torusVector (D.path.exponentsAt s))).1]
    congr 1
    have hc := congrArg (fun T : FieldSpace →L[ℝ] FieldSpace => T w) (hrep (torusVector (D.path.exponentsAt s))).2.2.1
    simp only [ContinuousLinearMap.comp_apply] at hc
    rw [ContinuousLinearMap.neg_apply, ContinuousLinearMap.neg_apply, map_neg, neg_neg, hc]
  · rw [ModelDeformationComplex.CouplingPath.cylinderModel, ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp,
      (hdgJ (e - 1) (-(1 / 10)) (-(1 / 2))).2.1, ContinuousLinearMap.comp_assoc,
      (hrep (torusVector (D.path.exponentsAt s))).2.2.1]
  · exact fun v hv => eq_zero_of_fieldNegationSymmetry_exp_cylinderModel_eq hmk hmk2 hσ hactP D s e he (hD.path_isAdmissible.admissibleAt s) v hv

instance instFactTipSpectralGap [Fact FieldComponentProperties] [Fact SymbolComplexStructureProperties] : Fact TipWeightNotExponent := ⟨tipWeightNotExponent⟩

end MonopoleEquations
