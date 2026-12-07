import MonopoleEquations.WeightedAnalysis.QuaternionicUnitActions
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations.DeformationCoefficientAlgebra
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem gaugeAction_bracket_diagonalBasisSum_basePointSpinor (h : BasePointStabilizerIsLine) (u : GaugeAlgebra) :
    infinitesimalRepresentation (InfinitesimalGaugeAlgebra.bracket diagonalBasisSum u) basePointSpinor = infinitesimalRepresentation diagonalBasisSum (infinitesimalRepresentation u basePointSpinor) + imaginaryUnitAction 0 (infinitesimalRepresentation u basePointSpinor) := by
  rw [gaugeAction_bracket, gaugeAction_diagonalBasisSum_basePointSpinor h, map_neg, gaugeAction_imaginaryUnitAction_comm, sub_neg_eq_add]

theorem inner_coeffFirstAxis_massTerm_eq_zero (h : BasePointStabilizerIsLine) (hF : FieldComponentProperties) (D : CouplingPath) (v : FieldSpace) : ⟪coeffFirstAxis v, D.massTerm v⟫ = 0 := by
  rw [inner_massTerm hF, deformationEquationProj_coeffFirstAxis_snd, real_inner_smul_left, inner_neg_left, inner_imaginaryUnitAction_gaugeAction_symm 0 diagonalBasisSum v.snd]
  simp only [Fin.sum_univ_three, Fin.sum_univ_four, bifundamentalDoubletFirstRep_symbol_zero, bifundamentalDoubletFirstRep_symbol_one, bifundamentalDoubletFirstRep_symbol_two, bifundamentalDoubletFirstRep_symbol_three, deformationGaugeProj_coeffFirstAxis, deformationEquationProj_coeffFirstAxis_fst_zero, deformationEquationProj_coeffFirstAxis_fst_one, deformationEquationProj_coeffFirstAxis_fst_two,
    map_add, map_sub, map_neg, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.neg_apply, ContinuousLinearMap.smul_apply, InfinitesimalGaugeAlgebra.couplingScale_bracket, gaugeAction_bracket_diagonalBasisSum_basePointSpinor h, gaugeAction_imaginaryUnitAction_comm,
    imaginaryUnitAction_zero_zero, imaginaryUnitAction_one_one, imaginaryUnitAction_two_two, imaginaryUnitAction_zero_one, imaginaryUnitAction_one_zero, imaginaryUnitAction_zero_two, imaginaryUnitAction_two_zero, imaginaryUnitAction_one_two, imaginaryUnitAction_two_one, inner_add_left, inner_sub_left, inner_neg_left,
    real_inner_smul_left, neg_neg]
  ring

theorem inner_coeffThirdAxis_massTerm_eq_zero (h : BasePointStabilizerIsLine) (hF : FieldComponentProperties) (D : CouplingPath) (v : FieldSpace) : ⟪coeffThirdAxis v, D.massTerm v⟫ = 0 := by
  rw [inner_massTerm hF, deformationEquationProj_coeffThirdAxis_snd, real_inner_smul_left, inner_neg_left, inner_imaginaryUnitAction_gaugeAction_symm 2 diagonalBasisSum v.snd]
  simp only [Fin.sum_univ_three, Fin.sum_univ_four, bifundamentalDoubletFirstRep_symbol_zero, bifundamentalDoubletFirstRep_symbol_one, bifundamentalDoubletFirstRep_symbol_two, bifundamentalDoubletFirstRep_symbol_three, deformationGaugeProj_coeffThirdAxis, deformationEquationProj_coeffThirdAxis_fst_zero, deformationEquationProj_coeffThirdAxis_fst_one, deformationEquationProj_coeffThirdAxis_fst_two,
    map_add, map_sub, map_neg, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.neg_apply, ContinuousLinearMap.smul_apply, InfinitesimalGaugeAlgebra.couplingScale_bracket, gaugeAction_bracket_diagonalBasisSum_basePointSpinor h, gaugeAction_imaginaryUnitAction_comm,
    imaginaryUnitAction_zero_zero, imaginaryUnitAction_one_one, imaginaryUnitAction_two_two, imaginaryUnitAction_zero_one, imaginaryUnitAction_one_zero, imaginaryUnitAction_zero_two, imaginaryUnitAction_two_zero, imaginaryUnitAction_one_two, imaginaryUnitAction_two_one, inner_add_left, inner_sub_left, inner_neg_left,
    real_inner_smul_left, neg_neg]
  ring

theorem quaternionicSymbolAdjoint_fst_zero (x : DeformationTarget) : (quaternionicSymbolAdjoint x).fst 0 = -(deformationEquationProj x).fst 0 := rfl
theorem quaternionicSymbolAdjoint_fst_one (x : DeformationTarget) : (quaternionicSymbolAdjoint x).fst 1 = -deformationGaugeProj x := rfl
theorem quaternionicSymbolAdjoint_fst_two (x : DeformationTarget) : (quaternionicSymbolAdjoint x).fst 2 = (deformationEquationProj x).fst 2 := rfl
theorem quaternionicSymbolAdjoint_fst_three (x : DeformationTarget) : (quaternionicSymbolAdjoint x).fst 3 = -(deformationEquationProj x).fst 1 := rfl
theorem quaternionicSymbolAdjoint_snd (x : DeformationTarget) : (quaternionicSymbolAdjoint x).snd = imaginaryUnitAction 0 (deformationEquationProj x).snd := rfl

theorem inner_quaternionicSymbolAdjoint_coeffFirstAxis_eq_neg (hF : FieldComponentProperties) (v w : FieldSpace) : ⟪quaternionicSymbolAdjoint (coeffFirstAxis v), w⟫ = -⟪v, quaternionicSymbolAdjoint (coeffFirstAxis w)⟫ := by
  rw [hF.2.2.1, hF.2.2.1]
  simp only [Fin.sum_univ_four, quaternionicSymbolAdjoint_fst_zero, quaternionicSymbolAdjoint_fst_one, quaternionicSymbolAdjoint_fst_two, quaternionicSymbolAdjoint_fst_three, quaternionicSymbolAdjoint_snd, deformationGaugeProj_coeffFirstAxis, deformationEquationProj_coeffFirstAxis_fst_zero, deformationEquationProj_coeffFirstAxis_fst_one, deformationEquationProj_coeffFirstAxis_fst_two, deformationEquationProj_coeffFirstAxis_snd,
    map_add, map_sub, map_neg, map_smul, imaginaryUnitAction_zero_zero, inner_add_left, inner_sub_left, inner_neg_left,
    real_inner_smul_left, inner_add_right, inner_sub_right, inner_neg_right, real_inner_smul_right,
    InfinitesimalGaugeAlgebra.inner_bracket_eq_neg_inner_bracket, inner_imaginaryUnitAction_left_eq_neg, inner_gaugeAction_left_eq_neg, gaugeAction_imaginaryUnitAction_comm, neg_neg]
  ring

theorem inner_quaternionicSymbolAdjoint_coeffThirdAxis_symm (hF : FieldComponentProperties) (v w : FieldSpace) : ⟪quaternionicSymbolAdjoint (coeffThirdAxis v), w⟫ = ⟪v, quaternionicSymbolAdjoint (coeffThirdAxis w)⟫ := by
  rw [hF.2.2.1, hF.2.2.1]
  simp only [Fin.sum_univ_four, quaternionicSymbolAdjoint_fst_zero, quaternionicSymbolAdjoint_fst_one, quaternionicSymbolAdjoint_fst_two, quaternionicSymbolAdjoint_fst_three, quaternionicSymbolAdjoint_snd, deformationGaugeProj_coeffThirdAxis, deformationEquationProj_coeffThirdAxis_fst_zero, deformationEquationProj_coeffThirdAxis_fst_one, deformationEquationProj_coeffThirdAxis_fst_two, deformationEquationProj_coeffThirdAxis_snd,
    map_add, map_sub, map_neg, map_smul, imaginaryUnitAction_zero_two, inner_add_left, inner_sub_left, inner_neg_left,
    real_inner_smul_left, inner_add_right, inner_sub_right, inner_neg_right, real_inner_smul_right,
    InfinitesimalGaugeAlgebra.inner_bracket_eq_neg_inner_bracket, inner_imaginaryUnitAction_left_eq_neg, inner_gaugeAction_left_eq_neg, gaugeAction_imaginaryUnitAction_comm, neg_neg]
  ring

end MonopoleEquations.DeformationCoefficientAlgebra
