import MonopoleEquations.ConnectionsAndCurvature.ConformalCurvatureFormula
noncomputable section
namespace MonopoleEquations
namespace ConformalCurvature

theorem conformalCurvatureIdentityAt_two : ConformalCurvatureIdentityAt 2 := by
  intro φ p D w dω1 dω2 j k l
  simp only [conformalCurvatureExpansion, conformalCurvatureFormula, conformalConnectionCoeff, conformalStructureCoeff, structureCoeff, covariantSecondDerivCoord, skewLastPair, Fin.sum_univ_four]
  fin_cases j <;> fin_cases k <;> fin_cases l <;> simp <;> ring1

theorem conformalCurvatureIdentityAt_three : ConformalCurvatureIdentityAt 3 := by
  intro φ p D w dω1 dω2 j k l
  simp only [conformalCurvatureExpansion, conformalCurvatureFormula, conformalConnectionCoeff, conformalStructureCoeff, structureCoeff, covariantSecondDerivCoord, skewLastPair, Fin.sum_univ_four]
  fin_cases j <;> fin_cases k <;> fin_cases l <;> simp <;> ring1

theorem conformalCurvatureIdentityAt (i : Fin 4) : ConformalCurvatureIdentityAt i := by
  fin_cases i
  · exact conformalCurvatureIdentityAt_zero
  · exact conformalCurvatureIdentityAt_one
  · exact conformalCurvatureIdentityAt_two
  · exact conformalCurvatureIdentityAt_three

end ConformalCurvature
end MonopoleEquations
