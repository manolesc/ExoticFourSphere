import MonopoleEquations.ConnectionsAndCurvature.DiagonalFrameBasic
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace DiagonalFrame

theorem structureCoeff_diagonalFrame {h : Fin 4 → RealFourSpace → ℝ} {x : RealFourSpace} (hd : ∀ i, DifferentiableAt ℝ (h i) x)
    (hn : ∀ i, h i x ≠ 0) (i j k : Fin 4) :
    (diagonalFrame h).structureCoeff i j k x = (if j = k then (diagonalFrame h).directionalDeriv i (h j) x / h j x else 0) -
      (if i = k then (diagonalFrame h).directionalDeriv j (h i) x / h i x else 0) := by
  simp only [Frame.structureCoeff, Frame.directionalDeriv]
  rw [coframe_diagonalFrame_apply h x hn, VectorField.lieBracket_eq]
  simp only [basisVector_diagonalFrame]
  rw [fderiv_smul_const (hd j), fderiv_smul_const (hd i)]
  simp only [ContinuousLinearMap.smulRight_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.single_apply]
  split_ifs <;> subst_vars <;> simp_all [neg_div]

theorem connectionCoeff_diagonalFrame {h : Fin 4 → RealFourSpace → ℝ} {x : RealFourSpace} (hd : ∀ i, DifferentiableAt ℝ (h i) x)
    (hn : ∀ i, h i x ≠ 0) (i j k : Fin 4) :
    (diagonalFrame h).connectionCoeff i j k x = (if i = j then (diagonalFrame h).directionalDeriv k (h i) x / h i x else 0) -
      if i = k then (diagonalFrame h).directionalDeriv j (h i) x / h i x else 0 := by
  simp only [Frame.connectionCoeff, structureCoeff_diagonalFrame hd hn]
  split_ifs <;> subst_vars <;> first | ring1 | simp_all

end DiagonalFrame
end MonopoleEquations
