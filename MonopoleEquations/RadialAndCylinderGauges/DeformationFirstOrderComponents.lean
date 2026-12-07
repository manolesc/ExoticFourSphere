import MonopoleEquations.RadialAndCylinderGauges.ComplexCoordDerivatives
import MonopoleEquations.ConnectionsAndCurvature.SelfDualCodifferentialIdentities
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace LinearizedEquationsComplexCoords
open PlanarFieldEquations

theorem exp_smul_deformationFirstOrderPart_fst_fst [Fact WarpedFrameFormulas] {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) {z : ℂ} (hz : z ∈ U) {c v : ℂ → FieldSpace}
    (hv : DifferentiableAt ℝ v z) :
    Real.exp (2 * m.logConformalFactor z) • (deformationFirstOrderPart m c v z).fst.fst = -(adjointCovDerivRe m c (potentialRe m v) z + adjointCovDerivIm m c (potentialIm m v) z +
    (derivAlongReal (logFirstFiberWarp m) z + derivAlongReal (logSecondFiberWarp m) z) • potentialRe m v z + (derivAlongImag (logFirstFiberWarp m) z + derivAlongImag (logSecondFiberWarp m) z) • potentialIm m v z) -
    Real.exp (2 * m.logConformalFactor z) • (InfinitesimalGaugeAlgebra.bracket (firstFiberPotential c z) (firstFiberPotential v z) + InfinitesimalGaugeAlgebra.bracket (secondFiberPotential c z) (secondFiberPotential v z)) := by
  have h1 : (deformationFirstOrderPart m c v z).fst.fst = -divergence m.orthonormalFrame (adjointConnection (liftedPotential c)) (liftedPotential v) (complexEmbedding z) :=
    (TensorSelfDualSplitting.components_codiffSelfDual_codiffAntiSelfDual _ _ _ _).1
  obtain ⟨d00, d10, d20, d30⟩ := orthonormalFrame_directionalDeriv_comp_complexCoord hm hz (fun y => (v y).fst 0) (differentiableAt_fst_apply hv 0)
  obtain ⟨d01, d11, d21, d31⟩ := orthonormalFrame_directionalDeriv_comp_complexCoord hm hz (fun y => (v y).fst 1) (differentiableAt_fst_apply hv 1)
  obtain ⟨d02, d12, d22, d32⟩ := orthonormalFrame_directionalDeriv_comp_complexCoord hm hz (fun y => (v y).fst 2) (differentiableAt_fst_apply hv 2)
  obtain ⟨d03, d13, d23, d33⟩ := orthonormalFrame_directionalDeriv_comp_complexCoord hm hz (fun y => (v y).fst 3) (differentiableAt_fst_apply hv 3)
  obtain ⟨e1, e2, e3, e4⟩ := derivAlong_potentialRe_potentialIm hm hz hv
  rw [h1]
  unfold divergence
  simp only [covariantDeriv_apply, Fin.sum_univ_four, covariantDerivAlong_liftedPotential_apply hv, Frame.connectionCoeff, orthonormalFrame_structureCoeff_complexEmbedding hm hz]
  simp only [d00, d11, d22, d33]
  unfold adjointCovDerivRe adjointCovDerivIm
  rw [e1, e4]
  simp only [potentialRe, potentialIm, firstFiberPotential, secondFiberPotential, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_smul, map_add, map_sub, map_neg, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.add_apply, mul_zero, zero_smul, sub_zero, add_zero, zero_sub, neg_zero]
  have hE : Real.exp (m.logConformalFactor z) ≠ 0 := (Real.exp_pos _).ne'
  rw [Real.exp_neg, two_mul, Real.exp_add]
  match_scalars <;> field_simp <;> ring

theorem exp_smul_deformationFirstOrderPart_fst_snd_one [Fact WarpedFrameFormulas] {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) {z : ℂ} (hz : z ∈ U) {c v : ℂ → FieldSpace}
    (hv : DifferentiableAt ℝ v z) :
    Real.exp (2 * m.logConformalFactor z) • (deformationFirstOrderPart m c v z).fst.snd 1 = adjointCovDerivRe m c (potentialIm m v) z - adjointCovDerivIm m c (potentialRe m v) z +
    Real.exp (2 * m.logConformalFactor z) • (InfinitesimalGaugeAlgebra.bracket (secondFiberPotential c z) (firstFiberPotential v z) - InfinitesimalGaugeAlgebra.bracket (firstFiberPotential c z) (secondFiberPotential v z)) := by
  have dP1 : derivAlongReal (firstFiberPotential v) z = derivAlongReal (fun y => (v y).fst 1) z ∧ derivAlongImag (firstFiberPotential v) z = derivAlongImag (fun y => (v y).fst 1) z := ⟨rfl, rfl⟩
  have dP3 : derivAlongReal (secondFiberPotential v) z = derivAlongReal (fun y => (v y).fst 3) z ∧ derivAlongImag (secondFiberPotential v) z = derivAlongImag (fun y => (v y).fst 3) z := ⟨rfl, rfl⟩
  have h1 : (deformationFirstOrderPart m c v z).fst.snd = selfDualComponents GaugeAlgebra (antisymmetrize GaugeAlgebra (covariantDeriv m.orthonormalFrame ((adjointConnection (liftedPotential c)).cotangentTensor m.orthonormalFrame) (liftedPotential v) (complexEmbedding z))) :=
    (TensorSelfDualSplitting.components_codiffSelfDual_codiffAntiSelfDual _ _ _ _).2.1
  obtain ⟨d00, d10, d20, d30⟩ := orthonormalFrame_directionalDeriv_comp_complexCoord hm hz (fun y => (v y).fst 0) (differentiableAt_fst_apply hv 0)
  obtain ⟨d01, d11, d21, d31⟩ := orthonormalFrame_directionalDeriv_comp_complexCoord hm hz (fun y => (v y).fst 1) (differentiableAt_fst_apply hv 1)
  obtain ⟨d02, d12, d22, d32⟩ := orthonormalFrame_directionalDeriv_comp_complexCoord hm hz (fun y => (v y).fst 2) (differentiableAt_fst_apply hv 2)
  obtain ⟨d03, d13, d23, d33⟩ := orthonormalFrame_directionalDeriv_comp_complexCoord hm hz (fun y => (v y).fst 3) (differentiableAt_fst_apply hv 3)
  obtain ⟨e1, e2, e3, e4⟩ := derivAlong_potentialRe_potentialIm hm hz hv
  rw [h1]
  simp only [selfDualComponents, antisymmetrize, cotangentTensorEntry, piLpCLM_apply, piLpProj_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.comp_apply, Matrix.cons_val]
  simp only [covariantDeriv_apply, Fin.sum_univ_four, covariantDerivAlong_liftedPotential_apply hv, Frame.connectionCoeff, orthonormalFrame_structureCoeff_complexEmbedding hm hz]
  simp only [d00, d10, d20, d30, d01, d11, d21, d31, d02, d12, d22, d32, d03, d13, d23, d33]
  unfold adjointCovDerivRe adjointCovDerivIm
  simp only [e1, e2, e3, e4, dP1, dP3]
  simp only [potentialRe, potentialIm, firstFiberPotential, secondFiberPotential, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    map_smul, map_add, map_sub, map_neg, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply, mul_zero, zero_smul, sub_zero, add_zero, zero_sub, neg_zero, smul_zero]
  have hE : Real.exp (m.logConformalFactor z) ≠ 0 := (Real.exp_pos _).ne'
  rw [Real.exp_neg] at *
  try rw [two_mul, Real.exp_add]
  match_scalars <;> field_simp <;> ring

theorem exp_smul_deformationFirstOrderPart_fst_snd_zero [Fact WarpedFrameFormulas] {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) {z : ℂ} (hz : z ∈ U) {c v : ℂ → FieldSpace}
    (hv : DifferentiableAt ℝ v z) :
    Real.exp (m.logConformalFactor z) • (deformationFirstOrderPart m c v z).fst.snd 0 = adjointCovDerivRe m c (firstFiberPotential v) z + derivAlongReal (logFirstFiberWarp m) z • firstFiberPotential v z + adjointCovDerivIm m c (secondFiberPotential v) z +
    derivAlongImag (logSecondFiberWarp m) z • secondFiberPotential v z - InfinitesimalGaugeAlgebra.bracket (firstFiberPotential c z) (potentialRe m v z) - InfinitesimalGaugeAlgebra.bracket (secondFiberPotential c z) (potentialIm m v z) := by
  have dP1 : derivAlongReal (firstFiberPotential v) z = derivAlongReal (fun y => (v y).fst 1) z ∧ derivAlongImag (firstFiberPotential v) z = derivAlongImag (fun y => (v y).fst 1) z := ⟨rfl, rfl⟩
  have dP3 : derivAlongReal (secondFiberPotential v) z = derivAlongReal (fun y => (v y).fst 3) z ∧ derivAlongImag (secondFiberPotential v) z = derivAlongImag (fun y => (v y).fst 3) z := ⟨rfl, rfl⟩
  have h1 : (deformationFirstOrderPart m c v z).fst.snd = selfDualComponents GaugeAlgebra (antisymmetrize GaugeAlgebra (covariantDeriv m.orthonormalFrame ((adjointConnection (liftedPotential c)).cotangentTensor m.orthonormalFrame) (liftedPotential v) (complexEmbedding z))) :=
    (TensorSelfDualSplitting.components_codiffSelfDual_codiffAntiSelfDual _ _ _ _).2.1
  obtain ⟨d00, d10, d20, d30⟩ := orthonormalFrame_directionalDeriv_comp_complexCoord hm hz (fun y => (v y).fst 0) (differentiableAt_fst_apply hv 0)
  obtain ⟨d01, d11, d21, d31⟩ := orthonormalFrame_directionalDeriv_comp_complexCoord hm hz (fun y => (v y).fst 1) (differentiableAt_fst_apply hv 1)
  obtain ⟨d02, d12, d22, d32⟩ := orthonormalFrame_directionalDeriv_comp_complexCoord hm hz (fun y => (v y).fst 2) (differentiableAt_fst_apply hv 2)
  obtain ⟨d03, d13, d23, d33⟩ := orthonormalFrame_directionalDeriv_comp_complexCoord hm hz (fun y => (v y).fst 3) (differentiableAt_fst_apply hv 3)
  obtain ⟨e1, e2, e3, e4⟩ := derivAlong_potentialRe_potentialIm hm hz hv
  rw [h1]
  simp only [selfDualComponents, antisymmetrize, cotangentTensorEntry, piLpCLM_apply, piLpProj_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.comp_apply, Matrix.cons_val]
  simp only [covariantDeriv_apply, Fin.sum_univ_four, covariantDerivAlong_liftedPotential_apply hv, Frame.connectionCoeff, orthonormalFrame_structureCoeff_complexEmbedding hm hz]
  simp only [d00, d10, d20, d30, d01, d11, d21, d31, d02, d12, d22, d32, d03, d13, d23, d33]
  unfold adjointCovDerivRe adjointCovDerivIm
  simp only [e1, e2, e3, e4, dP1, dP3]
  simp only [potentialRe, potentialIm, firstFiberPotential, secondFiberPotential, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    map_smul, map_add, map_sub, map_neg, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply, mul_zero, zero_smul, sub_zero, add_zero, zero_sub, neg_zero, smul_zero]
  have hE : Real.exp (m.logConformalFactor z) ≠ 0 := (Real.exp_pos _).ne'
  rw [Real.exp_neg] at *
  try rw [two_mul, Real.exp_add]
  match_scalars <;> field_simp <;> ring

theorem exp_smul_deformationFirstOrderPart_fst_snd_two [Fact WarpedFrameFormulas] {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) {z : ℂ} (hz : z ∈ U) {c v : ℂ → FieldSpace}
    (hv : DifferentiableAt ℝ v z) :
    Real.exp (m.logConformalFactor z) • (deformationFirstOrderPart m c v z).fst.snd 2 = adjointCovDerivRe m c (secondFiberPotential v) z + derivAlongReal (logSecondFiberWarp m) z • secondFiberPotential v z - adjointCovDerivIm m c (firstFiberPotential v) z -
    derivAlongImag (logFirstFiberWarp m) z • firstFiberPotential v z - InfinitesimalGaugeAlgebra.bracket (secondFiberPotential c z) (potentialRe m v z) + InfinitesimalGaugeAlgebra.bracket (firstFiberPotential c z) (potentialIm m v z) := by
  have dP1 : derivAlongReal (firstFiberPotential v) z = derivAlongReal (fun y => (v y).fst 1) z ∧ derivAlongImag (firstFiberPotential v) z = derivAlongImag (fun y => (v y).fst 1) z := ⟨rfl, rfl⟩
  have dP3 : derivAlongReal (secondFiberPotential v) z = derivAlongReal (fun y => (v y).fst 3) z ∧ derivAlongImag (secondFiberPotential v) z = derivAlongImag (fun y => (v y).fst 3) z := ⟨rfl, rfl⟩
  have h1 : (deformationFirstOrderPart m c v z).fst.snd = selfDualComponents GaugeAlgebra (antisymmetrize GaugeAlgebra (covariantDeriv m.orthonormalFrame ((adjointConnection (liftedPotential c)).cotangentTensor m.orthonormalFrame) (liftedPotential v) (complexEmbedding z))) :=
    (TensorSelfDualSplitting.components_codiffSelfDual_codiffAntiSelfDual _ _ _ _).2.1
  obtain ⟨d00, d10, d20, d30⟩ := orthonormalFrame_directionalDeriv_comp_complexCoord hm hz (fun y => (v y).fst 0) (differentiableAt_fst_apply hv 0)
  obtain ⟨d01, d11, d21, d31⟩ := orthonormalFrame_directionalDeriv_comp_complexCoord hm hz (fun y => (v y).fst 1) (differentiableAt_fst_apply hv 1)
  obtain ⟨d02, d12, d22, d32⟩ := orthonormalFrame_directionalDeriv_comp_complexCoord hm hz (fun y => (v y).fst 2) (differentiableAt_fst_apply hv 2)
  obtain ⟨d03, d13, d23, d33⟩ := orthonormalFrame_directionalDeriv_comp_complexCoord hm hz (fun y => (v y).fst 3) (differentiableAt_fst_apply hv 3)
  obtain ⟨e1, e2, e3, e4⟩ := derivAlong_potentialRe_potentialIm hm hz hv
  rw [h1]
  simp only [selfDualComponents, antisymmetrize, cotangentTensorEntry, piLpCLM_apply, piLpProj_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.comp_apply, Matrix.cons_val]
  simp only [covariantDeriv_apply, Fin.sum_univ_four, covariantDerivAlong_liftedPotential_apply hv, Frame.connectionCoeff, orthonormalFrame_structureCoeff_complexEmbedding hm hz]
  simp only [d00, d10, d20, d30, d01, d11, d21, d31, d02, d12, d22, d32, d03, d13, d23, d33]
  unfold adjointCovDerivRe adjointCovDerivIm
  simp only [e1, e2, e3, e4, dP1, dP3]
  simp only [potentialRe, potentialIm, firstFiberPotential, secondFiberPotential, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    map_smul, map_add, map_sub, map_neg, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply, mul_zero, zero_smul, sub_zero, add_zero, zero_sub, neg_zero, smul_zero]
  have hE : Real.exp (m.logConformalFactor z) ≠ 0 := (Real.exp_pos _).ne'
  rw [Real.exp_neg] at *
  try rw [two_mul, Real.exp_add]
  match_scalars <;> field_simp <;> ring

end LinearizedEquationsComplexCoords
end MonopoleEquations
