import MonopoleEquations.RadialAndCylinderGauges.WarpedSpinorCovariantDerivative
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace WarpedFieldEquations
open PlanarFieldEquations

theorem fieldEquations_fst (t : GaugeFactor 2 2 → ℝ) (m : WarpedMetric) (c : ℂ → FieldSpace) (z : ℂ) (a : Fin 3) :
    (fieldEquations t m c z).fst a = selfDualFieldStrength m.orthonormalFrame (liftedPotential c) (complexEmbedding z) a - scaledPolarizedMomentMap t (spinorField c z) (spinorField c z) a := by
  simp [fieldEquations, QuaternionicRepresentation.curvatureResidual, QuaternionicRepresentation.scaledMomentMap, scaledPolarizedMomentMap, spinorField, liftedSpinor, complexCoord_complexEmbedding]

theorem fieldEquations_snd (t : GaugeFactor 2 2 → ℝ) (m : WarpedMetric) (c : ℂ → FieldSpace) (z : ℂ) :
    (fieldEquations t m c z).snd = bifundamentalDoubletFirstRep.chiralOperator m.orthonormalFrame (liftedPotential c) (fun x => spinorField c (planeComplexCoord x)) (complexEmbedding z) := by
  rfl

theorem selfDualFieldStrength_eq (e : Frame) (A : GaugePotential 2 2) (x : RealFourSpace) :
    selfDualFieldStrength e A x 0 = fieldStrength e A x 0 1 + fieldStrength e A x 2 3 ∧ selfDualFieldStrength e A x 1 = fieldStrength e A x 0 2 + fieldStrength e A x 3 1 ∧
    selfDualFieldStrength e A x 2 = fieldStrength e A x 0 3 + fieldStrength e A x 1 2 := by
  simp [selfDualFieldStrength, selfDualComponents, cotangentTensorEntry]

theorem antiSelfDualFieldStrength_eq (e : Frame) (A : GaugePotential 2 2) (x : RealFourSpace) :
    antiSelfDualFieldStrength e A x 0 = fieldStrength e A x 0 1 - fieldStrength e A x 2 3 ∧ antiSelfDualFieldStrength e A x 1 = fieldStrength e A x 0 2 - fieldStrength e A x 3 1 ∧
    antiSelfDualFieldStrength e A x 2 = fieldStrength e A x 0 3 - fieldStrength e A x 1 2 := by
  simp [antiSelfDualFieldStrength, antiSelfDualComponents, cotangentTensorEntry]

end WarpedFieldEquations
open WarpedFieldEquations PlanarFieldEquations

theorem fieldEquationsCoordFormulas [Fact WarpedFrameFormulas] : FieldEquationsCoordFormulas := by
  intro m U hm t c z hz hc
  have hph : DifferentiableAt ℝ (spinorField c) z := differentiableAt_fieldSnd_comp c hc
  have hP := selfDualFieldStrength_eq m.orthonormalFrame (liftedPotential c) (complexEmbedding z)
  have hM := antiSelfDualFieldStrength_eq m.orthonormalFrame (liftedPotential c) (complexEmbedding z)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun f hf =>
    ⟨exp_smul_chiralOperator_eq_scaledChiralOperator hm hz hf, exp_smul_spinorCovariantDeriv_zero hm hz hf, exp_smul_spinorCovariantDeriv_two hm hz hf, spinorCovariantDeriv_one hm hz hf, spinorCovariantDeriv_three hm hz hf⟩⟩
  · rw [fieldEquations_snd]; exact exp_smul_chiralOperator_eq_scaledChiralOperator hm hz hph
  · rw [fieldEquations_fst, hP.1, smul_sub, smul_add, exp_smul_fieldStrength_zero_one hm hz hc, exp_smul_fieldStrength_two_three hm hz hc]
  · rw [fieldEquations_fst, hP.2.1, smul_sub, smul_add, exp_two_mul_smul_fieldStrength_zero_two hm hz hc, fieldStrength_three_one hm hz hc, smul_sub]; abel
  · rw [fieldEquations_fst, hP.2.2, smul_sub, smul_add, exp_smul_fieldStrength_zero_three hm hz hc, exp_smul_fieldStrength_one_two hm hz hc]; abel
  · rw [hM.1, smul_sub, exp_smul_fieldStrength_zero_one hm hz hc, exp_smul_fieldStrength_two_three hm hz hc]
  · rw [hM.2.1, smul_sub, exp_two_mul_smul_fieldStrength_zero_two hm hz hc, fieldStrength_three_one hm hz hc]
  · rw [hM.2.2, smul_sub, exp_smul_fieldStrength_zero_three hm hz hc, exp_smul_fieldStrength_one_two hm hz hc, sub_neg_eq_add]

instance instFactFieldEquationsCoordFormulas [Fact WarpedFrameFormulas] : Fact FieldEquationsCoordFormulas := ⟨fieldEquationsCoordFormulas⟩

end MonopoleEquations
