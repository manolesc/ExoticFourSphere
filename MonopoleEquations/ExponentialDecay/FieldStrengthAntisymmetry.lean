import MonopoleEquations.ExponentialDecay.CouplingWeightedNormBounds
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace PolynomialPerturbationJets
open PlanarFieldEquations

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem iteratedCovariantDerivNormSq_zero (e : Frame) (Γ : Connection W) (u : RealFourSpace → W) (y : RealFourSpace) : iteratedCovariantDerivNormSq e Γ 0 u y = ‖u y‖ ^ 2 := by
  simp [iteratedCovariantDerivNormSq, iteratedCovariantDerivAlong]

theorem iteratedCovariantDerivNormSq_one (e : Frame) (Γ : Connection W) (u : RealFourSpace → W) (y : RealFourSpace) :
    iteratedCovariantDerivNormSq e Γ 1 u y = ∑ i, ‖covariantDerivAlong e Γ i u y‖ ^ 2 := by
  unfold iteratedCovariantDerivNormSq
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 4)) _ _ fun I => ?_
  simp [iteratedCovariantDerivAlong, List.ofFn_succ]
end

theorem jetNormSq_zero_eq (D : LocalConfiguration 2 2 MatterSpace) (y : RealFourSpace) : D.jetNormSq bifundamentalDoubletFirstRep 0 y =
    ∑ i, ∑ j, ‖D.fieldStrengthComponent i j y‖ ^ 2 + ∑ i, ‖covariantDerivAlong D.frame (bifundamentalDoubletFirstRep.gaugeConnection D.potential) i D.spinor y‖ ^ 2 := by
  simp only [LocalConfiguration.jetNormSq, iteratedCovariantDerivNormSq_zero, zero_add, iteratedCovariantDerivNormSq_one]

theorem bracket_self (ξ : GaugeAlgebra) : InfinitesimalGaugeAlgebra.bracket ξ ξ = 0 := by
  simp [InfinitesimalGaugeAlgebra.bracket]

theorem bracket_swap (ξ η : GaugeAlgebra) : InfinitesimalGaugeAlgebra.bracket η ξ = -InfinitesimalGaugeAlgebra.bracket ξ η := by
  simp only [InfinitesimalGaugeAlgebra.bracket]
  simp

theorem structureCoeff_swap (e : Frame) (i j k : Fin 4) (x : RealFourSpace) : e.structureCoeff j i k x = -e.structureCoeff i j k x := by
  simp only [Frame.structureCoeff]
  rw [VectorField.lieBracket_swap]
  simp

theorem structureCoeff_self (e : Frame) (i k : Fin 4) (x : RealFourSpace) : e.structureCoeff i i k x = 0 := by
  simp [Frame.structureCoeff, VectorField.lieBracket_self]

theorem fieldStrength_swap (e : Frame) (A : GaugePotential 2 2) (x : RealFourSpace) (i j : Fin 4) :
    fieldStrength e A x j i = -fieldStrength e A x i j := by
  simp only [fieldStrength, PiLp.toLp_apply]
  rw [bracket_swap (A x i) (A x j)]
  simp only [structureCoeff_swap e i j, neg_smul, Finset.sum_neg_distrib]
  abel

theorem fieldStrength_self (e : Frame) (A : GaugePotential 2 2) (x : RealFourSpace) (i : Fin 4) : fieldStrength e A x i i = 0 := by
  simp [fieldStrength, bracket_self, structureCoeff_self]

theorem sum_norm_fieldStrength_sq (e : Frame) (A : GaugePotential 2 2) (x : RealFourSpace) :
    ∑ i, ∑ j, ‖fieldStrength e A x i j‖ ^ 2 = ∑ a, (‖selfDualFieldStrength e A x a‖ ^ 2 + ‖antiSelfDualFieldStrength e A x a‖ ^ 2) := by
  have hs := fieldStrength_swap e A x
  have hd := fieldStrength_self e A x
  have hP0 : selfDualFieldStrength e A x 0 = fieldStrength e A x 0 1 + fieldStrength e A x 2 3 := by simp [selfDualFieldStrength, selfDualComponents, cotangentTensorEntry]
  have hP1 : selfDualFieldStrength e A x 1 = fieldStrength e A x 0 2 + fieldStrength e A x 3 1 := by simp [selfDualFieldStrength, selfDualComponents, cotangentTensorEntry]
  have hplus₂ : selfDualFieldStrength e A x 2 = fieldStrength e A x 0 3 + fieldStrength e A x 1 2 := by simp [selfDualFieldStrength, selfDualComponents, cotangentTensorEntry]
  have hM0 : antiSelfDualFieldStrength e A x 0 = fieldStrength e A x 0 1 - fieldStrength e A x 2 3 := by simp [antiSelfDualFieldStrength, antiSelfDualComponents, cotangentTensorEntry]
  have hM1 : antiSelfDualFieldStrength e A x 1 = fieldStrength e A x 0 2 - fieldStrength e A x 3 1 := by simp [antiSelfDualFieldStrength, antiSelfDualComponents, cotangentTensorEntry]
  have hminus₂ : antiSelfDualFieldStrength e A x 2 = fieldStrength e A x 0 3 - fieldStrength e A x 1 2 := by simp [antiSelfDualFieldStrength, antiSelfDualComponents, cotangentTensorEntry]
  simp only [Fin.sum_univ_four, Fin.sum_univ_three]
  rw [hP0, hP1, hplus₂, hM0, hM1, hminus₂, hd 0, hd 1, hd 2, hd 3, hs 0 1, hs 0 2, hs 0 3, hs 1 2, hs 1 3,
    hs 2 3]
  simp only [norm_neg, norm_zero, sub_neg_eq_add, ← sub_eq_add_neg]
  have q1 := norm_add_sq_real (fieldStrength e A x 0 1) (fieldStrength e A x 2 3)
  have q2 := norm_sub_sq_real (fieldStrength e A x 0 1) (fieldStrength e A x 2 3)
  have q3 := norm_add_sq_real (fieldStrength e A x 0 2) (fieldStrength e A x 1 3)
  have q4 := norm_sub_sq_real (fieldStrength e A x 0 2) (fieldStrength e A x 1 3)
  have q5 := norm_add_sq_real (fieldStrength e A x 0 3) (fieldStrength e A x 1 2)
  have q6 := norm_sub_sq_real (fieldStrength e A x 0 3) (fieldStrength e A x 1 2)
  nlinarith

end PolynomialPerturbationJets
end MonopoleEquations
