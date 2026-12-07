import MonopoleEquations.WeightedAnalysis.FibreConjugationCommutator
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations.FibreNegationSymmetry
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex

theorem bifundamentalDoubletFirstRep_isQuaternionicUnitary : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := MonopoleEquations.QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary

theorem imaginaryUnitGauge_mem_unitary : imaginaryUnitGauge ∈ unitary (GaugeAmbientAlgebra 2 2) := by
  rw [Unitary.mem_iff]; constructor <;>
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i <;> simp [imaginaryUnitGauge, imaginaryUnits, Quaternion.ext_iff]
theorem imaginaryUnitGauge_mul_self : imaginaryUnitGauge * imaginaryUnitGauge = (![-1, -1], 1) := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i <;> simp [imaginaryUnitGauge, imaginaryUnits, Quaternion.ext_iff]
theorem groupAction_negQuaternionFactors_eq_neg_one : bifundamentalDoubletFirstRep.groupAction (![-1, -1], 1) = -1 := by
  ext1 v
  refine PiLp.ext fun i => ?_
  rcases i with ⟨a, k⟩ | b
  · simp [bifundamentalDoubletFirstRep, QuaternionicRepresentation.ofMatrix, QuaternionInnerProductSpace.rightMatrixAction, blockDiagonal, bifundamentalMatrix, complexMulMatrix, conjImMatrix, imCoords, imaginaryUnits, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Fin.sum_univ_two, Fin.sum_univ_three]
    fin_cases a <;> fin_cases k <;> simp
  · simp [bifundamentalDoubletFirstRep, QuaternionicRepresentation.ofMatrix, QuaternionInnerProductSpace.rightMatrixAction, blockDiagonal, doubletMatrix, complexMulMatrix, Fintype.sum_sum_type, Fin.sum_univ_two]
    fin_cases b <;> simp

theorem conj_mul_eq_mul_conj_of_mul_eq_one {M : Type*} [Monoid M] {k ks : M} (h : ks * k = 1) (x y : M) :
    k * (x * y) * ks = k * x * ks * (k * y * ks) := by
  rw [show k * x * ks * (k * y * ks) = k * x * (ks * k) * y * ks by simp only [mul_assoc], h, mul_one]
  simp only [mul_assoc]
theorem conj_conj_of_mul_self_eq_one {M : Type*} [Monoid M] {k : M} (h : k * k = 1) (x : M) : k * (k * x * k) * k = x := by
  rw [show k * (k * x * k) * k = k * k * x * (k * k) by simp only [mul_assoc], h, one_mul, mul_one]

theorem imaginaryUnitGauge_conj_conj (x : GaugeAmbientAlgebra 2 2) : imaginaryUnitGauge * (imaginaryUnitGauge * x * star imaginaryUnitGauge) * star imaginaryUnitGauge = x := by
  rw [show imaginaryUnitGauge * (imaginaryUnitGauge * x * star imaginaryUnitGauge) * star imaginaryUnitGauge = (imaginaryUnitGauge * imaginaryUnitGauge) * x * star (imaginaryUnitGauge * imaginaryUnitGauge) by
    rw [star_mul]; simp only [mul_assoc], imaginaryUnitGauge_mul_self]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i <;> simp
theorem adjointAction_imaginaryUnitGauge_apply_apply (ξ : GaugeAlgebra) : InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge (InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge ξ) = ξ := by
  apply InfinitesimalGaugeAlgebra.toGaugeAlgebra_injective; rw [InfinitesimalGaugeAlgebra.toGaugeAlgebra_adjointAction, InfinitesimalGaugeAlgebra.toGaugeAlgebra_adjointAction, imaginaryUnitGauge_conj_conj]
theorem adjointAction_imaginaryUnitGauge_mul_self : InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge * InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge = 1 := by
  ext1 ξ; exact adjointAction_imaginaryUnitGauge_apply_apply ξ
theorem adjointAction_star_imaginaryUnitGauge : InfinitesimalGaugeAlgebra.adjointAction (star imaginaryUnitGauge) = InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge := by
  ext1 ξ
  calc InfinitesimalGaugeAlgebra.adjointAction (star imaginaryUnitGauge) ξ = InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge (InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge (InfinitesimalGaugeAlgebra.adjointAction (star imaginaryUnitGauge) ξ)) := (adjointAction_imaginaryUnitGauge_apply_apply _).symm
    _ = InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge (InfinitesimalGaugeAlgebra.adjointAction (imaginaryUnitGauge * star imaginaryUnitGauge) ξ) := by rw [InfinitesimalGaugeAlgebra.adjointAction_mul]; rfl
    _ = InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge ξ := by rw [Unitary.mul_star_self_of_mem imaginaryUnitGauge_mem_unitary, InfinitesimalGaugeAlgebra.adjointAction_one]; rfl
theorem adjoint_adjointAction_imaginaryUnitGauge : ContinuousLinearMap.adjoint (InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge) = InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge := by
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro x y
  rw [InfinitesimalGaugeAlgebra.inner_adjointAction_eq_inner_star, adjointAction_star_imaginaryUnitGauge]

theorem imaginaryUnits_one_mul_self : imaginaryUnits 1 * imaginaryUnits 1 = -1 := by simp [imaginaryUnits, Quaternion.ext_iff]
theorem star_imaginaryUnits_one_mul_self : star (imaginaryUnits 1) * imaginaryUnits 1 = 1 := by simp [imaginaryUnits, Quaternion.ext_iff]
theorem imaginaryUnits_one_mul_star_self : imaginaryUnits 1 * star (imaginaryUnits 1) = 1 := by simp [imaginaryUnits, Quaternion.ext_iff]

theorem positiveAction_negationLift_mul_self : bifundamentalDoubletFirstRep.positiveAction negationLift * bifundamentalDoubletFirstRep.positiveAction negationLift = 1 := by
  show bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 1) * bifundamentalDoubletFirstRep.groupAction imaginaryUnitGauge * (bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 1) * bifundamentalDoubletFirstRep.groupAction imaginaryUnitGauge) = 1
  rw [mul_assoc, ← mul_assoc (bifundamentalDoubletFirstRep.groupAction imaginaryUnitGauge), bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_commute_quaternionMul, mul_assoc, ← bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_mul, imaginaryUnitGauge_mul_self, groupAction_negQuaternionFactors_eq_neg_one, ← mul_assoc,
    ← bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_mul, imaginaryUnits_one_mul_self, map_neg, bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_one, neg_mul_neg, one_mul]
theorem groupAction_mul_quaternionMul_mul_positiveAction_eq_one : bifundamentalDoubletFirstRep.groupAction (star imaginaryUnitGauge) * bifundamentalDoubletFirstRep.quaternionMul (star (imaginaryUnits 1)) * bifundamentalDoubletFirstRep.positiveAction negationLift = 1 := by
  show bifundamentalDoubletFirstRep.groupAction (star imaginaryUnitGauge) * bifundamentalDoubletFirstRep.quaternionMul (star (imaginaryUnits 1)) * (bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 1) * bifundamentalDoubletFirstRep.groupAction imaginaryUnitGauge) = 1
  rw [mul_assoc, ← mul_assoc (bifundamentalDoubletFirstRep.quaternionMul _), ← bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_mul, star_imaginaryUnits_one_mul_self, bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_one, one_mul, bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_star_mul_self imaginaryUnitGauge_mem_unitary]
theorem groupAction_mul_quaternionMul_eq_positiveAction : bifundamentalDoubletFirstRep.groupAction (star imaginaryUnitGauge) * bifundamentalDoubletFirstRep.quaternionMul (star (imaginaryUnits 1)) = bifundamentalDoubletFirstRep.positiveAction negationLift :=
  calc bifundamentalDoubletFirstRep.groupAction (star imaginaryUnitGauge) * bifundamentalDoubletFirstRep.quaternionMul (star (imaginaryUnits 1))
      = bifundamentalDoubletFirstRep.groupAction (star imaginaryUnitGauge) * bifundamentalDoubletFirstRep.quaternionMul (star (imaginaryUnits 1)) * (bifundamentalDoubletFirstRep.positiveAction negationLift * bifundamentalDoubletFirstRep.positiveAction negationLift) := by rw [positiveAction_negationLift_mul_self, mul_one]
    _ = bifundamentalDoubletFirstRep.positiveAction negationLift := by rw [← mul_assoc, groupAction_mul_quaternionMul_mul_positiveAction_eq_one, one_mul]
theorem adjoint_positiveAction_negationLift : ContinuousLinearMap.adjoint (bifundamentalDoubletFirstRep.positiveAction negationLift) = bifundamentalDoubletFirstRep.positiveAction negationLift := by
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro v v'
  show ⟪bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 1) (bifundamentalDoubletFirstRep.groupAction imaginaryUnitGauge v), v'⟫ = _
  rw [bifundamentalDoubletFirstRep_isQuaternionicUnitary.inner_quaternionMul_left, bifundamentalDoubletFirstRep_isQuaternionicUnitary.inner_groupAction_left, ← groupAction_mul_quaternionMul_eq_positiveAction]; rfl
theorem adjoint_negativeAction_negationLift : ContinuousLinearMap.adjoint (bifundamentalDoubletFirstRep.negativeAction negationLift) = bifundamentalDoubletFirstRep.negativeAction negationLift := by
  rw [negativeAction_negationLift, map_neg, adjoint_positiveAction_negationLift]

theorem gaugePart_mul (w w' : ModelFibreAlgebra) : (w.mul w').gaugePart = w.gaugePart * w'.gaugePart := FibreAlgebraLinearMaps.gaugePart_mk _ _ _ _
theorem adjointPart_mul (w w' : ModelFibreAlgebra) : (w.mul w').adjointPart = w.adjointPart * w'.adjointPart := FibreAlgebraLinearMaps.adjointPart_mk _ _ _ _
theorem positivePart_mul (w w' : ModelFibreAlgebra) : (w.mul w').positivePart = w.positivePart * w'.positivePart := FibreAlgebraLinearMaps.positivePart_mk _ _ _ _
theorem negativePart_mul (w w' : ModelFibreAlgebra) : (w.mul w').negativePart = w.negativePart * w'.negativePart := FibreAlgebraLinearMaps.negativePart_mk _ _ _ _
theorem adjointPart_star (w : ModelFibreAlgebra) : w.star.adjointPart = ContinuousLinearMap.adjoint w.adjointPart := by
  rw [ContinuousLinearMap.eq_adjoint_iff]; exact FibreAlgebraLinearMaps.inner_adjointPart_star_apply w
theorem positivePart_star (w : ModelFibreAlgebra) : w.star.positivePart = ContinuousLinearMap.adjoint w.positivePart := by
  rw [ContinuousLinearMap.eq_adjoint_iff]; exact FibreAlgebraLinearMaps.inner_star_positivePart w
theorem negativePart_star (w : ModelFibreAlgebra) : w.star.negativePart = ContinuousLinearMap.adjoint w.negativePart := by
  rw [ContinuousLinearMap.eq_adjoint_iff]; exact FibreAlgebraLinearMaps.inner_star_negativePart w
theorem fibreAlgebra_ext {w w' : ModelFibreAlgebra} (h1 : w.gaugePart = w'.gaugePart) (h2 : w.adjointPart = w'.adjointPart) (h3 : w.positivePart = w'.positivePart) (h4 : w.negativePart = w'.negativePart) : w = w' := by
  rw [← FibreAlgebraLinearMaps.mk_eta w, ← FibreAlgebraLinearMaps.mk_eta w', h1, h2, h3, h4]
theorem adjoint_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (A B : E →L[ℝ] E) :
    ContinuousLinearMap.adjoint (A * B) = ContinuousLinearMap.adjoint B * ContinuousLinearMap.adjoint A :=
  ContinuousLinearMap.adjoint_comp A B

theorem fibreNegationSymmetry_gaugePart (w : ModelFibreAlgebra) : (fibreNegationSymmetry w).gaugePart = imaginaryUnitGauge * w.gaugePart * star imaginaryUnitGauge := by
  rw [fibreNegationSymmetry, fibreConj_apply, gaugePart_mul, gaugePart_mul, FibreAlgebraLinearMaps.gaugePart_star, FibreAlgebraLinearMaps.gaugePart_mk]
theorem fibreNegationSymmetry_adjointPart (w : ModelFibreAlgebra) : (fibreNegationSymmetry w).adjointPart = InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge * w.adjointPart * InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge := by
  rw [fibreNegationSymmetry, fibreConj_apply, adjointPart_mul, adjointPart_mul, adjointPart_star, FibreAlgebraLinearMaps.adjointPart_mk, adjoint_adjointAction_imaginaryUnitGauge]
theorem fibreNegationSymmetry_positivePart (w : ModelFibreAlgebra) : (fibreNegationSymmetry w).positivePart = bifundamentalDoubletFirstRep.positiveAction negationLift * w.positivePart * bifundamentalDoubletFirstRep.positiveAction negationLift := by
  rw [fibreNegationSymmetry, fibreConj_apply, positivePart_mul, positivePart_mul, positivePart_star, FibreAlgebraLinearMaps.positivePart_mk, adjoint_positiveAction_negationLift]
theorem fibreNegationSymmetry_negativePart (w : ModelFibreAlgebra) : (fibreNegationSymmetry w).negativePart = bifundamentalDoubletFirstRep.positiveAction negationLift * w.negativePart * bifundamentalDoubletFirstRep.positiveAction negationLift := by
  rw [fibreNegationSymmetry, fibreConj_apply, negativePart_mul, negativePart_mul, negativePart_star, FibreAlgebraLinearMaps.negativePart_mk, adjoint_negativeAction_negationLift, negativeAction_negationLift]
  simp only [neg_mul, mul_neg, neg_neg]

end MonopoleEquations.FibreNegationSymmetry
