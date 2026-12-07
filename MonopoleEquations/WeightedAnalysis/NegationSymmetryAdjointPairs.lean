import MonopoleEquations.WeightedAnalysis.ConcreteRealization
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentation
open scoped Quaternion Topology RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace NegationSymmetryEllipticity
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex

section
theorem orthogonalSum_inner {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] (x y : OrthogonalSum W W') : ⟪x, y⟫ = ⟪x.fst, y.fst⟫ + ⟪x.snd, y.snd⟫ :=
  WithLp.prod_inner_apply x y
theorem fieldSpace_inner (u u' : FieldSpace) : ⟪u, u'⟫ = ∑ i, ⟪u.fst i, u'.fst i⟫ + ⟪u.snd, u'.snd⟫ := by
  rw [orthogonalSum_inner, PiLp.inner_apply]
theorem tensorMap_apply {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] (O : RealFourSpace →L[ℝ] RealFourSpace) (κ : W →L[ℝ] W') (w : CotangentTensor W) (i : Fin 4) :
    pullbackTensorMap O κ w i = ∑ j, O (EuclideanSpace.single i 1) j • κ (w j) := by
  simp [pullbackTensorMap]
theorem cotangentAction_star_negationLift_single (i j : Fin 4) : leftRightMulCLM (star negationLift.1) (star negationLift.2.1) (EuclideanSpace.single i 1) j =
    if j = i then (![-1, 1, -1, 1] i : ℝ) else 0 := by
  fin_cases i <;> fin_cases j <;> simp [leftRightMulCLM, leftRightMulMatrix, quaternionCoords, quaternionBasis, imaginaryUnits, negationLift, Fin.sum_univ_four]
theorem negationLift_gauge_eq_imaginaryUnitGauge : negationLift.2.2 = imaginaryUnitGauge := rfl
theorem fieldNegationSymmetry_fst (u : FieldSpace) (i : Fin 4) : (fieldNegationSymmetry u).fst i = (![-1, 1, -1, 1] i : ℝ) • gaugeNegationSymmetry (u.fst i) := by
  show pullbackTensorMap _ _ u.fst i = _
  rw [tensorMap_apply]
  fin_cases i <;> simp [cotangentAction_star_negationLift_single, gaugeNegationSymmetry, negationLift_gauge_eq_imaginaryUnitGauge]
theorem fieldNegationSymmetry_snd (u : FieldSpace) : (fieldNegationSymmetry u).snd = bifundamentalDoubletFirstRep.positiveAction negationLift u.snd := rfl

theorem star_imaginaryUnitGauge_conj (x : GaugeAmbientAlgebra 2 2) : star imaginaryUnitGauge * x * star (star imaginaryUnitGauge) = imaginaryUnitGauge * x * star imaginaryUnitGauge := by
  refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
  · fin_cases a <;> simp [imaginaryUnitGauge, star_imaginaryUnits]
  · simp [imaginaryUnitGauge]
theorem isAdjointPair_gaugeNegationSymmetry : IsAdjointPair gaugeNegationSymmetry gaugeNegationSymmetry := fun v w => by
  simp only [gaugeNegationSymmetry]
  rw [InfinitesimalGaugeAlgebra.inner_adjointAction_eq_inner_star]
  congr 1
  rw [GaugeAlgebraBracketFormulas.adjointAction_def, GaugeAlgebraBracketFormulas.adjointAction_def, star_imaginaryUnitGauge_conj]
theorem blockDiagonal_star_imaginaryUnitGauge (i j : BifundamentalIndex ⊕ Fin 2) :
    blockDiagonal (bifundamentalMatrix ((star imaginaryUnitGauge).1 0) ((star imaginaryUnitGauge).1 1) ((star imaginaryUnitGauge).2 0)) (doubletMatrix ((star imaginaryUnitGauge).1 0) ((star imaginaryUnitGauge).2 1)) i j =
      -blockDiagonal (bifundamentalMatrix (imaginaryUnitGauge.1 0) (imaginaryUnitGauge.1 1) (imaginaryUnitGauge.2 0)) (doubletMatrix (imaginaryUnitGauge.1 0) (imaginaryUnitGauge.2 1)) i j := by
  rcases i with i | i <;> rcases j with j | j <;> simp [blockDiagonal, bifundamentalMatrix, doubletMatrix, imaginaryUnitGauge, conjImMatrix, star_imaginaryUnits]
theorem act_star_imaginaryUnitGauge (v : MatterSpace) : bifundamentalDoubletFirstRep.groupAction (star imaginaryUnitGauge) v = -bifundamentalDoubletFirstRep.groupAction imaginaryUnitGauge v := by
  apply PiLp.ext; intro i
  show (∑ j, v j * _) = -(∑ j, v j * _)
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [blockDiagonal_star_imaginaryUnitGauge, mul_neg]
theorem isAdjointPair_positiveAction_negationLift : IsAdjointPair (bifundamentalDoubletFirstRep.positiveAction negationLift) (bifundamentalDoubletFirstRep.positiveAction negationLift) := fun v w => by
  have h : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
  simp only [QuaternionicRepresentation.positiveAction, negationLift, ContinuousLinearMap.mul_apply]
  rw [QuaternionicRepresentation.IsQuaternionicUnitary.inner_quaternionMul_imaginaryUnits_eq_neg h 1, h.inner_groupAction_left, act_star_imaginaryUnitGauge, inner_neg_right, neg_neg]
  congr 1
  have := congrArg (fun L : MatterSpace →L[ℝ] MatterSpace => L w) (h.groupAction_commute_quaternionMul imaginaryUnitGauge (imaginaryUnits 1))
  simpa using this
theorem isAdjointPair_fieldNegationSymmetry : IsAdjointPair fieldNegationSymmetry fieldNegationSymmetry := fun u u' => by
  rw [fieldSpace_inner, fieldSpace_inner]
  simp only [fieldNegationSymmetry_fst, fieldNegationSymmetry_snd, Fin.sum_univ_four]
  simp [inner_neg_left, inner_neg_right, isAdjointPair_gaugeNegationSymmetry _ _, isAdjointPair_positiveAction_negationLift _ _]
theorem isAdjointPair_targetNegationSymmetry [Fact SymbolComplexStructureProperties] : IsAdjointPair deformationNegationSymmetry deformationNegationSymmetry := fun w w' => by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h1, h2, h3, -⟩ := (Fact.out : SymbolComplexStructureProperties)
  have e : deformationNegationSymmetry = ContinuousLinearMap.adjoint (𝕜 := ℝ) quaternionicSymbolAdjoint ∘L fieldNegationSymmetry ∘L quaternionicSymbolAdjoint := by
    calc deformationNegationSymmetry = (ContinuousLinearMap.adjoint (𝕜 := ℝ) quaternionicSymbolAdjoint ∘L quaternionicSymbolAdjoint) ∘L deformationNegationSymmetry := by rw [h3]; rfl
      _ = ContinuousLinearMap.adjoint (𝕜 := ℝ) quaternionicSymbolAdjoint ∘L (quaternionicSymbolAdjoint ∘L deformationNegationSymmetry) := rfl
      _ = ContinuousLinearMap.adjoint (𝕜 := ℝ) quaternionicSymbolAdjoint ∘L fieldNegationSymmetry ∘L quaternionicSymbolAdjoint := by rw [h1]
  rw [e]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_right]
  rw [isAdjointPair_fieldNegationSymmetry]
end
end NegationSymmetryEllipticity
end MonopoleEquations
