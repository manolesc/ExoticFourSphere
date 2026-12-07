import MonopoleEquations.WeightedAnalysis.CircleFluxEstimates
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentation
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentations
open scoped Quaternion Topology RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace DeformationBlockOperators
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex

theorem star_imaginaryUnitGauge_conj (x : GaugeAmbientAlgebra 2 2) : star imaginaryUnitGauge * x * star (star imaginaryUnitGauge) = imaginaryUnitGauge * x * star imaginaryUnitGauge := by
  refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
  · fin_cases a <;> simp [imaginaryUnitGauge, star_imaginaryUnits]
  · simp [imaginaryUnitGauge]

theorem isAdjointPair_gaugeNegationSymmetry_self : IsAdjointPair gaugeNegationSymmetry gaugeNegationSymmetry := fun v w => by
  simp only [gaugeNegationSymmetry]
  rw [InfinitesimalGaugeAlgebra.inner_adjointAction_eq_inner_star]
  congr 1
  rw [GaugeAlgebraBracketFormulas.adjointAction_def, GaugeAlgebraBracketFormulas.adjointAction_def, star_imaginaryUnitGauge_conj]

theorem blockDiagonal_star_imaginaryUnitGauge_eq_neg (i j : BifundamentalIndex ⊕ Fin 2) :
    blockDiagonal (bifundamentalMatrix ((star imaginaryUnitGauge).1 0) ((star imaginaryUnitGauge).1 1) ((star imaginaryUnitGauge).2 0)) (doubletMatrix ((star imaginaryUnitGauge).1 0) ((star imaginaryUnitGauge).2 1)) i j =
      -blockDiagonal (bifundamentalMatrix (imaginaryUnitGauge.1 0) (imaginaryUnitGauge.1 1) (imaginaryUnitGauge.2 0)) (doubletMatrix (imaginaryUnitGauge.1 0) (imaginaryUnitGauge.2 1)) i j := by
  rcases i with i | i <;> rcases j with j | j <;> simp [blockDiagonal, bifundamentalMatrix, doubletMatrix, imaginaryUnitGauge, conjImMatrix, star_imaginaryUnits]

theorem groupAction_star_imaginaryUnitGauge (v : MatterSpace) : bifundamentalDoubletFirstRep.groupAction (star imaginaryUnitGauge) v = -bifundamentalDoubletFirstRep.groupAction imaginaryUnitGauge v := by
  apply PiLp.ext; intro i
  show (∑ j, v j * _) = -(∑ j, v j * _)
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [blockDiagonal_star_imaginaryUnitGauge_eq_neg, mul_neg]

theorem isAdjointPair_positiveAction_negationLift : IsAdjointPair (bifundamentalDoubletFirstRep.positiveAction negationLift) (bifundamentalDoubletFirstRep.positiveAction negationLift) := fun v w => by
  have h : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
  simp only [QuaternionicRepresentation.positiveAction, negationLift, ContinuousLinearMap.mul_apply]
  rw [QuaternionicRepresentation.IsQuaternionicUnitary.inner_quaternionMul_imaginaryUnits_eq_neg h 1, h.inner_groupAction_left, groupAction_star_imaginaryUnitGauge, inner_neg_right, neg_neg]
  congr 1
  have := congrArg (fun L : MatterSpace →L[ℝ] MatterSpace => L w) (h.groupAction_commute_quaternionMul imaginaryUnitGauge (imaginaryUnits 1))
  simpa using this

section
variable [Fact FieldComponentProperties]

theorem isAdjointPair_equationNegationSymmetry : IsAdjointPair equationNegationSymmetry equationNegationSymmetry := fun y y' => by
  obtain ⟨-, -, -, h4, -, -, -, -, -, -, -, -, -, -, -, -, -, h18, -⟩ := (Fact.out : FieldComponentProperties)
  rw [h4, h4, Fin.sum_univ_three, Fin.sum_univ_three, (h18 y).1, (h18 y).2.1, (h18 y).2.2.1, (h18 y).2.2.2,
    (h18 y').1, (h18 y').2.1, (h18 y').2.2.1, (h18 y').2.2.2]
  simp only [inner_neg_left, inner_neg_right, isAdjointPair_gaugeNegationSymmetry_self _ _, isAdjointPair_positiveAction_negationLift _ _]

theorem isAdjointPair_fieldNegationSymmetry : IsAdjointPair fieldNegationSymmetry fieldNegationSymmetry := fun u u' => by
  obtain ⟨h1, -, h3, -, -, -, -, -, -, -, -, -, -, -, -, -, h17, -⟩ := (Fact.out : FieldComponentProperties)
  rw [h3, h3, h17, h17]
  simp only [(h1 _ _ _).1, (h1 _ _ 0).2, Fin.sum_univ_four]
  simp [inner_neg_left, inner_neg_right, isAdjointPair_gaugeNegationSymmetry_self _ _, isAdjointPair_positiveAction_negationLift _ _]

theorem isAdjointPair_deformationNegationSymmetry : IsAdjointPair deformationNegationSymmetry deformationNegationSymmetry := fun w w' => by
  obtain ⟨-, -, -, -, -, h6, h7, -⟩ := (Fact.out : FieldComponentProperties)
  simp only [deformationNegationSymmetry, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, inner_add_left, inner_add_right]
  rw [h6, h7, isAdjointPair_gaugeNegationSymmetry_self, isAdjointPair_equationNegationSymmetry, ← real_inner_comm w (deformationGaugeIncl _), ← real_inner_comm w (deformationEquationIncl _), h6, h7,
    real_inner_comm (deformationGaugeProj w), real_inner_comm (deformationEquationProj w)]
end

section
variable {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [CompleteSpace A]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]

theorem neg_mem_puncturedPlane {z : ℂ} (hz : z ∈ originComplement) : -z ∈ originComplement := by
  simpa [originComplement] using hz

theorem adjoint_comp_eq_comp_adjoint_neg {σ : A →L[ℝ] A} {σ' : B →L[ℝ] B} (hσ : IsAdjointPair σ σ) (hσ' : IsAdjointPair σ' σ') (F : ℂ → A →L[ℝ] B)
    (h : ∀ z ∈ originComplement, F z ∘L σ = σ' ∘L F (-z)) {z : ℂ} (hz : z ∈ originComplement) :
    ContinuousLinearMap.adjoint (F z) ∘L σ' = σ ∘L ContinuousLinearMap.adjoint (F (-z)) := by
  ext v
  refine ext_inner_right ℝ fun w => ?_
  have h2 := congrArg (fun L : A →L[ℝ] B => L w) (h (-z) (neg_mem_puncturedPlane hz))
  simp only [ContinuousLinearMap.comp_apply, neg_neg] at h2
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
  rw [hσ, ContinuousLinearMap.adjoint_inner_left, h2, hσ']
end

end DeformationBlockOperators
end MonopoleEquations
