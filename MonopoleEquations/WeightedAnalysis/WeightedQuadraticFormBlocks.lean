import MonopoleEquations.WeightedAnalysis.WeightedQuadraticFormWeights
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations.WeightedQuadraticForm
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

def stdBasisTriple (i : Fin 3) : ℝ × ℝ × ℝ := ![(1, 0, 0), (0, 1, 0), (0, 0, 1)] i
def scaledFieldBlock (D : CouplingPath) (i : Fin 3) : FieldSpace →L[ℝ] FieldSpace := fieldDiagonal (stdBasisTriple i).1 (stdBasisTriple i).2.1 (stdBasisTriple i).2.2 ∘L fieldCouplingScale D.sqrtTwiceCoupling
def scaledEquationBlock (D : CouplingPath) (k : Fin 3) : EquationSpace →L[ℝ] EquationSpace := equationDiagonal (stdBasisTriple k).1 (stdBasisTriple k).2.1 (stdBasisTriple k).2.2 ∘L equationCouplingScale D.invSqrtTwiceCoupling
theorem triple_eq_sum_smul_stdBasisTriple (a b c : ℝ) : (a, b, c) = ∑ i, (![a, b, c] i) • stdBasisTriple i := by
  simp [Fin.sum_univ_three, stdBasisTriple]
theorem fieldNormalization_eq_sum (hL : ∃ L : ℝ × ℝ × ℝ →L[ℝ] FieldSpace →L[ℝ] FieldSpace, ∀ q, L q = fieldDiagonal q.1 q.2.1 q.2.2)
    (D : CouplingPath) (s : ℝ) (z : ℂ) : D.fieldNormalization s z = ∑ i, weightComponent D i s z • scaledFieldBlock D i := by
  obtain ⟨L, hL⟩ := hL
  have h1 : D.fieldNormalization s z = L (D.baseConnectionWeight s z, D.fiberConnectionWeight s z, D.spinorWeight s z) ∘L fieldCouplingScale D.sqrtTwiceCoupling := by rw [hL]; rfl
  have hP : ∀ i, scaledFieldBlock D i = L (stdBasisTriple i) ∘L fieldCouplingScale D.sqrtTwiceCoupling := fun i => by rw [hL]; rfl
  rw [h1, triple_eq_sum_smul_stdBasisTriple, map_sum]
  ext1 u
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_sum', Finset.sum_apply, map_smul,
    ContinuousLinearMap.coe_smul', Pi.smul_apply, hP]
  rfl
theorem equationNormalization_eq_sum (hL : ∃ L : ℝ × ℝ × ℝ →L[ℝ] EquationSpace →L[ℝ] EquationSpace, ∀ q, L q = equationDiagonal q.1 q.2.1 q.2.2)
    (D : CouplingPath) (s : ℝ) (z : ℂ) : D.equationNormalization s z = ∑ k, dualWeightComponent D k s z • scaledEquationBlock D k := by
  obtain ⟨L, hL⟩ := hL
  have h1 : D.equationNormalization s z = L (D.baseConnectionDualWeight s z, D.fiberConnectionDualWeight s z, D.spinorDualWeight s z) ∘L equationCouplingScale D.invSqrtTwiceCoupling := by rw [hL]; rfl
  have hP : ∀ k, scaledEquationBlock D k = L (stdBasisTriple k) ∘L equationCouplingScale D.invSqrtTwiceCoupling := fun k => by rw [hL]; rfl
  rw [h1, triple_eq_sum_smul_stdBasisTriple, map_sum]
  ext1 u
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_sum', Finset.sum_apply, map_smul,
    ContinuousLinearMap.coe_smul', Pi.smul_apply, hP]
  rfl
def quadraticBilinear : (GaugeFactor 2 2 → ℝ) → FieldSpace →L[ℝ] FieldSpace →L[ℝ] EquationSpace :=
  ((fibreAlgebraOperationsContinuousLinear_holds 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_isQuaternionicUnitary).2.2.2.2.2.2.2.2.2.2.2.1).choose
theorem contDiff_quadraticBilinear_and_apply : ContDiff ℝ ∞ quadraticBilinear ∧ ∀ c u v, quadraticBilinear c u v = bifundamentalDoubletFirstRep.equationQuadraticPart c u v :=
  ((fibreAlgebraOperationsContinuousLinear_holds 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_isQuaternionicUnitary).2.2.2.2.2.2.2.2.2.2.2.1).choose_spec
def gaugeFixingBilinear (D : CouplingPath) : FieldSpace →L[ℝ] FieldSpace →L[ℝ] GaugeAlgebra := (exists_continuousBilinear_eq_gaugeFixingQuadratic D).choose
theorem gaugeFixingBilinear_apply (D : CouplingPath) (u v : FieldSpace) : gaugeFixingBilinear D u v = D.gaugeFixingQuadratic u v := (exists_continuousBilinear_eq_gaugeFixingQuadratic D).choose_spec u v
def blockQuadraticBilinear (D : CouplingPath) (k i j : Fin 3) : FieldSpace →L[ℝ] FieldSpace →L[ℝ] EquationSpace :=
  (ContinuousLinearMap.compL ℝ FieldSpace EquationSpace EquationSpace (scaledEquationBlock D k)).comp ((quadraticBilinear D.couplings).bilinearComp (scaledFieldBlock D i) (scaledFieldBlock D j))
def blockGaugeFixingBilinear (D : CouplingPath) (i j : Fin 3) : FieldSpace →L[ℝ] FieldSpace →L[ℝ] GaugeAlgebra :=
  (ContinuousLinearMap.compL ℝ FieldSpace GaugeAlgebra GaugeAlgebra (InfinitesimalGaugeAlgebra.couplingScale D.invSqrtTwiceCoupling)).comp ((gaugeFixingBilinear D).bilinearComp (scaledFieldBlock D i) (scaledFieldBlock D j))
theorem blockQuadraticBilinear_apply (D : CouplingPath) (k i j : Fin 3) (u v : FieldSpace) :
    blockQuadraticBilinear D k i j u v = scaledEquationBlock D k (bifundamentalDoubletFirstRep.equationQuadraticPart D.couplings (scaledFieldBlock D i u) (scaledFieldBlock D j v)) := by
  simp [blockQuadraticBilinear, contDiff_quadraticBilinear_and_apply.2]
theorem blockQuadraticBilinear_eq_zero_of_exceptionalIndexTriple (D : CouplingPath) (k i j : Fin 3) (hb : ExceptionalIndexTriple k i j) : blockQuadraticBilinear D k i j = 0 := by
  ext1 u; ext1 v
  rw [blockQuadraticBilinear_apply]
  rcases hb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  · apply equationSpace_ext
    · intro k; fin_cases k <;> simp [scaledEquationBlock, scaledFieldBlock, stdBasisTriple, equationDiagonal, fieldDiagonal, equationCouplingScale, fieldCouplingScale, bifundamentalDoubletFirstRep_equationQuadraticPart_fst]
    · simp [scaledEquationBlock, scaledFieldBlock, stdBasisTriple, equationDiagonal, fieldDiagonal, equationCouplingScale, fieldCouplingScale, equationQuadraticPart_snd]
end MonopoleEquations.WeightedQuadraticForm
