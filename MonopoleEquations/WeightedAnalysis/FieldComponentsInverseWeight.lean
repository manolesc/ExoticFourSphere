import MonopoleEquations.WeightedAnalysis.GenericPerturbations
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
open scoped Quaternion Topology RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath
namespace WeightedFieldDecomposition

def connectionEvenComponents : FieldSpace →L[ℝ] GaugeAlgebra × GaugeAlgebra := (connectionComponent 0).prod (connectionComponent 2)
def connectionOddComponents : FieldSpace →L[ℝ] GaugeAlgebra × GaugeAlgebra := (connectionComponent 1).prod (connectionComponent 3)
def matterComponent : FieldSpace →L[ℝ] MatterSpace := spinorComponent
def scaledEvenComponentsEmbedding (a : GaugeFactor 2 2 → ℝ) : GaugeAlgebra × GaugeAlgebra →L[ℝ] FieldSpace :=
  mkFieldCLM ![InfinitesimalGaugeAlgebra.couplingScale a ∘L ContinuousLinearMap.fst ℝ GaugeAlgebra GaugeAlgebra, 0, InfinitesimalGaugeAlgebra.couplingScale a ∘L ContinuousLinearMap.snd ℝ GaugeAlgebra GaugeAlgebra, 0] 0
def scaledOddComponentsEmbedding (a : GaugeFactor 2 2 → ℝ) : GaugeAlgebra × GaugeAlgebra →L[ℝ] FieldSpace :=
  mkFieldCLM ![0, InfinitesimalGaugeAlgebra.couplingScale a ∘L ContinuousLinearMap.fst ℝ GaugeAlgebra GaugeAlgebra, 0, InfinitesimalGaugeAlgebra.couplingScale a ∘L ContinuousLinearMap.snd ℝ GaugeAlgebra GaugeAlgebra] 0
def matterEmbedding : MatterSpace →L[ℝ] FieldSpace := mkFieldCLM 0 (ContinuousLinearMap.id ℝ MatterSpace)
theorem fieldSpace_ext {x y : FieldSpace} (h : ∀ i, x.fst i = y.fst i) (h' : x.snd = y.snd) : x = y := by
  apply WithLp.ofLp_injective; refine Prod.ext ?_ h'; exact PiLp.ext h
theorem connectionEvenComponents_fieldDiagonal (α β γ : ℝ) (w : FieldSpace) : connectionEvenComponents (fieldDiagonal α β γ w) = α • connectionEvenComponents w := rfl
theorem connectionOddComponents_fieldDiagonal (α β γ : ℝ) (w : FieldSpace) : connectionOddComponents (fieldDiagonal α β γ w) = β • connectionOddComponents w := rfl
theorem matterComponent_fieldDiagonal (α β γ : ℝ) (w : FieldSpace) : matterComponent (fieldDiagonal α β γ w) = γ • matterComponent w := rfl
theorem fieldDiagonal_fieldCouplingScale_eq_sum (α β γ : ℝ) (a : GaugeFactor 2 2 → ℝ) (w : FieldSpace) :
    fieldDiagonal α β γ (fieldCouplingScale a w) = α • scaledEvenComponentsEmbedding a (connectionEvenComponents w) + β • scaledOddComponentsEmbedding a (connectionOddComponents w) + γ • matterEmbedding (matterComponent w) := by
  apply fieldSpace_ext
  · intro i; fin_cases i
    · show α • InfinitesimalGaugeAlgebra.couplingScale a (w.fst 0) = α • InfinitesimalGaugeAlgebra.couplingScale a (w.fst 0) + β • (0 : GaugeAlgebra) + γ • (0 : GaugeAlgebra); simp
    · show β • InfinitesimalGaugeAlgebra.couplingScale a (w.fst 1) = α • (0 : GaugeAlgebra) + β • InfinitesimalGaugeAlgebra.couplingScale a (w.fst 1) + γ • (0 : GaugeAlgebra); simp
    · show α • InfinitesimalGaugeAlgebra.couplingScale a (w.fst 2) = α • InfinitesimalGaugeAlgebra.couplingScale a (w.fst 2) + β • (0 : GaugeAlgebra) + γ • (0 : GaugeAlgebra); simp
    · show β • InfinitesimalGaugeAlgebra.couplingScale a (w.fst 3) = α • (0 : GaugeAlgebra) + β • InfinitesimalGaugeAlgebra.couplingScale a (w.fst 3) + γ • (0 : GaugeAlgebra); simp
  · show γ • w.snd = α • (0 : MatterSpace) + β • (0 : MatterSpace) + γ • w.snd; simp
theorem fieldCouplingScale_comp_fieldDiagonal_comm (a : GaugeFactor 2 2 → ℝ) (α β γ : ℝ) : fieldCouplingScale a ∘L fieldDiagonal α β γ = fieldDiagonal α β γ ∘L fieldCouplingScale a := by
  ext1 w; apply fieldSpace_ext
  · intro i; fin_cases i
    · show InfinitesimalGaugeAlgebra.couplingScale a (α • w.fst 0) = α • InfinitesimalGaugeAlgebra.couplingScale a (w.fst 0); exact map_smul _ _ _
    · show InfinitesimalGaugeAlgebra.couplingScale a (β • w.fst 1) = β • InfinitesimalGaugeAlgebra.couplingScale a (w.fst 1); exact map_smul _ _ _
    · show InfinitesimalGaugeAlgebra.couplingScale a (α • w.fst 2) = α • InfinitesimalGaugeAlgebra.couplingScale a (w.fst 2); exact map_smul _ _ _
    · show InfinitesimalGaugeAlgebra.couplingScale a (β • w.fst 3) = β • InfinitesimalGaugeAlgebra.couplingScale a (w.fst 3); exact map_smul _ _ _
  · rfl
theorem fieldCouplingScale_comp (a b : GaugeFactor 2 2 → ℝ) : fieldCouplingScale a ∘L fieldCouplingScale b = fieldCouplingScale (a * b) := by
  ext1 w; apply fieldSpace_ext
  · intro i; exact InfinitesimalGaugeAlgebra.couplingScale_couplingScale a b (w.fst i)
  · rfl
theorem fieldCouplingScale_one : fieldCouplingScale 1 = 1 := by
  ext1 w; apply fieldSpace_ext
  · intro i; exact InfinitesimalGaugeAlgebra.couplingScale_one (w.fst i)
  · rfl
theorem inverse_eq_of_comp_eq_one (f g : FieldSpace →L[ℝ] FieldSpace) (h1 : g ∘L f = 1) (h2 : f ∘L g = 1) : f.inverse = g := by
  have l : Function.LeftInverse g f := fun x => by
    simpa using congrArg (fun L : FieldSpace →L[ℝ] FieldSpace => L x) h1
  have r : Function.RightInverse g f := fun x => by
    simpa using congrArg (fun L : FieldSpace →L[ℝ] FieldSpace => L x) h2
  rw [show f = ((ContinuousLinearEquiv.equivOfInverse f g l r : FieldSpace ≃L[ℝ] FieldSpace) : FieldSpace →L[ℝ] FieldSpace) from rfl,
    ContinuousLinearMap.inverse_equiv]
  rfl

def invWeightOperator (D : CouplingPath) (s : ℝ) (z : ℂ) : FieldSpace →L[ℝ] FieldSpace :=
  fieldDiagonal (D.baseConnectionWeight s z)⁻¹ (D.fiberConnectionWeight s z)⁻¹ (D.spinorWeight s z)⁻¹ ∘L fieldCouplingScale D.invSqrtTwiceCoupling

theorem fieldDiagonal_comp (α β γ α' β' γ' : ℝ) : fieldDiagonal α β γ ∘L fieldDiagonal α' β' γ' = fieldDiagonal (α * α') (β * β') (γ * γ') := by
  ext1 w; apply fieldSpace_ext
  · intro i; fin_cases i
    · show α • (α' • w.fst 0) = (α * α') • w.fst 0; rw [smul_smul]
    · show β • (β' • w.fst 1) = (β * β') • w.fst 1; rw [smul_smul]
    · show α • (α' • w.fst 2) = (α * α') • w.fst 2; rw [smul_smul]
    · show β • (β' • w.fst 3) = (β * β') • w.fst 3; rw [smul_smul]
  · show γ • (γ' • w.snd) = (γ * γ') • w.snd; rw [smul_smul]
theorem fieldDiagonal_one_one_one : fieldDiagonal 1 1 1 = 1 := by
  ext1 w; apply fieldSpace_ext
  · intro i; fin_cases i
    · show (1 : ℝ) • w.fst 0 = w.fst 0; rw [one_smul]
    · show (1 : ℝ) • w.fst 1 = w.fst 1; rw [one_smul]
    · show (1 : ℝ) • w.fst 2 = w.fst 2; rw [one_smul]
    · show (1 : ℝ) • w.fst 3 = w.fst 3; rw [one_smul]
  · show (1 : ℝ) • w.snd = w.snd; rw [one_smul]

theorem comp_one (f : FieldSpace →L[ℝ] FieldSpace) : f ∘L (1 : FieldSpace →L[ℝ] FieldSpace) = f := by ext1 x; rfl
theorem invWeightOperator_isInverse_of_ne_zero (D : CouplingPath) (hSi : D.sqrtTwiceCoupling * D.invSqrtTwiceCoupling = 1) (s : ℝ) (z : ℂ) (ha : D.baseConnectionWeight s z ≠ 0)
    (hh : D.fiberConnectionWeight s z ≠ 0) (hf : D.spinorWeight s z ≠ 0) :
    D.fieldNormalization s z ∘L invWeightOperator D s z = 1 ∧ invWeightOperator D s z ∘L D.fieldNormalization s z = 1 ∧ (D.fieldNormalization s z).inverse = invWeightOperator D s z := by
  have hSi' : D.invSqrtTwiceCoupling * D.sqrtTwiceCoupling = 1 := by rw [mul_comm]; exact hSi
  have e1 : D.fieldNormalization s z ∘L invWeightOperator D s z = 1 := by
    unfold CouplingPath.fieldNormalization invWeightOperator
    rw [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc (fieldCouplingScale D.sqrtTwiceCoupling), fieldCouplingScale_comp_fieldDiagonal_comm,
      ContinuousLinearMap.comp_assoc, fieldCouplingScale_comp, hSi, fieldCouplingScale_one, comp_one, fieldDiagonal_comp,
      mul_inv_cancel₀ ha, mul_inv_cancel₀ hh, mul_inv_cancel₀ hf, fieldDiagonal_one_one_one]
  have e2 : invWeightOperator D s z ∘L D.fieldNormalization s z = 1 := by
    unfold CouplingPath.fieldNormalization invWeightOperator
    rw [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc (fieldCouplingScale D.invSqrtTwiceCoupling), fieldCouplingScale_comp_fieldDiagonal_comm,
      ContinuousLinearMap.comp_assoc, fieldCouplingScale_comp, hSi', fieldCouplingScale_one, comp_one, fieldDiagonal_comp,
      inv_mul_cancel₀ ha, inv_mul_cancel₀ hh, inv_mul_cancel₀ hf, fieldDiagonal_one_one_one]
  exact ⟨e1, e2, inverse_eq_of_comp_eq_one _ _ e2 e1⟩

def clampUnitInterval (s : ℝ) : ℝ := max 0 (min s 1)
theorem abs_clampUnitInterval_le_one (s : ℝ) : |clampUnitInterval s| ≤ 1 := by
  unfold clampUnitInterval; rw [abs_le]; constructor
  · linarith [le_max_left 0 (min s 1)]
  · exact max_le (by norm_num) (min_le_right _ _)
theorem smoothTransition_clampUnitInterval (s : ℝ) : Real.smoothTransition (clampUnitInterval s) = Real.smoothTransition s := by
  unfold clampUnitInterval
  rcases le_total s 0 with h | h
  · rw [max_eq_left (le_trans (min_le_left _ _) h), Real.smoothTransition.zero_of_nonpos le_rfl,
      Real.smoothTransition.zero_of_nonpos h]
  rcases le_total 1 s with h' | h'
  · rw [min_eq_right h', max_eq_right zero_le_one, Real.smoothTransition.one_of_one_le le_rfl,
      Real.smoothTransition.one_of_one_le h']
  · rw [min_eq_left h', max_eq_right h]
theorem tauAt_clampUnitInterval (D : CouplingPath) (s : ℝ) : D.path.tauAt (clampUnitInterval s) = D.path.tauAt s := by
  unfold ParameterPath.tauAt; rw [smoothTransition_clampUnitInterval]
theorem weights_clampUnitInterval (D : CouplingPath) (s : ℝ) : D.baseConnectionWeight (clampUnitInterval s) = D.baseConnectionWeight s ∧ D.fiberConnectionWeight (clampUnitInterval s) = D.fiberConnectionWeight s ∧ D.spinorWeight (clampUnitInterval s) = D.spinorWeight s := by
  refine ⟨?_, ?_, ?_⟩ <;> funext z <;> simp only [CouplingPath.baseConnectionWeight, CouplingPath.fiberConnectionWeight, CouplingPath.spinorWeight, CouplingPath.commonWeight, CouplingPath.coneExponentAt, tauAt_clampUnitInterval]
end WeightedFieldDecomposition
end MonopoleEquations
