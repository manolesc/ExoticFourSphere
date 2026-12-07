import MonopoleEquations.WeightedAnalysis.ModelCoefficientProperties
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentation
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentations
import MonopoleEquations.SectionSpacesAndFibreAlgebras.FibreAlgebraContinuousLinear
open scoped Quaternion RealInnerProductSpace
noncomputable section
namespace MonopoleEquations.SymbolComplexStructure
open PlanarFieldEquations ModelDeformationComplex

theorem fieldSpace_ext {u v : FieldSpace} (h1 : ∀ i, u.fst i = v.fst i) (h2 : u.snd = v.snd) : u = v := by
  have ha : u.fst = v.fst := PiLp.ext h1
  exact (WithLp.ext_iff 2).2 (Prod.ext ha h2)
theorem deformationTarget_ext {u v : DeformationTarget} (h0 : u.fst.fst = v.fst.fst) (h1 : ∀ i, u.fst.snd i = v.fst.snd i) (h2 : u.snd = v.snd) : u = v := by
  have ha : u.fst.snd = v.fst.snd := PiLp.ext h1
  exact (WithLp.ext_iff 2).2 (Prod.ext ((WithLp.ext_iff 2).2 (Prod.ext h0 ha)) h2)

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
@[simp] theorem mkFieldCLM_apply_fst (a : Fin 4 → A →L[ℝ] GaugeAlgebra) (φ : A →L[ℝ] MatterSpace) (x : A) (i : Fin 4) :
    (mkFieldCLM a φ x).fst i = a i x := rfl
@[simp] theorem mkFieldCLM_apply_snd (a : Fin 4 → A →L[ℝ] GaugeAlgebra) (φ : A →L[ℝ] MatterSpace) (x : A) :
    (mkFieldCLM a φ x).snd = φ x := rfl
@[simp] theorem mkDeformationCLM_apply_gauge (m : A →L[ℝ] GaugeAlgebra) (y : Fin 3 → A →L[ℝ] GaugeAlgebra) (φ : A →L[ℝ] MatterSpace) (x : A) :
    (mkDeformationCLM m y φ x).fst.fst = m x := rfl
@[simp] theorem mkDeformationCLM_apply_equation (m : A →L[ℝ] GaugeAlgebra) (y : Fin 3 → A →L[ℝ] GaugeAlgebra) (φ : A →L[ℝ] MatterSpace) (x : A) (k : Fin 3) :
    (mkDeformationCLM m y φ x).fst.snd k = y k x := rfl
@[simp] theorem mkDeformationCLM_apply_spinor (m : A →L[ℝ] GaugeAlgebra) (y : Fin 3 → A →L[ℝ] GaugeAlgebra) (φ : A →L[ℝ] MatterSpace) (x : A) :
    (mkDeformationCLM m y φ x).snd = φ x := rfl
@[simp] theorem mkEquationCLM_apply_fst (y : Fin 3 → A →L[ℝ] GaugeAlgebra) (φ : A →L[ℝ] MatterSpace) (x : A) (k : Fin 3) :
    (mkEquationCLM y φ x).fst k = y k x := rfl
@[simp] theorem mkEquationCLM_apply_snd (y : Fin 3 → A →L[ℝ] GaugeAlgebra) (φ : A →L[ℝ] MatterSpace) (x : A) :
    (mkEquationCLM y φ x).snd = φ x := rfl
end
@[simp] theorem connectionComponent_apply (i : Fin 4) (u : FieldSpace) : connectionComponent i u = u.fst i := rfl
@[simp] theorem spinorComponent_apply (u : FieldSpace) : spinorComponent u = u.snd := rfl
@[simp] theorem equationComponent_apply (k : Fin 3) (y : EquationSpace) : equationComponent k y = y.fst k := rfl
@[simp] theorem equationSpinorComponent_apply (y : EquationSpace) : equationSpinorComponent y = y.snd := rfl
@[simp] theorem deformationGaugeProj_apply (w : DeformationTarget) : deformationGaugeProj w = w.fst.fst := rfl
@[simp] theorem deformationEquationProj_fst (w : DeformationTarget) (k : Fin 3) : (deformationEquationProj w).fst k = w.fst.snd k := rfl
@[simp] theorem deformationEquationProj_snd (w : DeformationTarget) : (deformationEquationProj w).snd = w.snd := rfl
@[simp] theorem deformationGaugeIncl_gauge (ξ : GaugeAlgebra) : (deformationGaugeIncl ξ).fst.fst = ξ := rfl
@[simp] theorem deformationGaugeIncl_equation (ξ : GaugeAlgebra) (k : Fin 3) : (deformationGaugeIncl ξ).fst.snd k = 0 := rfl
@[simp] theorem deformationGaugeIncl_spinor (ξ : GaugeAlgebra) : (deformationGaugeIncl ξ).snd = 0 := rfl
@[simp] theorem deformationEquationIncl_gauge (y : EquationSpace) : (deformationEquationIncl y).fst.fst = 0 := rfl
@[simp] theorem deformationEquationIncl_equation (y : EquationSpace) (k : Fin 3) : (deformationEquationIncl y).fst.snd k = y.fst k := rfl
@[simp] theorem deformationEquationIncl_spinor (y : EquationSpace) : (deformationEquationIncl y).snd = y.snd := rfl
@[simp] theorem fieldSpace_add_fst (u v : FieldSpace) (i : Fin 4) : (u + v).fst i = u.fst i + v.fst i := rfl
@[simp] theorem fieldSpace_add_snd (u v : FieldSpace) : (u + v).snd = u.snd + v.snd := rfl
@[simp] theorem fieldSpace_neg_fst (u : FieldSpace) (i : Fin 4) : (-u).fst i = -u.fst i := rfl
@[simp] theorem fieldSpace_neg_snd (u : FieldSpace) : (-u).snd = -u.snd := rfl
@[simp] theorem deformationTarget_add_gauge (u v : DeformationTarget) : (u + v).fst.fst = u.fst.fst + v.fst.fst := rfl
@[simp] theorem deformationTarget_add_equation (u v : DeformationTarget) (k : Fin 3) : (u + v).fst.snd k = u.fst.snd k + v.fst.snd k := rfl
@[simp] theorem deformationTarget_add_spinor (u v : DeformationTarget) : (u + v).snd = u.snd + v.snd := rfl
@[simp] theorem deformationTarget_neg_gauge (u : DeformationTarget) : (-u).fst.fst = -u.fst.fst := rfl
@[simp] theorem deformationTarget_neg_equation (u : DeformationTarget) (k : Fin 3) : (-u).fst.snd k = -u.fst.snd k := rfl
@[simp] theorem deformationTarget_neg_spinor (u : DeformationTarget) : (-u).snd = -u.snd := rfl
@[simp] theorem fieldSpace_one_apply (u : FieldSpace) : (1 : FieldSpace →L[ℝ] FieldSpace) u = u := rfl

theorem bifundamentalDoubletFirstRep_isQuaternionicUnitary : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := isQuaternionicUnitary_bifundamentalDoubletFirstRep

theorem imaginaryUnits_mul (a b : Fin 3) : imaginaryUnits a * imaginaryUnits b = (if a = b then quaternionMk (-1) 0 0 0 else
    quaternionMk 0 (if a = 1 ∧ b = 2 then 1 else if a = 2 ∧ b = 1 then -1 else 0)
      (if a = 2 ∧ b = 0 then 1 else if a = 0 ∧ b = 2 then -1 else 0)
      (if a = 0 ∧ b = 1 then 1 else if a = 1 ∧ b = 0 then -1 else 0)) := by
  fin_cases a <;> fin_cases b <;> ext <;> simp [imaginaryUnits]

theorem imaginaryUnitAction_apply_imaginaryUnitAction (a b : Fin 3) (v : MatterSpace) : imaginaryUnitAction a (imaginaryUnitAction b v) = bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits a * imaginaryUnits b) v := by
  simp only [imaginaryUnitAction, bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_mul, ContinuousLinearMap.mul_apply]
theorem quaternionMul_neg_one (v : MatterSpace) : bifundamentalDoubletFirstRep.quaternionMul (quaternionMk (-1) 0 0 0) v = -v := by
  have e : quaternionMk (-1) 0 0 0 = -1 := by ext <;> simp
  rw [e, map_neg, bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_one]; rfl
@[simp] theorem imaginaryUnitAction_one_apply_self (v : MatterSpace) : imaginaryUnitAction 1 (imaginaryUnitAction 1 v) = -v := by
  rw [imaginaryUnitAction_apply_imaginaryUnitAction, imaginaryUnits_mul]; simpa using quaternionMul_neg_one v
@[simp] theorem imaginaryUnitAction_zero_apply_self (v : MatterSpace) : imaginaryUnitAction 0 (imaginaryUnitAction 0 v) = -v := by
  rw [imaginaryUnitAction_apply_imaginaryUnitAction, imaginaryUnits_mul]; simpa using quaternionMul_neg_one v
theorem imaginaryUnitAction_zero_one_anticomm (v : MatterSpace) : imaginaryUnitAction 0 (imaginaryUnitAction 1 v) = -imaginaryUnitAction 1 (imaginaryUnitAction 0 v) := by
  rw [imaginaryUnitAction_apply_imaginaryUnitAction, imaginaryUnitAction_apply_imaginaryUnitAction, imaginaryUnits_mul, imaginaryUnits_mul]
  have e : quaternionMk 0 0 0 (-1) = -quaternionMk 0 0 0 1 := by ext <;> simp
  simp [e, map_neg]
theorem inner_imaginaryUnitAction_left (k : Fin 3) (v w : MatterSpace) : ⟪imaginaryUnitAction k v, w⟫ = -⟪v, imaginaryUnitAction k w⟫ := bifundamentalDoubletFirstRep_isQuaternionicUnitary.inner_quaternionMul_imaginaryUnits_eq_neg k v w
@[simp] theorem gaugeAction_imaginaryUnitAction (ξ : GaugeAlgebra) (k : Fin 3) (v : MatterSpace) : infinitesimalRepresentation ξ (imaginaryUnitAction k v) = imaginaryUnitAction k (infinitesimalRepresentation ξ v) :=
  QuaternionicActionDerivative.infinitesimalAction_quaternionMul_apply bifundamentalDoubletFirstRep_isQuaternionicUnitary ξ _ v
theorem inner_gaugeAction_left (ξ : GaugeAlgebra) (v w : MatterSpace) : ⟪infinitesimalRepresentation ξ v, w⟫ = -⟪v, infinitesimalRepresentation ξ w⟫ := bifundamentalDoubletFirstRep_isQuaternionicUnitary.inner_infinitesimalAction_eq_neg ξ v w
theorem groupAction_imaginaryUnitAction (g : GaugeAmbientAlgebra 2 2) (k : Fin 3) (v : MatterSpace) : bifundamentalDoubletFirstRep.groupAction g (imaginaryUnitAction k v) = imaginaryUnitAction k (bifundamentalDoubletFirstRep.groupAction g v) := by
  have := congrArg (fun L => L v) (bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_commute_quaternionMul g (imaginaryUnits k)); simpa [imaginaryUnitAction] using this

variable [hF : Fact FieldComponentProperties] [hA : Fact FrameChangeActionProperties]
theorem positiveAction_negationLift_eq (v : MatterSpace) : bifundamentalDoubletFirstRep.positiveAction negationLift v = imaginaryUnitAction 1 (bifundamentalDoubletFirstRep.groupAction imaginaryUnitGauge v) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hF.out
  rw [h]; rfl
@[simp] theorem positiveAction_negationLift_imaginaryUnitAction_one (v : MatterSpace) : bifundamentalDoubletFirstRep.positiveAction negationLift (imaginaryUnitAction 1 v) = imaginaryUnitAction 1 (bifundamentalDoubletFirstRep.positiveAction negationLift v) := by
  rw [positiveAction_negationLift_eq, positiveAction_negationLift_eq, groupAction_imaginaryUnitAction]
@[simp] theorem positiveAction_negationLift_imaginaryUnitAction_zero (v : MatterSpace) : bifundamentalDoubletFirstRep.positiveAction negationLift (imaginaryUnitAction 0 v) = -imaginaryUnitAction 0 (bifundamentalDoubletFirstRep.positiveAction negationLift v) := by
  rw [positiveAction_negationLift_eq, positiveAction_negationLift_eq, groupAction_imaginaryUnitAction, imaginaryUnitAction_zero_one_anticomm]; simp
@[simp] theorem fieldNegationSymmetry_fst_zero (u : FieldSpace) : (fieldNegationSymmetry u).fst 0 = -gaugeNegationSymmetry (u.fst 0) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hF.out
  rw [h]; rfl
@[simp] theorem fieldNegationSymmetry_fst_one (u : FieldSpace) : (fieldNegationSymmetry u).fst 1 = gaugeNegationSymmetry (u.fst 1) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hF.out
  rw [h]; rfl
@[simp] theorem fieldNegationSymmetry_fst_two (u : FieldSpace) : (fieldNegationSymmetry u).fst 2 = -gaugeNegationSymmetry (u.fst 2) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hF.out
  rw [h]; rfl
@[simp] theorem fieldNegationSymmetry_fst_three (u : FieldSpace) : (fieldNegationSymmetry u).fst 3 = gaugeNegationSymmetry (u.fst 3) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hF.out
  rw [h]; rfl
@[simp] theorem fieldNegationSymmetry_snd (u : FieldSpace) : (fieldNegationSymmetry u).snd = bifundamentalDoubletFirstRep.positiveAction negationLift u.snd := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hF.out
  rw [h]; rfl
@[simp] theorem equationNegationSymmetry_fst_zero (y : EquationSpace) : (equationNegationSymmetry y).fst 0 = -gaugeNegationSymmetry (y.fst 0) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hF.out
  exact (h y).1
@[simp] theorem equationNegationSymmetry_fst_one (y : EquationSpace) : (equationNegationSymmetry y).fst 1 = gaugeNegationSymmetry (y.fst 1) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hF.out
  exact (h y).2.1
@[simp] theorem equationNegationSymmetry_fst_two (y : EquationSpace) : (equationNegationSymmetry y).fst 2 = -gaugeNegationSymmetry (y.fst 2) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hF.out
  exact (h y).2.2.1
@[simp] theorem equationNegationSymmetry_snd (y : EquationSpace) : (equationNegationSymmetry y).snd = -bifundamentalDoubletFirstRep.positiveAction negationLift y.snd := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hF.out
  exact (h y).2.2.2
@[simp] theorem deformationNegationSymmetry_fst_fst (w : DeformationTarget) : (deformationNegationSymmetry w).fst.fst = gaugeNegationSymmetry w.fst.fst := by
  simp [deformationNegationSymmetry]
@[simp] theorem deformationNegationSymmetry_fst_snd_zero (w : DeformationTarget) : (deformationNegationSymmetry w).fst.snd 0 = -gaugeNegationSymmetry (w.fst.snd 0) := by
  have := equationNegationSymmetry_fst_zero (deformationEquationProj w); simp [deformationNegationSymmetry, this]
@[simp] theorem deformationNegationSymmetry_fst_snd_one (w : DeformationTarget) : (deformationNegationSymmetry w).fst.snd 1 = gaugeNegationSymmetry (w.fst.snd 1) := by
  have := equationNegationSymmetry_fst_one (deformationEquationProj w); simp [deformationNegationSymmetry, this]
@[simp] theorem deformationNegationSymmetry_fst_snd_two (w : DeformationTarget) : (deformationNegationSymmetry w).fst.snd 2 = -gaugeNegationSymmetry (w.fst.snd 2) := by
  have := equationNegationSymmetry_fst_two (deformationEquationProj w); simp [deformationNegationSymmetry, this]
@[simp] theorem deformationNegationSymmetry_snd (w : DeformationTarget) : (deformationNegationSymmetry w).snd = -bifundamentalDoubletFirstRep.positiveAction negationLift w.snd := by
  have := equationNegationSymmetry_snd (deformationEquationProj w); simp [deformationNegationSymmetry, this]
theorem inner_fieldSpace_eq_sum (u u' : FieldSpace) : ⟪u, u'⟫ = ∑ i, ⟪u.fst i, u'.fst i⟫ + ⟪u.snd, u'.snd⟫ := by
  obtain ⟨-, -, h, -⟩ := hF.out; exact h u u'
theorem inner_deformationTarget_eq_sum (w w' : DeformationTarget) : ⟪w, w'⟫ = ⟪w.fst.fst, w'.fst.fst⟫ + ∑ k, ⟪w.fst.snd k, w'.fst.snd k⟫ +
    ⟪w.snd, w'.snd⟫ := by
  obtain ⟨-, -, -, h, h', -⟩ := hF.out
  rw [h', h]; simp [add_assoc]
theorem imaginaryUnitGauge_mem_unitary : imaginaryUnitGauge ∈ unitary (GaugeAmbientAlgebra 2 2) := by
  obtain ⟨-, -, -, -, -, -, -, -, h, -⟩ := hA.out; exact h
theorem gaugeNegationSymmetry_bracket (ξ η : GaugeAlgebra) : gaugeNegationSymmetry (InfinitesimalGaugeAlgebra.bracket ξ η) = InfinitesimalGaugeAlgebra.bracket (gaugeNegationSymmetry ξ) (gaugeNegationSymmetry η) := InfinitesimalGaugeAlgebra.adjointAction_bracket_of_mem_unitary (imaginaryUnitGauge_mem_unitary) ξ η
theorem positiveAction_negationLift_gaugeAction (ξ : GaugeAlgebra) (v : MatterSpace) : bifundamentalDoubletFirstRep.positiveAction negationLift (infinitesimalRepresentation ξ v) = infinitesimalRepresentation (gaugeNegationSymmetry ξ) (bifundamentalDoubletFirstRep.positiveAction negationLift v) := by
  have := congrArg (fun L => L v) (bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_mul_infinitesimalAction (imaginaryUnitGauge_mem_unitary) ξ)
  simp only [ContinuousLinearMap.mul_apply] at this
  rw [positiveAction_negationLift_eq, positiveAction_negationLift_eq, this, gaugeAction_imaginaryUnitAction]; rfl
end MonopoleEquations.SymbolComplexStructure
