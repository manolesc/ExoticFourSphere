import MonopoleEquations.WeightedAnalysis.ModelCoefficientProperties
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations.FibreMassTerm
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem bifundamentalDoubletFirstRep_isQuaternionicUnitary : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := MonopoleEquations.QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary

section
variable {A W W' : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W'] [InnerProductSpace ℝ W']
@[simp] theorem orthogonalSumProd_fst (f : A →L[ℝ] W) (g : A →L[ℝ] W') (a : A) : (orthogonalSumProd f g a).fst = f a := rfl
@[simp] theorem orthogonalSumProd_snd (f : A →L[ℝ] W) (g : A →L[ℝ] W') (a : A) : (orthogonalSumProd f g a).snd = g a := rfl
theorem orthogonalSum_ext {x y : OrthogonalSum W W'} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y :=
  WithLp.ofLp_injective _ (Prod.ext h1 h2)
theorem orthogonalSum_inner (x y : OrthogonalSum W W') : ⟪x, y⟫ = ⟪x.fst, y.fst⟫ + ⟪x.snd, y.snd⟫ :=
  WithLp.prod_inner_apply x y
end

@[simp] theorem connectionComponent_apply (i : Fin 4) (u : FieldSpace) : connectionComponent i u = u.fst i := rfl
@[simp] theorem spinorComponent_apply (u : FieldSpace) : spinorComponent u = u.snd := rfl
@[simp] theorem equationComponent_apply (k : Fin 3) (y : EquationSpace) : equationComponent k y = y.fst k := rfl
@[simp] theorem equationSpinorComponent_apply (y : EquationSpace) : equationSpinorComponent y = y.snd := rfl
@[simp] theorem deformationGaugeProj_apply (w : DeformationTarget) : deformationGaugeProj w = w.fst.fst := rfl
@[simp] theorem deformationEquationProj_fst (w : DeformationTarget) (k : Fin 3) : (deformationEquationProj w).fst k = w.fst.snd k := rfl
@[simp] theorem deformationEquationProj_snd (w : DeformationTarget) : (deformationEquationProj w).snd = w.snd := rfl
section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
@[simp] theorem mkFieldCLM_fst (a : Fin 4 → A →L[ℝ] GaugeAlgebra) (φ : A →L[ℝ] MatterSpace) (x : A) (i : Fin 4) :
    (mkFieldCLM a φ x).fst i = a i x := rfl
@[simp] theorem mkFieldCLM_snd (a : Fin 4 → A →L[ℝ] GaugeAlgebra) (φ : A →L[ℝ] MatterSpace) (x : A) :
    (mkFieldCLM a φ x).snd = φ x := rfl
@[simp] theorem mkEquationCLM_fst (y : Fin 3 → A →L[ℝ] GaugeAlgebra) (φ : A →L[ℝ] MatterSpace) (x : A) (k : Fin 3) :
    (mkEquationCLM y φ x).fst k = y k x := rfl
@[simp] theorem mkEquationCLM_snd (y : Fin 3 → A →L[ℝ] GaugeAlgebra) (φ : A →L[ℝ] MatterSpace) (x : A) :
    (mkEquationCLM y φ x).snd = φ x := rfl
@[simp] theorem mkDeformationCLM_fst_fst (m : A →L[ℝ] GaugeAlgebra) (y : Fin 3 → A →L[ℝ] GaugeAlgebra) (φ : A →L[ℝ] MatterSpace) (x : A) :
    (mkDeformationCLM m y φ x).fst.fst = m x := rfl
@[simp] theorem mkDeformationCLM_fst_snd (m : A →L[ℝ] GaugeAlgebra) (y : Fin 3 → A →L[ℝ] GaugeAlgebra) (φ : A →L[ℝ] MatterSpace) (x : A)
    (k : Fin 3) : (mkDeformationCLM m y φ x).fst.snd k = y k x := rfl
@[simp] theorem mkDeformationCLM_snd (m : A →L[ℝ] GaugeAlgebra) (y : Fin 3 → A →L[ℝ] GaugeAlgebra) (φ : A →L[ℝ] MatterSpace) (x : A) :
    (mkDeformationCLM m y φ x).snd = φ x := rfl
end
theorem fieldSpace_ext {u v : FieldSpace} (h1 : ∀ i, u.fst i = v.fst i) (h2 : u.snd = v.snd) : u = v :=
  orthogonalSum_ext (PiLp.ext h1) h2
theorem deformationTarget_ext {u v : DeformationTarget} (h0 : u.fst.fst = v.fst.fst) (h1 : ∀ k, u.fst.snd k = v.fst.snd k)
    (h2 : u.snd = v.snd) : u = v :=
  orthogonalSum_ext (orthogonalSum_ext h0 (PiLp.ext h1)) h2
theorem fieldSpace_inner (u u' : FieldSpace) : ⟪u, u'⟫ = ∑ i, ⟪u.fst i, u'.fst i⟫ + ⟪u.snd, u'.snd⟫ := by
  rw [orthogonalSum_inner, PiLp.inner_apply u.fst u'.fst]
theorem deformationTarget_inner (w w' : DeformationTarget) :
    ⟪w, w'⟫ = ⟪w.fst.fst, w'.fst.fst⟫ + ∑ k, ⟪w.fst.snd k, w'.fst.snd k⟫ + ⟪w.snd, w'.snd⟫ := by
  rw [orthogonalSum_inner w w', orthogonalSum_inner w.fst w'.fst, PiLp.inner_apply w.fst.snd w'.fst.snd]

theorem imaginaryUnitAction_imaginaryUnitAction (a b : Fin 3) (x : MatterSpace) : imaginaryUnitAction a (imaginaryUnitAction b x) = bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits a * imaginaryUnits b) x := by
  simp [imaginaryUnitAction, bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_mul]
theorem quaternionMul_neg_one (x : MatterSpace) : bifundamentalDoubletFirstRep.quaternionMul (-1) x = -x := by
  simp [map_neg, bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_one]
theorem imaginaryUnitAction_zero_zero (x : MatterSpace) : imaginaryUnitAction 0 (imaginaryUnitAction 0 x) = -x := by
  rw [imaginaryUnitAction_imaginaryUnitAction, show imaginaryUnits 0 * imaginaryUnits 0 = -1 by ext <;> simp [imaginaryUnits], quaternionMul_neg_one]
theorem imaginaryUnitAction_one_one (x : MatterSpace) : imaginaryUnitAction 1 (imaginaryUnitAction 1 x) = -x := by
  rw [imaginaryUnitAction_imaginaryUnitAction, show imaginaryUnits 1 * imaginaryUnits 1 = -1 by ext <;> simp [imaginaryUnits], quaternionMul_neg_one]
theorem imaginaryUnitAction_zero_one (x : MatterSpace) : imaginaryUnitAction 0 (imaginaryUnitAction 1 x) = imaginaryUnitAction 2 x := by
  rw [imaginaryUnitAction_imaginaryUnitAction, show imaginaryUnits 0 * imaginaryUnits 1 = imaginaryUnits 2 by ext <;> simp [imaginaryUnits]]; rfl
theorem imaginaryUnitAction_one_zero (x : MatterSpace) : imaginaryUnitAction 1 (imaginaryUnitAction 0 x) = -imaginaryUnitAction 2 x := by
  rw [imaginaryUnitAction_imaginaryUnitAction, show imaginaryUnits 1 * imaginaryUnits 0 = -imaginaryUnits 2 by ext <;> simp [imaginaryUnits]]; simp [imaginaryUnitAction]
theorem imaginaryUnitAction_zero_two (x : MatterSpace) : imaginaryUnitAction 0 (imaginaryUnitAction 2 x) = -imaginaryUnitAction 1 x := by
  rw [imaginaryUnitAction_imaginaryUnitAction, show imaginaryUnits 0 * imaginaryUnits 2 = -imaginaryUnits 1 by ext <;> simp [imaginaryUnits]]; simp [imaginaryUnitAction]
theorem imaginaryUnitAction_one_two (x : MatterSpace) : imaginaryUnitAction 1 (imaginaryUnitAction 2 x) = imaginaryUnitAction 0 x := by
  rw [imaginaryUnitAction_imaginaryUnitAction, show imaginaryUnits 1 * imaginaryUnits 2 = imaginaryUnits 0 by ext <;> simp [imaginaryUnits]]; rfl
theorem imaginaryUnitAction_two_one (x : MatterSpace) : imaginaryUnitAction 2 (imaginaryUnitAction 1 x) = -imaginaryUnitAction 0 x := by
  rw [imaginaryUnitAction_imaginaryUnitAction, show imaginaryUnits 2 * imaginaryUnits 1 = -imaginaryUnits 0 by ext <;> simp [imaginaryUnits]]; simp [imaginaryUnitAction]

theorem symbol_zero_apply (x : MatterSpace) : bifundamentalDoubletFirstRep.symbol 0 x = x := by
  have : star (quaternionBasis 0) = 1 := by ext <;> simp [quaternionBasis]
  simp [QuaternionicRepresentation.symbol, this, bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_one]
theorem symbol_one_apply (x : MatterSpace) : bifundamentalDoubletFirstRep.symbol 1 x = -imaginaryUnitAction 0 x := by
  have : star (quaternionBasis 1) = -imaginaryUnits 0 := by ext <;> simp [quaternionBasis, imaginaryUnits]
  simp [QuaternionicRepresentation.symbol, this, imaginaryUnitAction]
theorem symbol_two_apply (x : MatterSpace) : bifundamentalDoubletFirstRep.symbol 2 x = -imaginaryUnitAction 1 x := by
  have : star (quaternionBasis 2) = -imaginaryUnits 1 := by ext <;> simp [quaternionBasis, imaginaryUnits]
  simp [QuaternionicRepresentation.symbol, this, imaginaryUnitAction]
theorem symbol_three_apply (x : MatterSpace) : bifundamentalDoubletFirstRep.symbol 3 x = -imaginaryUnitAction 2 x := by
  have : star (quaternionBasis 3) = -imaginaryUnits 2 := by ext <;> simp [quaternionBasis, imaginaryUnits]
  simp [QuaternionicRepresentation.symbol, this, imaginaryUnitAction]

theorem inner_imaginaryUnitAction_left (a : Fin 3) (x y : MatterSpace) : ⟪imaginaryUnitAction a x, y⟫ = -⟪x, imaginaryUnitAction a y⟫ := bifundamentalDoubletFirstRep_isQuaternionicUnitary.inner_quaternionMul_imaginaryUnits_eq_neg a x y
theorem gaugeAction_imaginaryUnitAction_comm (ξ : GaugeAlgebra) (a : Fin 3) (x : MatterSpace) : infinitesimalRepresentation ξ (imaginaryUnitAction a x) = imaginaryUnitAction a (infinitesimalRepresentation ξ x) :=
  QuaternionicActionDerivative.infinitesimalAction_quaternionMul_apply bifundamentalDoubletFirstRep_isQuaternionicUnitary ξ _ x

theorem inner_infinitesimalActionDual (v w : MatterSpace) (ζ : GaugeAlgebra) : ⟪bifundamentalDoubletFirstRep.infinitesimalActionDual v w, ζ⟫ = ⟪infinitesimalRepresentation ζ v, w⟫ := by
  conv_rhs => rw [GaugeAlgebraCoordinates.eq_sum_smul_basisVector ζ]
  conv_lhs => rw [GaugeAlgebraCoordinates.eq_sum_smul_basisVector ζ]
  simp only [inner_sum, inner_smul_right, map_sum, map_smul, ContinuousLinearMap.coe_sum',
    Finset.sum_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply, sum_inner, inner_smul_left,
    GaugeAlgebraCoordinates.inner_basisVector]
  rfl
theorem exists_clm_eq_infinitesimalActionDual : ∃ L : MatterSpace →L[ℝ] GaugeAlgebra, ∀ x, L x = bifundamentalDoubletFirstRep.infinitesimalActionDual basePointSpinor x := by
  refine ⟨∑ α, (innerSL ℝ (infinitesimalRepresentation (InfinitesimalGaugeAlgebra.basisVector α) basePointSpinor)).smulRight (InfinitesimalGaugeAlgebra.basisVector α), fun x => ?_⟩
  ext α
  simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply]
  rw [GaugeAlgebraCoordinates.sum_smul_basisVector_apply]
  rfl
theorem clmOfFun_infinitesimalActionDual (x : MatterSpace) : clmOfFun (bifundamentalDoubletFirstRep.infinitesimalActionDual basePointSpinor) x = bifundamentalDoubletFirstRep.infinitesimalActionDual basePointSpinor x := clmOfFun_apply exists_clm_eq_infinitesimalActionDual x

end MonopoleEquations.FibreMassTerm
