import MonopoleEquations.WeightedAnalysis.ModelCoefficientProperties
import MonopoleEquations.SectionSpacesAndFibreAlgebras.FibreAlgebraContinuousLinear
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentation
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations.FibreNegationSymmetry
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex

section
variable {A W W' : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W'] [InnerProductSpace ℝ W']
theorem orthogonalSumProd_apply (f : A →L[ℝ] W) (g : A →L[ℝ] W') (a : A) : orthogonalSumProd f g a = WithLp.toLp 2 (f a, g a) := rfl
@[simp] theorem orthogonalSumProd_fst (f : A →L[ℝ] W) (g : A →L[ℝ] W') (a : A) : (orthogonalSumProd f g a).fst = f a := rfl
@[simp] theorem orthogonalSumProd_snd (f : A →L[ℝ] W) (g : A →L[ℝ] W') (a : A) : (orthogonalSumProd f g a).snd = g a := rfl
@[simp] theorem orthogonalSumFst_apply (x : OrthogonalSum W W') : orthogonalSumFst W W' x = x.fst := rfl
@[simp] theorem orthogonalSumSnd_apply (x : OrthogonalSum W W') : orthogonalSumSnd W W' x = x.snd := rfl
theorem orthogonalSum_ext {x y : OrthogonalSum W W'} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y :=
  WithLp.ofLp_injective _ (Prod.ext h1 h2)
theorem orthogonalSum_inner (x y : OrthogonalSum W W') : ⟪x, y⟫ = ⟪x.fst, y.fst⟫ + ⟪x.snd, y.snd⟫ := WithLp.prod_inner_apply x y
end

@[simp] theorem mkField_fst (a : Fin 4 → GaugeAlgebra) (φ : MatterSpace) (i : Fin 4) : (mkField a φ).fst i = a i := rfl
@[simp] theorem mkField_snd (a : Fin 4 → GaugeAlgebra) (φ : MatterSpace) : (mkField a φ).snd = φ := rfl
@[simp] theorem connectionComponent_apply (i : Fin 4) (u : FieldSpace) : connectionComponent i u = u.fst i := rfl
@[simp] theorem spinorComponent_apply (u : FieldSpace) : spinorComponent u = u.snd := rfl
@[simp] theorem equationComponent_apply (k : Fin 3) (y : EquationSpace) : equationComponent k y = y.fst k := rfl
@[simp] theorem equationSpinorComponent_apply (y : EquationSpace) : equationSpinorComponent y = y.snd := rfl
@[simp] theorem deformationGaugeProj_apply (w : DeformationTarget) : deformationGaugeProj w = w.fst.fst := rfl
@[simp] theorem deformationEquationProj_fst (w : DeformationTarget) (k : Fin 3) : (deformationEquationProj w).fst k = w.fst.snd k := rfl
@[simp] theorem deformationEquationProj_snd (w : DeformationTarget) : (deformationEquationProj w).snd = w.snd := rfl
section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
@[simp] theorem mkFieldCLM_apply_fst (a : Fin 4 → A →L[ℝ] GaugeAlgebra) (φ : A →L[ℝ] MatterSpace) (x : A) (i : Fin 4) :
    (mkFieldCLM a φ x).fst i = a i x := rfl
@[simp] theorem mkFieldCLM_apply_snd (a : Fin 4 → A →L[ℝ] GaugeAlgebra) (φ : A →L[ℝ] MatterSpace) (x : A) : (mkFieldCLM a φ x).snd = φ x := rfl
@[simp] theorem mkEquationCLM_apply_fst (y : Fin 3 → A →L[ℝ] GaugeAlgebra) (φ : A →L[ℝ] MatterSpace) (x : A) (k : Fin 3) :
    (mkEquationCLM y φ x).fst k = y k x := rfl
@[simp] theorem mkEquationCLM_apply_snd (y : Fin 3 → A →L[ℝ] GaugeAlgebra) (φ : A →L[ℝ] MatterSpace) (x : A) : (mkEquationCLM y φ x).snd = φ x := rfl
@[simp] theorem mkDeformationCLM_apply_fst_fst (m : A →L[ℝ] GaugeAlgebra) (y : Fin 3 → A →L[ℝ] GaugeAlgebra) (φ : A →L[ℝ] MatterSpace) (x : A) :
    (mkDeformationCLM m y φ x).fst.fst = m x := rfl
@[simp] theorem mkDeformationCLM_apply_fst_snd (m : A →L[ℝ] GaugeAlgebra) (y : Fin 3 → A →L[ℝ] GaugeAlgebra) (φ : A →L[ℝ] MatterSpace) (x : A) (k : Fin 3) :
    (mkDeformationCLM m y φ x).fst.snd k = y k x := rfl
@[simp] theorem mkDeformationCLM_apply_snd (m : A →L[ℝ] GaugeAlgebra) (y : Fin 3 → A →L[ℝ] GaugeAlgebra) (φ : A →L[ℝ] MatterSpace) (x : A) :
    (mkDeformationCLM m y φ x).snd = φ x := rfl
end
theorem fieldSpace_ext {u v : FieldSpace} (h1 : ∀ i, u.fst i = v.fst i) (h2 : u.snd = v.snd) : u = v :=
  orthogonalSum_ext (PiLp.ext h1) h2
theorem equationSpace_ext {u v : EquationSpace} (h1 : ∀ k, u.fst k = v.fst k) (h2 : u.snd = v.snd) : u = v :=
  orthogonalSum_ext (PiLp.ext h1) h2
theorem deformationTarget_ext {u v : DeformationTarget} (h0 : u.fst.fst = v.fst.fst) (h1 : ∀ k, u.fst.snd k = v.fst.snd k)
    (h2 : u.snd = v.snd) : u = v :=
  orthogonalSum_ext (orthogonalSum_ext h0 (PiLp.ext h1)) h2
theorem fieldSpace_inner (u u' : FieldSpace) : ⟪u, u'⟫ = ∑ i, ⟪u.fst i, u'.fst i⟫ + ⟪u.snd, u'.snd⟫ := by
  rw [orthogonalSum_inner, PiLp.inner_apply]
theorem equationSpace_inner (u u' : EquationSpace) : ⟪u, u'⟫ = ∑ k, ⟪u.fst k, u'.fst k⟫ + ⟪u.snd, u'.snd⟫ := by
  rw [orthogonalSum_inner, PiLp.inner_apply]
theorem deformationTarget_inner (w w' : DeformationTarget) : ⟪w, w'⟫ = ⟪deformationGaugeProj w, deformationGaugeProj w'⟫ + ⟪deformationEquationProj w, deformationEquationProj w'⟫ := by
  rw [orthogonalSum_inner w w', orthogonalSum_inner w.fst w'.fst, orthogonalSum_inner (deformationEquationProj w) (deformationEquationProj w'), add_assoc]; rfl

end MonopoleEquations.FibreNegationSymmetry
