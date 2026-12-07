import MonopoleEquations.WeightedAnalysis.CircleFluxEstimates
open scoped Quaternion Topology RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations.NormalizingMapIntertwining
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex

section
variable {A W W' : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W'] [InnerProductSpace ℝ W']
theorem orthogonalSum_ext {x y : OrthogonalSum W W'} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y :=
  WithLp.ofLp_injective _ (Prod.ext h1 h2)
theorem orthogonalSum_inner (x y : OrthogonalSum W W') : ⟪x, y⟫ = ⟪x.fst, y.fst⟫ + ⟪x.snd, y.snd⟫ := WithLp.prod_inner_apply x y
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
@[simp] theorem mkFieldCLM_snd (a : Fin 4 → A →L[ℝ] GaugeAlgebra) (φ : A →L[ℝ] MatterSpace) (x : A) : (mkFieldCLM a φ x).snd = φ x := rfl
@[simp] theorem mkEquationCLM_fst (y : Fin 3 → A →L[ℝ] GaugeAlgebra) (φ : A →L[ℝ] MatterSpace) (x : A) (k : Fin 3) :
    (mkEquationCLM y φ x).fst k = y k x := rfl
@[simp] theorem mkEquationCLM_snd (y : Fin 3 → A →L[ℝ] GaugeAlgebra) (φ : A →L[ℝ] MatterSpace) (x : A) : (mkEquationCLM y φ x).snd = φ x := rfl
@[simp] theorem mkDeformationCLM_apply_fst_fst (m : A →L[ℝ] GaugeAlgebra) (y : Fin 3 → A →L[ℝ] GaugeAlgebra) (φ : A →L[ℝ] MatterSpace) (x : A) :
    (mkDeformationCLM m y φ x).fst.fst = m x := rfl
@[simp] theorem mkDeformationCLM_apply_fst_snd (m : A →L[ℝ] GaugeAlgebra) (y : Fin 3 → A →L[ℝ] GaugeAlgebra) (φ : A →L[ℝ] MatterSpace) (x : A) (k : Fin 3) :
    (mkDeformationCLM m y φ x).fst.snd k = y k x := rfl
@[simp] theorem mkDeformationCLM_apply_snd (m : A →L[ℝ] GaugeAlgebra) (y : Fin 3 → A →L[ℝ] GaugeAlgebra) (φ : A →L[ℝ] MatterSpace) (x : A) :
    (mkDeformationCLM m y φ x).snd = φ x := rfl
end
theorem fieldSpace_ext {u v : FieldSpace} (h1 : ∀ i, u.fst i = v.fst i) (h2 : u.snd = v.snd) : u = v :=
  orthogonalSum_ext (PiLp.ext h1) h2
theorem deformationTarget_ext {u v : DeformationTarget} (h0 : u.fst.fst = v.fst.fst) (h1 : ∀ k, u.fst.snd k = v.fst.snd k)
    (h2 : u.snd = v.snd) : u = v :=
  orthogonalSum_ext (orthogonalSum_ext h0 (PiLp.ext h1)) h2
theorem inner_deformationTarget_eq (w w' : DeformationTarget) : ⟪w, w'⟫ = ⟪w.fst.fst, w'.fst.fst⟫ +
    (⟪w.fst.snd 0, w'.fst.snd 0⟫ + ⟪w.fst.snd 1, w'.fst.snd 1⟫ + ⟪w.fst.snd 2, w'.fst.snd 2⟫) +
    ⟪w.snd, w'.snd⟫ := by
  rw [orthogonalSum_inner w w', orthogonalSum_inner w.fst w'.fst, PiLp.inner_apply w.fst.snd w'.fst.snd, Fin.sum_univ_three]

@[simp] theorem fieldDiagonal_apply_fst_zero (α β γ : ℝ) (u : FieldSpace) : (fieldDiagonal α β γ u).fst 0 = α • u.fst 0 := rfl
@[simp] theorem fieldDiagonal_apply_fst_one (α β γ : ℝ) (u : FieldSpace) : (fieldDiagonal α β γ u).fst 1 = β • u.fst 1 := rfl
@[simp] theorem fieldDiagonal_apply_fst_two (α β γ : ℝ) (u : FieldSpace) : (fieldDiagonal α β γ u).fst 2 = α • u.fst 2 := rfl
@[simp] theorem fieldDiagonal_apply_fst_three (α β γ : ℝ) (u : FieldSpace) : (fieldDiagonal α β γ u).fst 3 = β • u.fst 3 := rfl
@[simp] theorem fieldDiagonal_apply_snd (α β γ : ℝ) (u : FieldSpace) : (fieldDiagonal α β γ u).snd = γ • u.snd := rfl

def normalizingMap (α β γ : ℝ) : DeformationTarget →L[ℝ] DeformationTarget := α • deformationGaugeIncl ∘L deformationGaugeProj + deformationEquationIncl ∘L equationDiagonal α β γ ∘L deformationEquationProj
theorem equationPairingScale_eq_normalizingMap (D : ModelDeformationComplex.CouplingPath) (s : ℝ) (z : ℂ) : D.equationPairingScale s z = normalizingMap (D.weightedPairingRatio s z) (D.pairingRatio s z) (D.pairingRatio s z) := rfl
theorem fieldPairingScale_eq_fieldDiagonal (D : ModelDeformationComplex.CouplingPath) (s : ℝ) (z : ℂ) : D.fieldPairingScale s z = fieldDiagonal (D.weightedPairingRatio s z) (D.pairingRatio s z) (D.pairingRatio s z) := rfl
@[simp] theorem normalizingMap_apply_fst_fst (α β γ : ℝ) (w : DeformationTarget) : (normalizingMap α β γ w).fst.fst = α • w.fst.fst := by
  simp [normalizingMap, deformationGaugeIncl, deformationEquationIncl]
@[simp] theorem normalizingMap_apply_fst_snd_zero (α β γ : ℝ) (w : DeformationTarget) : (normalizingMap α β γ w).fst.snd 0 = β • w.fst.snd 0 := by
  simp [normalizingMap, deformationGaugeIncl, deformationEquationIncl, equationDiagonal]
@[simp] theorem normalizingMap_apply_fst_snd_one (α β γ : ℝ) (w : DeformationTarget) : (normalizingMap α β γ w).fst.snd 1 = α • w.fst.snd 1 := by
  simp [normalizingMap, deformationGaugeIncl, deformationEquationIncl, equationDiagonal]
@[simp] theorem normalizingMap_apply_fst_snd_two (α β γ : ℝ) (w : DeformationTarget) : (normalizingMap α β γ w).fst.snd 2 = β • w.fst.snd 2 := by
  simp [normalizingMap, deformationGaugeIncl, deformationEquationIncl, equationDiagonal]
@[simp] theorem normalizingMap_apply_snd (α β γ : ℝ) (w : DeformationTarget) : (normalizingMap α β γ w).snd = γ • w.snd := by
  simp [normalizingMap, deformationGaugeIncl, deformationEquationIncl, equationDiagonal]

end MonopoleEquations.NormalizingMapIntertwining
