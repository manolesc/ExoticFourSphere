import MonopoleEquations.WeightedAnalysis.ConcreteRealization
import MonopoleEquations.SectionSpacesAndFibreAlgebras.FibreAlgebraContinuousLinear
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations.ScaledConfigurationCalculus
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex

section
variable {A W W' : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W'] [InnerProductSpace ℝ W']
theorem orthogonalSum_ext {x y : OrthogonalSum W W'} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y :=
  WithLp.ofLp_injective _ (Prod.ext h1 h2)
@[simp] theorem orthogonalSum_fst_add (x y : OrthogonalSum W W') : (x + y).fst = x.fst + y.fst := rfl
@[simp] theorem orthogonalSum_snd_add (x y : OrthogonalSum W W') : (x + y).snd = x.snd + y.snd := rfl
@[simp] theorem orthogonalSum_fst_smul (c : ℝ) (x : OrthogonalSum W W') : (c • x).fst = c • x.fst := rfl
@[simp] theorem orthogonalSum_snd_smul (c : ℝ) (x : OrthogonalSum W W') : (c • x).snd = c • x.snd := rfl
@[simp] theorem orthogonalSum_fst_sub (x y : OrthogonalSum W W') : (x - y).fst = x.fst - y.fst := rfl
@[simp] theorem orthogonalSum_snd_sub (x y : OrthogonalSum W W') : (x - y).snd = x.snd - y.snd := rfl
end

@[simp] theorem mkField_fst (a : Fin 4 → GaugeAlgebra) (φ : MatterSpace) (i : Fin 4) : (mkField a φ).fst i = a i := rfl
@[simp] theorem mkField_snd (a : Fin 4 → GaugeAlgebra) (φ : MatterSpace) : (mkField a φ).snd = φ := rfl
theorem fieldSpace_ext {u v : FieldSpace} (h1 : ∀ i, u.fst i = v.fst i) (h2 : u.snd = v.snd) : u = v :=
  orthogonalSum_ext (PiLp.ext h1) h2
theorem equationSpace_ext {u v : EquationSpace} (h1 : ∀ k, u.fst k = v.fst k) (h2 : u.snd = v.snd) : u = v :=
  orthogonalSum_ext (PiLp.ext h1) h2
theorem deformationTarget_ext {u v : DeformationTarget} (h0 : u.fst.fst = v.fst.fst) (h1 : ∀ k, u.fst.snd k = v.fst.snd k)
    (h2 : u.snd = v.snd) : u = v :=
  orthogonalSum_ext (orthogonalSum_ext h0 (PiLp.ext h1)) h2

def connectionWeights (D : CouplingPath) (s : ℝ) (z : ℂ) : Fin 4 → ℝ := ![D.baseConnectionWeight s z, D.fiberConnectionWeight s z, D.baseConnectionWeight s z, D.fiberConnectionWeight s z]

theorem fieldNormalization_fst (D : CouplingPath) (s : ℝ) (z : ℂ) (u : FieldSpace) (i : Fin 4) :
    (D.fieldNormalization s z u).fst i = connectionWeights D s z i • InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling (u.fst i) := by
  fin_cases i <;> rfl
theorem fieldNormalization_snd (D : CouplingPath) (s : ℝ) (z : ℂ) (u : FieldSpace) : (D.fieldNormalization s z u).snd = D.spinorWeight s z • u.snd := rfl
theorem equationNormalization_snd (D : CouplingPath) (s : ℝ) (z : ℂ) (y : EquationSpace) : (D.equationNormalization s z y).snd = D.spinorDualWeight s z • y.snd := rfl
theorem gaugeNormalization_apply (D : CouplingPath) (s : ℝ) (z : ℂ) (ξ : GaugeAlgebra) : D.gaugeNormalization s z ξ = D.baseConnectionDualWeight s z • InfinitesimalGaugeAlgebra.couplingScale D.invSqrtTwiceCoupling ξ := rfl

end MonopoleEquations.ScaledConfigurationCalculus

namespace MonopoleEquations.ScaledConfigurationCalculus
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex

theorem fieldDiagonal_fst (α β γ : ℝ) (u : FieldSpace) (i : Fin 4) : (fieldDiagonal α β γ u).fst i = ![α, β, α, β] i • u.fst i := by
  fin_cases i <;> rfl
theorem fieldDiagonal_snd (α β γ : ℝ) (u : FieldSpace) : (fieldDiagonal α β γ u).snd = γ • u.snd := rfl
theorem fieldCouplingScale_fst (a : GaugeFactor 2 2 → ℝ) (u : FieldSpace) (i : Fin 4) : (fieldCouplingScale a u).fst i = InfinitesimalGaugeAlgebra.couplingScale a (u.fst i) := rfl
theorem fieldCouplingScale_snd (a : GaugeFactor 2 2 → ℝ) (u : FieldSpace) : (fieldCouplingScale a u).snd = u.snd := rfl
theorem equationDiagonal_fst (α β γ : ℝ) (y : EquationSpace) (k : Fin 3) : (equationDiagonal α β γ y).fst k = ![β, α, β] k • y.fst k := by
  fin_cases k <;> rfl
theorem equationDiagonal_snd (α β γ : ℝ) (y : EquationSpace) : (equationDiagonal α β γ y).snd = γ • y.snd := rfl
theorem equationCouplingScale_fst (a : GaugeFactor 2 2 → ℝ) (y : EquationSpace) (k : Fin 3) : (equationCouplingScale a y).fst k = InfinitesimalGaugeAlgebra.couplingScale a (y.fst k) := rfl
theorem equationCouplingScale_snd (a : GaugeFactor 2 2 → ℝ) (y : EquationSpace) : (equationCouplingScale a y).snd = y.snd := rfl

theorem couplingScale_couplingScale_of_mul_eq_one {a a' : GaugeFactor 2 2 → ℝ} (h : ∀ f, a f * a' f = 1) (x : GaugeAlgebra) :
    InfinitesimalGaugeAlgebra.couplingScale a (InfinitesimalGaugeAlgebra.couplingScale a' x) = x := by
  rw [InfinitesimalGaugeAlgebra.couplingScale_couplingScale, show a * a' = 1 from funext h, InfinitesimalGaugeAlgebra.couplingScale_one]

theorem isInvertible_fieldDiagonal_comp_fieldCouplingScale {α β γ : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0) {a a' : GaugeFactor 2 2 → ℝ}
    (h : ∀ f, a f * a' f = 1) : (fieldDiagonal α β γ ∘L fieldCouplingScale a).IsInvertible := by
  have h' : ∀ f, a' f * a f = 1 := fun f => by rw [mul_comm]; exact h f
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := fieldCouplingScale a' ∘L fieldDiagonal α⁻¹ β⁻¹ γ⁻¹) ?_ ?_
  · ext1 u
    refine fieldSpace_ext (fun i => ?_) ?_
    · simp only [ContinuousLinearMap.comp_apply, fieldDiagonal_fst, fieldCouplingScale_fst, map_smul, couplingScale_couplingScale_of_mul_eq_one h, smul_smul,
        ContinuousLinearMap.id_apply]
      fin_cases i <;> simp [hα, hβ]
    · simp [fieldDiagonal_snd, fieldCouplingScale_snd, smul_smul, hγ]
  · ext1 u
    refine fieldSpace_ext (fun i => ?_) ?_
    · simp only [ContinuousLinearMap.comp_apply, fieldDiagonal_fst, fieldCouplingScale_fst, map_smul, couplingScale_couplingScale_of_mul_eq_one h', smul_smul,
        ContinuousLinearMap.id_apply]
      fin_cases i <;> simp [hα, hβ]
    · simp [fieldDiagonal_snd, fieldCouplingScale_snd, smul_smul, hγ]

theorem isInvertible_equationDiagonal_comp_equationCouplingScale {α β γ : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0) {a a' : GaugeFactor 2 2 → ℝ}
    (h : ∀ f, a f * a' f = 1) : (equationDiagonal α β γ ∘L equationCouplingScale a).IsInvertible := by
  have h' : ∀ f, a' f * a f = 1 := fun f => by rw [mul_comm]; exact h f
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := equationCouplingScale a' ∘L equationDiagonal α⁻¹ β⁻¹ γ⁻¹) ?_ ?_
  · ext1 u
    refine equationSpace_ext (fun i => ?_) ?_
    · simp only [ContinuousLinearMap.comp_apply, equationDiagonal_fst, equationCouplingScale_fst, map_smul, couplingScale_couplingScale_of_mul_eq_one h, smul_smul,
        ContinuousLinearMap.id_apply]
      fin_cases i <;> simp [hα, hβ]
    · simp [equationDiagonal_snd, equationCouplingScale_snd, smul_smul, hγ]
  · ext1 u
    refine equationSpace_ext (fun i => ?_) ?_
    · simp only [ContinuousLinearMap.comp_apply, equationDiagonal_fst, equationCouplingScale_fst, map_smul, couplingScale_couplingScale_of_mul_eq_one h', smul_smul,
        ContinuousLinearMap.id_apply]
      fin_cases i <;> simp [hα, hβ]
    · simp [equationDiagonal_snd, equationCouplingScale_snd, smul_smul, hγ]

theorem isInvertible_smul_couplingScale {α : ℝ} (hα : α ≠ 0) {a a' : GaugeFactor 2 2 → ℝ} (h : ∀ f, a f * a' f = 1) :
    (α • InfinitesimalGaugeAlgebra.couplingScale a').IsInvertible := by
  have h' : ∀ f, a' f * a f = 1 := fun f => by rw [mul_comm]; exact h f
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := α⁻¹ • InfinitesimalGaugeAlgebra.couplingScale a) ?_ ?_
  · ext1 u
    simp [map_smul, couplingScale_couplingScale_of_mul_eq_one h', smul_smul, hα]
  · ext1 u
    simp [map_smul, couplingScale_couplingScale_of_mul_eq_one h, smul_smul, hα]

theorem fieldDiagonal_eq_sum_smul (α β γ : ℝ) : fieldDiagonal α β γ = α • fieldDiagonal 1 0 0 + β • fieldDiagonal 0 1 0 + γ • fieldDiagonal 0 0 1 := by
  ext1 u
  refine fieldSpace_ext (fun i => ?_) ?_
  · simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, orthogonalSum_fst_add, orthogonalSum_fst_smul,
      PiLp.add_apply, PiLp.smul_apply, fieldDiagonal_fst]
    fin_cases i <;> simp
  · simp [fieldDiagonal_snd]

theorem contDiffOn_of_isWeightFamily {m : ℝ → ℂ → ℝ} (h : IsWeightFamily m) (s : ℝ) : ContDiffOn ℝ ∞ (m s) originComplement := by
  have := h.contDiffOn.comp (contDiff_const.prodMk contDiff_id).contDiffOn (s := originComplement)
    (fun z hz => Set.mk_mem_prod (Set.mem_univ s) hz)
  exact this

end MonopoleEquations.ScaledConfigurationCalculus
