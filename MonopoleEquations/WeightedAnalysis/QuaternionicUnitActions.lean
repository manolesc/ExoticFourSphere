import MonopoleEquations.WeightedAnalysis.ModelCoefficientProperties
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations.DeformationCoefficientAlgebra
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem bifundamentalDoubletFirstRep_isQuaternionicUnitary : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := MonopoleEquations.QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary

theorem imaginaryUnits_zero_mul_zero : imaginaryUnits 0 * imaginaryUnits 0 = -1 := by ext <;> simp [imaginaryUnits]
theorem imaginaryUnits_one_mul_one : imaginaryUnits 1 * imaginaryUnits 1 = -1 := by ext <;> simp [imaginaryUnits]
theorem imaginaryUnits_two_mul_two : imaginaryUnits 2 * imaginaryUnits 2 = -1 := by ext <;> simp [imaginaryUnits]
theorem imaginaryUnits_zero_mul_one : imaginaryUnits 0 * imaginaryUnits 1 = imaginaryUnits 2 := by ext <;> simp [imaginaryUnits]
theorem imaginaryUnits_one_mul_zero : imaginaryUnits 1 * imaginaryUnits 0 = -imaginaryUnits 2 := by ext <;> simp [imaginaryUnits]
theorem imaginaryUnits_zero_mul_two : imaginaryUnits 0 * imaginaryUnits 2 = -imaginaryUnits 1 := by ext <;> simp [imaginaryUnits]
theorem imaginaryUnits_two_mul_zero : imaginaryUnits 2 * imaginaryUnits 0 = imaginaryUnits 1 := by ext <;> simp [imaginaryUnits]
theorem imaginaryUnits_one_mul_two : imaginaryUnits 1 * imaginaryUnits 2 = imaginaryUnits 0 := by ext <;> simp [imaginaryUnits]
theorem imaginaryUnits_two_mul_one : imaginaryUnits 2 * imaginaryUnits 1 = -imaginaryUnits 0 := by ext <;> simp [imaginaryUnits]

theorem imaginaryUnitAction_imaginaryUnitAction (a b : Fin 3) (x : MatterSpace) : imaginaryUnitAction a (imaginaryUnitAction b x) = bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits a * imaginaryUnits b) x := by
  simp [imaginaryUnitAction, bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_mul]

theorem quaternionMul_neg_one (x : MatterSpace) : bifundamentalDoubletFirstRep.quaternionMul (-1) x = -x := by
  simp [map_neg, bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_one]

@[simp] theorem imaginaryUnitAction_zero_zero (x : MatterSpace) : imaginaryUnitAction 0 (imaginaryUnitAction 0 x) = -x := by rw [imaginaryUnitAction_imaginaryUnitAction, imaginaryUnits_zero_mul_zero, quaternionMul_neg_one]
@[simp] theorem imaginaryUnitAction_one_one (x : MatterSpace) : imaginaryUnitAction 1 (imaginaryUnitAction 1 x) = -x := by rw [imaginaryUnitAction_imaginaryUnitAction, imaginaryUnits_one_mul_one, quaternionMul_neg_one]
@[simp] theorem imaginaryUnitAction_two_two (x : MatterSpace) : imaginaryUnitAction 2 (imaginaryUnitAction 2 x) = -x := by rw [imaginaryUnitAction_imaginaryUnitAction, imaginaryUnits_two_mul_two, quaternionMul_neg_one]
@[simp] theorem imaginaryUnitAction_zero_one (x : MatterSpace) : imaginaryUnitAction 0 (imaginaryUnitAction 1 x) = imaginaryUnitAction 2 x := by rw [imaginaryUnitAction_imaginaryUnitAction, imaginaryUnits_zero_mul_one]; rfl
@[simp] theorem imaginaryUnitAction_one_zero (x : MatterSpace) : imaginaryUnitAction 1 (imaginaryUnitAction 0 x) = -imaginaryUnitAction 2 x := by rw [imaginaryUnitAction_imaginaryUnitAction, imaginaryUnits_one_mul_zero]; simp [imaginaryUnitAction]
@[simp] theorem imaginaryUnitAction_zero_two (x : MatterSpace) : imaginaryUnitAction 0 (imaginaryUnitAction 2 x) = -imaginaryUnitAction 1 x := by rw [imaginaryUnitAction_imaginaryUnitAction, imaginaryUnits_zero_mul_two]; simp [imaginaryUnitAction]
@[simp] theorem imaginaryUnitAction_two_zero (x : MatterSpace) : imaginaryUnitAction 2 (imaginaryUnitAction 0 x) = imaginaryUnitAction 1 x := by rw [imaginaryUnitAction_imaginaryUnitAction, imaginaryUnits_two_mul_zero]; rfl
@[simp] theorem imaginaryUnitAction_one_two (x : MatterSpace) : imaginaryUnitAction 1 (imaginaryUnitAction 2 x) = imaginaryUnitAction 0 x := by rw [imaginaryUnitAction_imaginaryUnitAction, imaginaryUnits_one_mul_two]; rfl
@[simp] theorem imaginaryUnitAction_two_one (x : MatterSpace) : imaginaryUnitAction 2 (imaginaryUnitAction 1 x) = -imaginaryUnitAction 0 x := by rw [imaginaryUnitAction_imaginaryUnitAction, imaginaryUnits_two_mul_one]; simp [imaginaryUnitAction]

theorem bifundamentalDoubletFirstRep_symbol_zero (x : MatterSpace) : bifundamentalDoubletFirstRep.symbol 0 x = x := by
  have : star (quaternionBasis 0) = 1 := by ext <;> simp [quaternionBasis]
  simp [QuaternionicRepresentation.symbol, this, bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_one]
theorem bifundamentalDoubletFirstRep_symbol_one (x : MatterSpace) : bifundamentalDoubletFirstRep.symbol 1 x = -imaginaryUnitAction 0 x := by
  have : star (quaternionBasis 1) = -imaginaryUnits 0 := by ext <;> simp [quaternionBasis, imaginaryUnits]
  simp [QuaternionicRepresentation.symbol, this, imaginaryUnitAction]
theorem bifundamentalDoubletFirstRep_symbol_two (x : MatterSpace) : bifundamentalDoubletFirstRep.symbol 2 x = -imaginaryUnitAction 1 x := by
  have : star (quaternionBasis 2) = -imaginaryUnits 1 := by ext <;> simp [quaternionBasis, imaginaryUnits]
  simp [QuaternionicRepresentation.symbol, this, imaginaryUnitAction]
theorem bifundamentalDoubletFirstRep_symbol_three (x : MatterSpace) : bifundamentalDoubletFirstRep.symbol 3 x = -imaginaryUnitAction 2 x := by
  have : star (quaternionBasis 3) = -imaginaryUnits 2 := by ext <;> simp [quaternionBasis, imaginaryUnits]
  simp [QuaternionicRepresentation.symbol, this, imaginaryUnitAction]

theorem inner_imaginaryUnitAction_left_eq_neg (a : Fin 3) (x y : MatterSpace) : ⟪imaginaryUnitAction a x, y⟫ = -⟪x, imaginaryUnitAction a y⟫ := bifundamentalDoubletFirstRep_isQuaternionicUnitary.inner_quaternionMul_imaginaryUnits_eq_neg a x y
theorem inner_gaugeAction_left_eq_neg (ξ : GaugeAlgebra) (x y : MatterSpace) : ⟪infinitesimalRepresentation ξ x, y⟫ = -⟪x, infinitesimalRepresentation ξ y⟫ := bifundamentalDoubletFirstRep_isQuaternionicUnitary.inner_infinitesimalAction_eq_neg ξ x y
theorem gaugeAction_imaginaryUnitAction_comm (ξ : GaugeAlgebra) (a : Fin 3) (x : MatterSpace) : infinitesimalRepresentation ξ (imaginaryUnitAction a x) = imaginaryUnitAction a (infinitesimalRepresentation ξ x) :=
  QuaternionicActionDerivative.infinitesimalAction_quaternionMul_apply bifundamentalDoubletFirstRep_isQuaternionicUnitary ξ _ x
theorem gaugeAction_bracket (ξ η : GaugeAlgebra) (x : MatterSpace) : infinitesimalRepresentation (InfinitesimalGaugeAlgebra.bracket ξ η) x = infinitesimalRepresentation ξ (infinitesimalRepresentation η x) - infinitesimalRepresentation η (infinitesimalRepresentation ξ x) := by
  have := congrArg (fun L => L x) (bifundamentalDoubletFirstRep_isQuaternionicUnitary.infinitesimalAction_bracket ξ η); simpa using this

theorem inner_infinitesimalActionDual (v w : MatterSpace) (ζ : GaugeAlgebra) : ⟪bifundamentalDoubletFirstRep.infinitesimalActionDual v w, ζ⟫ = ⟪infinitesimalRepresentation ζ v, w⟫ := by
  conv_rhs => rw [GaugeAlgebraCoordinates.eq_sum_smul_basisVector ζ]
  conv_lhs => rw [GaugeAlgebraCoordinates.eq_sum_smul_basisVector ζ]
  simp only [inner_sum, inner_smul_right, map_sum, map_smul, ContinuousLinearMap.coe_sum',
    Finset.sum_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply, sum_inner, inner_smul_left,
    GaugeAlgebraCoordinates.inner_basisVector]
  rfl

theorem exists_clm_infinitesimalActionDual_basePointSpinor : ∃ L : MatterSpace →L[ℝ] GaugeAlgebra, ∀ x, L x = bifundamentalDoubletFirstRep.infinitesimalActionDual basePointSpinor x := by
  refine ⟨∑ α, (innerSL ℝ (infinitesimalRepresentation (InfinitesimalGaugeAlgebra.basisVector α) basePointSpinor)).smulRight (InfinitesimalGaugeAlgebra.basisVector α), fun x => ?_⟩
  ext α
  simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply]
  rw [GaugeAlgebraCoordinates.sum_smul_basisVector_apply]
  rfl

theorem clmOfFun_infinitesimalActionDual_apply (x : MatterSpace) : clmOfFun (bifundamentalDoubletFirstRep.infinitesimalActionDual basePointSpinor) x = bifundamentalDoubletFirstRep.infinitesimalActionDual basePointSpinor x := clmOfFun_apply exists_clm_infinitesimalActionDual_basePointSpinor x

theorem gaugeAction_diagonalBasisSum_basePointSpinor (h : BasePointStabilizerIsLine) : infinitesimalRepresentation diagonalBasisSum basePointSpinor = -imaginaryUnitAction 0 basePointSpinor := by
  have hs : star (imaginaryUnits 0) = -imaginaryUnits 0 := by ext <;> simp [imaginaryUnits]
  have := (h 1 (Or.inl rfl) (imaginaryUnits 0) diagonalBasisSum hs).2 ⟨1, by simp, by simp [diagonalBasisSum]⟩
  rw [eq_neg_iff_add_eq_zero, add_comm]; exact this

theorem inner_imaginaryUnitAction_gaugeAction_symm (a : Fin 3) (ξ : GaugeAlgebra) (x y : MatterSpace) : ⟪imaginaryUnitAction a (infinitesimalRepresentation ξ x), y⟫ = ⟪imaginaryUnitAction a (infinitesimalRepresentation ξ y), x⟫ := by
  rw [inner_imaginaryUnitAction_left_eq_neg, inner_gaugeAction_left_eq_neg, ← gaugeAction_imaginaryUnitAction_comm, real_inner_comm, neg_neg]

def coeffFirstAxis : FieldSpace →L[ℝ] DeformationTarget := (1 / 2 : ℝ) • mkDeformationCLM (-connectionComponent 0 - InfinitesimalGaugeAlgebra.bracket diagonalBasisSum ∘L connectionComponent 1)
  ![connectionComponent 1 - InfinitesimalGaugeAlgebra.bracket diagonalBasisSum ∘L connectionComponent 0, -connectionComponent 2 - InfinitesimalGaugeAlgebra.bracket diagonalBasisSum ∘L connectionComponent 3, -connectionComponent 3 + InfinitesimalGaugeAlgebra.bracket diagonalBasisSum ∘L connectionComponent 2] (-(imaginaryUnitAction 0 ∘L infinitesimalRepresentation diagonalBasisSum ∘L spinorComponent))
def coeffThirdAxis : FieldSpace →L[ℝ] DeformationTarget := (1 / 2 : ℝ) • mkDeformationCLM (-connectionComponent 2 - InfinitesimalGaugeAlgebra.bracket diagonalBasisSum ∘L connectionComponent 3)
  ![connectionComponent 3 - InfinitesimalGaugeAlgebra.bracket diagonalBasisSum ∘L connectionComponent 2, connectionComponent 0 + InfinitesimalGaugeAlgebra.bracket diagonalBasisSum ∘L connectionComponent 1, connectionComponent 1 - InfinitesimalGaugeAlgebra.bracket diagonalBasisSum ∘L connectionComponent 0] (-(imaginaryUnitAction 2 ∘L infinitesimalRepresentation diagonalBasisSum ∘L spinorComponent))

theorem deformationGaugeProj_coeffFirstAxis (v : FieldSpace) : deformationGaugeProj (coeffFirstAxis v) = (1 / 2 : ℝ) • (-v.fst 0 - InfinitesimalGaugeAlgebra.bracket diagonalBasisSum (v.fst 1)) := rfl
theorem deformationEquationProj_coeffFirstAxis_fst_zero (v : FieldSpace) : (deformationEquationProj (coeffFirstAxis v)).fst 0 = (1 / 2 : ℝ) • (v.fst 1 - InfinitesimalGaugeAlgebra.bracket diagonalBasisSum (v.fst 0)) := rfl
theorem deformationEquationProj_coeffFirstAxis_fst_one (v : FieldSpace) : (deformationEquationProj (coeffFirstAxis v)).fst 1 = (1 / 2 : ℝ) • (-v.fst 2 - InfinitesimalGaugeAlgebra.bracket diagonalBasisSum (v.fst 3)) := rfl
theorem deformationEquationProj_coeffFirstAxis_fst_two (v : FieldSpace) : (deformationEquationProj (coeffFirstAxis v)).fst 2 = (1 / 2 : ℝ) • (-v.fst 3 + InfinitesimalGaugeAlgebra.bracket diagonalBasisSum (v.fst 2)) := rfl
theorem deformationEquationProj_coeffFirstAxis_snd (v : FieldSpace) : (deformationEquationProj (coeffFirstAxis v)).snd = (1 / 2 : ℝ) • -imaginaryUnitAction 0 (infinitesimalRepresentation diagonalBasisSum v.snd) := rfl
theorem deformationGaugeProj_coeffThirdAxis (v : FieldSpace) : deformationGaugeProj (coeffThirdAxis v) = (1 / 2 : ℝ) • (-v.fst 2 - InfinitesimalGaugeAlgebra.bracket diagonalBasisSum (v.fst 3)) := rfl
theorem deformationEquationProj_coeffThirdAxis_fst_zero (v : FieldSpace) : (deformationEquationProj (coeffThirdAxis v)).fst 0 = (1 / 2 : ℝ) • (v.fst 3 - InfinitesimalGaugeAlgebra.bracket diagonalBasisSum (v.fst 2)) := rfl
theorem deformationEquationProj_coeffThirdAxis_fst_one (v : FieldSpace) : (deformationEquationProj (coeffThirdAxis v)).fst 1 = (1 / 2 : ℝ) • (v.fst 0 + InfinitesimalGaugeAlgebra.bracket diagonalBasisSum (v.fst 1)) := rfl
theorem deformationEquationProj_coeffThirdAxis_fst_two (v : FieldSpace) : (deformationEquationProj (coeffThirdAxis v)).fst 2 = (1 / 2 : ℝ) • (v.fst 1 - InfinitesimalGaugeAlgebra.bracket diagonalBasisSum (v.fst 0)) := rfl
theorem deformationEquationProj_coeffThirdAxis_snd (v : FieldSpace) : (deformationEquationProj (coeffThirdAxis v)).snd = (1 / 2 : ℝ) • -imaginaryUnitAction 2 (infinitesimalRepresentation diagonalBasisSum v.snd) := rfl

theorem deformationGaugeProj_massTerm (D : CouplingPath) (v : FieldSpace) : deformationGaugeProj (D.massTerm v) = -InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling (bifundamentalDoubletFirstRep.infinitesimalActionDual basePointSpinor v.snd) := by
  show -InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling (clmOfFun (bifundamentalDoubletFirstRep.infinitesimalActionDual basePointSpinor) v.snd) = _
  rw [clmOfFun_infinitesimalActionDual_apply]
theorem deformationEquationProj_massTerm_fst (D : CouplingPath) (v : FieldSpace) (k : Fin 3) : (deformationEquationProj (D.massTerm v)).fst k = -InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling (bifundamentalDoubletFirstRep.polarizedMomentMap k basePointSpinor v.snd) := rfl
theorem deformationEquationProj_massTerm_snd (D : CouplingPath) (v : FieldSpace) : (deformationEquationProj (D.massTerm v)).snd = ∑ i, bifundamentalDoubletFirstRep.symbol i (infinitesimalRepresentation (InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling (v.fst i)) basePointSpinor) := rfl

theorem inner_massTerm (hF : FieldComponentProperties) (D : CouplingPath) (w : DeformationTarget) (v : FieldSpace) : ⟪w, D.massTerm v⟫ =
    -⟪infinitesimalRepresentation (InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling (deformationGaugeProj w)) basePointSpinor, v.snd⟫ - ∑ k, ⟪imaginaryUnitAction k (infinitesimalRepresentation (InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling ((deformationEquationProj w).fst k)) basePointSpinor), v.snd⟫ +
      ⟪(deformationEquationProj w).snd, ∑ i, bifundamentalDoubletFirstRep.symbol i (infinitesimalRepresentation (InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling (v.fst i)) basePointSpinor)⟫ := by
  have h0 : ∀ x, ⟪x, InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling (bifundamentalDoubletFirstRep.infinitesimalActionDual basePointSpinor v.snd)⟫ = ⟪infinitesimalRepresentation (InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling x) basePointSpinor, v.snd⟫ := fun x => by
    rw [← InfinitesimalGaugeAlgebra.inner_couplingScale, real_inner_comm, inner_infinitesimalActionDual]
  have h2 : ∀ x k, ⟪x, InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling (bifundamentalDoubletFirstRep.polarizedMomentMap k basePointSpinor v.snd)⟫ = ⟪imaginaryUnitAction k (infinitesimalRepresentation (InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling x) basePointSpinor), v.snd⟫ :=
    fun x k => by rw [← InfinitesimalGaugeAlgebra.inner_couplingScale, real_inner_comm, QuaternionicRepresentation.inner_polarizedMomentMap]; rfl
  rw [hF.2.2.2.2.1, hF.2.2.2.1, deformationGaugeProj_massTerm, deformationEquationProj_massTerm_snd]
  simp only [deformationEquationProj_massTerm_fst, inner_neg_right, h0, h2, Finset.sum_neg_distrib]
  ring

end MonopoleEquations.DeformationCoefficientAlgebra
