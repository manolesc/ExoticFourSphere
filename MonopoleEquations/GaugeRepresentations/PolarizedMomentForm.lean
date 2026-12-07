import MonopoleEquations.GaugeRepresentations.DefectPotentialGradient
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations.DefectPotentialExpansion
open MonopoleEquations

theorem defectPotential_firstRepBasePointAtOne_add_smul (ψ : RepresentationSpace) (t : ℝ) :
    defectPotential (firstRepBasePointAtOne + t • ψ) = t ^ 2 * defectPotentialQuadraticTerm firstRepBasePointAtOne ψ + t ^ 3 * defectPotentialCubicTerm firstRepBasePointAtOne ψ + t ^ 4 * defectPotentialQuarticTerm ψ := by
  rw [defectPotential_add_smul, defectPotential_firstRepBasePointAtOne, defectPotentialLinearTerm_eq_zero_of_defectPotential_eq_zero defectPotential_firstRepBasePointAtOne]; ring

theorem defectPotentialQuadraticTerm_nonneg (ψ : RepresentationSpace) : 0 ≤ defectPotentialQuadraticTerm firstRepBasePointAtOne ψ :=
  coeff_quadratic_nonneg_of_forall_nonneg (a3 := defectPotentialCubicTerm firstRepBasePointAtOne ψ) (a4 := defectPotentialQuarticTerm ψ) fun t => by
    rw [← defectPotential_firstRepBasePointAtOne_add_smul]; exact defectPotential_nonneg _

def polarizedMomentForm (ψ w : RepresentationSpace) : ℝ := ∑ k, (8 * ⟪InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings (bifundamentalDoubletFirstRep.polarizedMomentMap k firstRepBasePointAtOne ψ), bifundamentalDoubletFirstRep.polarizedMomentMap k firstRepBasePointAtOne w⟫ +
  4 * ⟪InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings (bifundamentalDoubletFirstRep.momentMap firstRepBasePointAtOne k), bifundamentalDoubletFirstRep.polarizedMomentMap k ψ w⟫) - 4 * ⟪ψ, w⟫

theorem inner_add_smul_self_add_inner_expand (x y a m1 m2 m3 : InfinitesimalGaugeAlgebra 2 2) (t : ℝ) :
    4 * ⟪InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings (x + t • y), x + t • y⟫ + 2 * ⟪a, m1 + (2 * t) • m2 + t ^ 2 • m3⟫ =
      (4 * ⟪InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings x, x⟫ + 2 * ⟪a, m1⟫) + t * (8 * ⟪InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings x, y⟫ + 4 * ⟪a, m2⟫) +
      t ^ 2 * (4 * ⟪InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings y, y⟫ + 2 * ⟪a, m3⟫) := by
  have hs : ⟪InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings y, x⟫ = ⟪InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings x, y⟫ := by
    rw [InfinitesimalGaugeAlgebra.inner_couplingScale, real_inner_comm]
  simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, hs]
  ring

theorem defectPotentialQuadraticTerm_add_smul (ψ w : RepresentationSpace) (t : ℝ) :
    defectPotentialQuadraticTerm firstRepBasePointAtOne (ψ + t • w) = defectPotentialQuadraticTerm firstRepBasePointAtOne ψ + t * polarizedMomentForm ψ w + t ^ 2 * defectPotentialQuadraticTerm firstRepBasePointAtOne w := by
  have e : ∀ k, bifundamentalDoubletFirstRep.polarizedMomentMap k firstRepBasePointAtOne (ψ + t • w) = bifundamentalDoubletFirstRep.polarizedMomentMap k firstRepBasePointAtOne ψ + t • bifundamentalDoubletFirstRep.polarizedMomentMap k firstRepBasePointAtOne w :=
    fun k => by simp only [map_add, map_smul]
  simp only [defectPotentialQuadraticTerm, polarizedMomentForm, e, momentMap_add_smul, inner_add_smul_self_add_inner_expand, norm_add_smul_sq, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  ring

theorem polarizedMomentForm_eq_zero_of_quadraticTerm_eq_zero {ψ : RepresentationSpace} (h : defectPotentialQuadraticTerm firstRepBasePointAtOne ψ = 0) (w : RepresentationSpace) : polarizedMomentForm ψ w = 0 :=
  coeff_linear_eq_zero_of_forall_nonneg (a2 := defectPotentialQuadraticTerm firstRepBasePointAtOne w) (a3 := 0) (a4 := 0) fun t => by
    have := defectPotentialQuadraticTerm_nonneg (ψ + t • w); rw [defectPotentialQuadraticTerm_add_smul, h] at this; linarith

def polarizedMomentOperator (ψ : RepresentationSpace) : RepresentationSpace := ∑ k, ((2 : ℝ) • bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits k) (bifundamentalDoubletFirstRep.infinitesimalAction (InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings (bifundamentalDoubletFirstRep.polarizedMomentMap k firstRepBasePointAtOne ψ)) firstRepBasePointAtOne) +
  bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits k) (bifundamentalDoubletFirstRep.infinitesimalAction (InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings (bifundamentalDoubletFirstRep.momentMap firstRepBasePointAtOne k)) ψ)) - ψ

theorem polarizedMomentForm_eq_inner (ψ w : RepresentationSpace) : polarizedMomentForm ψ w = 4 * ⟪polarizedMomentOperator ψ, w⟫ := by
  simp only [polarizedMomentForm, polarizedMomentOperator, inner_sub_left, sum_inner, inner_add_left, real_inner_smul_left,
    inner_polarizedMomentMap, mul_sub, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun k _ => by ring

theorem polarizedMomentOperator_eq_zero_of_quadraticTerm_eq_zero {ψ : RepresentationSpace} (h : defectPotentialQuadraticTerm firstRepBasePointAtOne ψ = 0) : polarizedMomentOperator ψ = 0 := by
  have := polarizedMomentForm_eq_zero_of_quadraticTerm_eq_zero h (polarizedMomentOperator ψ); rw [polarizedMomentForm_eq_inner] at this
  have h2 : ⟪polarizedMomentOperator ψ, polarizedMomentOperator ψ⟫ = 0 := by linarith
  exact inner_self_eq_zero.mp h2

theorem quaternionicOrbitMap_apply (v : RepresentationSpace) (ξ : Fin 4 → InfinitesimalGaugeAlgebra 2 2) :
    bifundamentalDoubletFirstRep.quaternionicOrbitMap v ξ = ∑ m, bifundamentalDoubletFirstRep.quaternionMul (quaternionBasis m) (bifundamentalDoubletFirstRep.infinitesimalAction (ξ m) v) := by
  simp [QuaternionicRepresentation.quaternionicOrbitMap]

theorem quaternionBasis_zero : quaternionBasis 0 = 1 := by ext <;> simp [quaternionBasis]
theorem quaternionBasis_one : quaternionBasis 1 = imaginaryUnits 0 := by ext <;> simp [quaternionBasis, imaginaryUnits]

theorem infinitesimalAction_diagonalImagUnit_sub_eq_bracket (hk : bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 0) firstRepBasePointAtOne + bifundamentalDoubletFirstRep.infinitesimalAction diagonalImagUnit firstRepBasePointAtOne = 0) (η₀ η₁ : InfinitesimalGaugeAlgebra 2 2) :
    bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 0) (bifundamentalDoubletFirstRep.infinitesimalAction diagonalImagUnit (bifundamentalDoubletFirstRep.infinitesimalAction η₀ firstRepBasePointAtOne + bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 0) (bifundamentalDoubletFirstRep.infinitesimalAction η₁ firstRepBasePointAtOne))) -
        (bifundamentalDoubletFirstRep.infinitesimalAction η₀ firstRepBasePointAtOne + bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 0) (bifundamentalDoubletFirstRep.infinitesimalAction η₁ firstRepBasePointAtOne)) =
      bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 0) (bifundamentalDoubletFirstRep.infinitesimalAction (InfinitesimalGaugeAlgebra.bracket diagonalImagUnit η₀) firstRepBasePointAtOne) - bifundamentalDoubletFirstRep.infinitesimalAction (InfinitesimalGaugeAlgebra.bracket diagonalImagUnit η₁) firstRepBasePointAtOne := by
  have hk' : bifundamentalDoubletFirstRep.infinitesimalAction diagonalImagUnit firstRepBasePointAtOne = -(bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 0) firstRepBasePointAtOne) := by
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact hk
  have br_ap : ∀ (η : InfinitesimalGaugeAlgebra 2 2) (x : RepresentationSpace), bifundamentalDoubletFirstRep.infinitesimalAction (InfinitesimalGaugeAlgebra.bracket diagonalImagUnit η) x =
      bifundamentalDoubletFirstRep.infinitesimalAction diagonalImagUnit (bifundamentalDoubletFirstRep.infinitesimalAction η x) - bifundamentalDoubletFirstRep.infinitesimalAction η (bifundamentalDoubletFirstRep.infinitesimalAction diagonalImagUnit x) := by
    intro η x; rw [isQuaternionicUnitary_bifundamentalDoubletFirstRep.infinitesimalAction_bracket]; rfl
  have comm : ∀ (η : InfinitesimalGaugeAlgebra 2 2) (x : RepresentationSpace),
      bifundamentalDoubletFirstRep.infinitesimalAction η (bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 0) x) = bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 0) (bifundamentalDoubletFirstRep.infinitesimalAction η x) :=
    fun η x => MonopoleEquations.QuaternionicActionDerivative.infinitesimalAction_quaternionMul_apply isQuaternionicUnitary_bifundamentalDoubletFirstRep η (imaginaryUnits 0) x
  have e0 : bifundamentalDoubletFirstRep.infinitesimalAction diagonalImagUnit (bifundamentalDoubletFirstRep.infinitesimalAction η₀ firstRepBasePointAtOne) =
      bifundamentalDoubletFirstRep.infinitesimalAction (InfinitesimalGaugeAlgebra.bracket diagonalImagUnit η₀) firstRepBasePointAtOne - bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 0) (bifundamentalDoubletFirstRep.infinitesimalAction η₀ firstRepBasePointAtOne) := by
    rw [br_ap, hk', map_neg, comm]; abel
  have e1 : bifundamentalDoubletFirstRep.infinitesimalAction diagonalImagUnit (bifundamentalDoubletFirstRep.infinitesimalAction η₁ firstRepBasePointAtOne) =
      bifundamentalDoubletFirstRep.infinitesimalAction (InfinitesimalGaugeAlgebra.bracket diagonalImagUnit η₁) firstRepBasePointAtOne - bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 0) (bifundamentalDoubletFirstRep.infinitesimalAction η₁ firstRepBasePointAtOne) := by
    rw [br_ap, hk', map_neg, comm]; abel
  rw [map_add, map_add, e0, comm diagonalImagUnit, e1, map_sub, map_sub, map_sub]
  simp only [quaternionMul_imaginaryUnits_zero_quaternionMul, map_neg, neg_neg]; abel

end MonopoleEquations.DefectPotentialExpansion
