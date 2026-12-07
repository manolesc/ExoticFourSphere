import MonopoleEquations.GaugeRepresentations.PolarizedMomentForm
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations.DefectPotentialExpansion
open MonopoleEquations

theorem polarizedMomentOperator_eq_of_polarizedMomentMap_eq_zero {ψ : RepresentationSpace} (h1 : bifundamentalDoubletFirstRep.polarizedMomentMap 1 firstRepBasePointAtOne ψ = 0) (h2 : bifundamentalDoubletFirstRep.polarizedMomentMap 2 firstRepBasePointAtOne ψ = 0) :
    polarizedMomentOperator ψ = (2 : ℝ) • bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 0) (bifundamentalDoubletFirstRep.infinitesimalAction (InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings (bifundamentalDoubletFirstRep.polarizedMomentMap 0 firstRepBasePointAtOne ψ)) firstRepBasePointAtOne) +
      (bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 0) (bifundamentalDoubletFirstRep.infinitesimalAction diagonalImagUnit ψ) - ψ) := by
  simp only [polarizedMomentOperator, Fin.sum_univ_three, h1, h2, couplingScale_momentMap_firstRepBasePointAtOne, map_zero, ContinuousLinearMap.zero_apply,
    smul_zero, add_zero, if_true]
  simp
  abel

theorem eq_zero_of_mem_normalSlice_of_polarizedMomentMap_eq_zero [Fact ExistsSeedCoordinates] {ψ : RepresentationSpace} (hs : ψ ∈ normalSlice) (h0 : defectPotentialQuadraticTerm firstRepBasePointAtOne ψ = 0)
    (h1 : bifundamentalDoubletFirstRep.polarizedMomentMap 1 firstRepBasePointAtOne ψ = 0) (h2 : bifundamentalDoubletFirstRep.polarizedMomentMap 2 firstRepBasePointAtOne ψ = 0) : ψ = 0 := by
  obtain ⟨η, A, m, hS⟩ := (Fact.out : ExistsSeedCoordinates)
  have hm := hS.constant_pos
  have hD : (2 : ℝ) • bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 0) (bifundamentalDoubletFirstRep.infinitesimalAction (InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings (bifundamentalDoubletFirstRep.polarizedMomentMap 0 firstRepBasePointAtOne ψ)) firstRepBasePointAtOne) +
      (bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 0) (bifundamentalDoubletFirstRep.infinitesimalAction diagonalImagUnit ψ) - ψ) = 0 := by
    rw [← polarizedMomentOperator_eq_of_polarizedMomentMap_eq_zero h1 h2]; exact polarizedMomentOperator_eq_zero_of_quadraticTerm_eq_zero h0
  have h23 := hS.sq_norm_second_third_le_polarizedMomentMap ψ
  rw [h1, h2, inner_zero_left, inner_zero_left, add_zero] at h23
  have hsum : ‖η ψ 2‖ ^ 2 + ‖η ψ 3‖ ^ 2 ≤ 0 := by
    by_contra hc; push Not at hc; nlinarith [mul_pos hm hc]
  have e2 : η ψ 2 = 0 := by
    have : ‖η ψ 2‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖η ψ 2‖, sq_nonneg ‖η ψ 3‖]
    simpa using this
  have e3 : η ψ 3 = 0 := by
    have : ‖η ψ 3‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖η ψ 2‖, sq_nonneg ‖η ψ 3‖]
    simpa using this
  have hψ : ψ = bifundamentalDoubletFirstRep.infinitesimalAction (η ψ 0) firstRepBasePointAtOne + bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 0) (bifundamentalDoubletFirstRep.infinitesimalAction (η ψ 1) firstRepBasePointAtOne) := by
    have := hS.rightInverse_quaternionicOrbitMap ψ
    rw [quaternionicOrbitMap_apply, Fin.sum_univ_four, e2, e3, quaternionBasis_zero, quaternionBasis_one, isQuaternionicUnitary_bifundamentalDoubletFirstRep.quaternionMul_one] at this
    simp only [map_zero, ContinuousLinearMap.zero_apply, add_zero, ContinuousLinearMap.one_apply] at this
    exact this.symm
  have hc := infinitesimalAction_diagonalImagUnit_sub_eq_bracket hS.reducedConnection_seed_eq_zero (η ψ 0) (η ψ 1)
  rw [← hψ] at hc
  rw [hc] at hD
  set ξ : Fin 4 → InfinitesimalGaugeAlgebra 2 2 := ![-(InfinitesimalGaugeAlgebra.bracket diagonalImagUnit (η ψ 1)),
    (2 : ℝ) • InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings (bifundamentalDoubletFirstRep.polarizedMomentMap 0 firstRepBasePointAtOne ψ) + InfinitesimalGaugeAlgebra.bracket diagonalImagUnit (η ψ 0), 0, 0] with hξ
  have hM : bifundamentalDoubletFirstRep.quaternionicOrbitMap firstRepBasePointAtOne ξ = 0 := by
    rw [← hD, quaternionicOrbitMap_apply, Fin.sum_univ_four, quaternionBasis_zero, quaternionBasis_one, isQuaternionicUnitary_bifundamentalDoubletFirstRep.quaternionMul_one]
    simp [hξ, map_add, map_smul, map_neg]
    abel
  have hl := hS.leftInverse_quaternionicOrbitMap ξ
  rw [hM, map_zero] at hl
  have hl1 := congrFun hl 1
  simp [hξ] at hl1
  have hb : InfinitesimalGaugeAlgebra.bracket diagonalImagUnit (η ψ 0) = -((2 : ℝ) • InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings (bifundamentalDoubletFirstRep.polarizedMomentMap 0 firstRepBasePointAtOne ψ)) :=
    eq_neg_of_add_eq_zero_right hl1.symm
  have hp1 := hS.sq_norm_first_le_polarizedMomentMap ψ hs 1 (by norm_num)
  rw [hb, map_neg, map_smul, couplingScale_inv_couplingScale, inner_neg_left, real_inner_smul_left] at hp1
  have n1 : ‖η ψ 1‖ ^ 2 ≤ 0 := by
    by_contra hc; push Not at hc; nlinarith [mul_pos hm hc]
  have e1 : η ψ 1 = 0 := by
    have : ‖η ψ 1‖ ^ 2 = 0 := le_antisymm n1 (sq_nonneg _)
    simpa using this
  have e0 : η ψ 0 = 0 := by rw [(hS.mem_normalSlice_iff ψ).mp hs, e1, map_zero]
  rw [hψ, e0, e1]; simp

def expansionQuadraticTerm (ψ : RepresentationSpace) : ℝ := defectPotentialQuadraticTerm firstRepBasePointAtOne ψ + 2 / 3 * (2 * ⟪firstRepBasePointAtOne, ψ⟫) ^ 2 +
  (4 * ‖bifundamentalDoubletFirstRep.polarizedMomentMap 1 firstRepBasePointAtOne ψ‖ ^ 2 + 4 * ‖bifundamentalDoubletFirstRep.polarizedMomentMap 2 firstRepBasePointAtOne ψ‖ ^ 2)
def expansionCubicTerm (ψ : RepresentationSpace) : ℝ := defectPotentialCubicTerm firstRepBasePointAtOne ψ + 2 / 3 * (2 * (2 * ⟪firstRepBasePointAtOne, ψ⟫) * ‖ψ‖ ^ 2) +
  (4 * ⟪bifundamentalDoubletFirstRep.polarizedMomentMap 1 firstRepBasePointAtOne ψ, bifundamentalDoubletFirstRep.momentMap ψ 1⟫ + 4 * ⟪bifundamentalDoubletFirstRep.polarizedMomentMap 2 firstRepBasePointAtOne ψ, bifundamentalDoubletFirstRep.momentMap ψ 2⟫)
def expansionQuarticTerm (ψ : RepresentationSpace) : ℝ := defectPotentialQuarticTerm ψ + 2 / 3 * ‖ψ‖ ^ 4 + (‖bifundamentalDoubletFirstRep.momentMap ψ 1‖ ^ 2 + ‖bifundamentalDoubletFirstRep.momentMap ψ 2‖ ^ 2)

theorem norm_two_mul_smul_add_sq_smul_sq (y z : InfinitesimalGaugeAlgebra 2 2) (t : ℝ) :
    ‖(2 * t) • y + t ^ 2 • z‖ ^ 2 = t ^ 2 * (4 * ‖y‖ ^ 2) + t ^ 3 * (4 * ⟪y, z⟫) + t ^ 4 * ‖z‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
    mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]; ring

theorem seedOrbitPolynomial_add_smul_eq (ψ : RepresentationSpace) (t : ℝ) :
    seedOrbitPolynomial (firstRepBasePointAtOne + t • ψ) = t ^ 2 * expansionQuadraticTerm ψ + t ^ 3 * expansionCubicTerm ψ + t ^ 4 * expansionQuarticTerm ψ := by
  rw [seedOrbitPolynomial_eq_defectPotential_add, defectPotential_firstRepBasePointAtOne_add_smul, norm_add_smul_sq, norm_firstRepBasePointAtOne_sq, momentMap_add_smul, momentMap_add_smul,
    momentMap_firstRepBasePointAtOne_one_two_eq_zero.1, momentMap_firstRepBasePointAtOne_one_two_eq_zero.2, zero_add, zero_add, norm_two_mul_smul_add_sq_smul_sq, norm_two_mul_smul_add_sq_smul_sq]
  simp only [expansionQuadraticTerm, expansionCubicTerm, expansionQuarticTerm]; ring

theorem expansionQuadraticTerm_nonneg (ψ : RepresentationSpace) : 0 ≤ expansionQuadraticTerm ψ := by
  have := defectPotentialQuadraticTerm_nonneg ψ; unfold expansionQuadraticTerm; positivity

theorem expansionQuadraticTerm_pos_of_mem_normalSlice [Fact ExistsSeedCoordinates] {ψ : RepresentationSpace} (hs : ψ ∈ normalSlice) (hne : ψ ≠ 0) : 0 < expansionQuadraticTerm ψ := by
  refine lt_of_le_of_ne (expansionQuadraticTerm_nonneg ψ) fun h => hne ?_
  have ha := defectPotentialQuadraticTerm_nonneg ψ
  have hq : expansionQuadraticTerm ψ = 0 := h.symm
  unfold expansionQuadraticTerm at hq
  have s1 := sq_nonneg (2 * ⟪firstRepBasePointAtOne, ψ⟫)
  have s2 := sq_nonneg ‖bifundamentalDoubletFirstRep.polarizedMomentMap 1 firstRepBasePointAtOne ψ‖
  have s3 := sq_nonneg ‖bifundamentalDoubletFirstRep.polarizedMomentMap 2 firstRepBasePointAtOne ψ‖
  have h0 : defectPotentialQuadraticTerm firstRepBasePointAtOne ψ = 0 := by nlinarith
  have h1 : ‖bifundamentalDoubletFirstRep.polarizedMomentMap 1 firstRepBasePointAtOne ψ‖ ^ 2 = 0 := by nlinarith
  have h2 : ‖bifundamentalDoubletFirstRep.polarizedMomentMap 2 firstRepBasePointAtOne ψ‖ ^ 2 = 0 := by nlinarith
  exact eq_zero_of_mem_normalSlice_of_polarizedMomentMap_eq_zero hs h0 (by simpa using h1) (by simpa using h2)

theorem continuous_expansionTerms : Continuous expansionQuadraticTerm ∧ Continuous expansionCubicTerm ∧ Continuous expansionQuarticTerm := by
  have hm2 : ∀ k, Continuous fun ψ : RepresentationSpace => bifundamentalDoubletFirstRep.polarizedMomentMap k firstRepBasePointAtOne ψ := fun k => (bifundamentalDoubletFirstRep.polarizedMomentMap k firstRepBasePointAtOne).continuous
  have hm : ∀ k, Continuous fun ψ : RepresentationSpace => bifundamentalDoubletFirstRep.momentMap ψ k := fun k => (bifundamentalDoubletFirstRep.contDiff_momentMap k).continuous
  refine ⟨?_, ?_, ?_⟩
  · unfold expansionQuadraticTerm defectPotentialQuadraticTerm; fun_prop
  · unfold expansionCubicTerm defectPotentialCubicTerm; fun_prop
  · unfold expansionQuarticTerm defectPotentialQuarticTerm; fun_prop

end MonopoleEquations.DefectPotentialExpansion
