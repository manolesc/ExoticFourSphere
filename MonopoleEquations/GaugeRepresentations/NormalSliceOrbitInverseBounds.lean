import MonopoleEquations.GaugeRepresentations.OrbitMapInverseNormalSlice
open scoped Quaternion RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace QuaternionicOrbitMapInverse
open FirstRepOrbitMapInjectivity

theorem norm_sq_eq_sum_sq (w : InfinitesimalGaugeAlgebra 2 2) : ‖w‖ ^ 2 = w (.inl (0, 0)) ^ 2 + w (.inl (0, 1)) ^ 2 + w (.inl (0, 2)) ^ 2
    + w (.inl (1, 0)) ^ 2 + w (.inl (1, 1)) ^ 2 + w (.inl (1, 2)) ^ 2 + w (.inr 0) ^ 2 + w (.inr 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two,
    Fin.sum_univ_three]
  ring

theorem orbitPairing_self (w : InfinitesimalGaugeAlgebra 2 2) : orbitPairing w w = ‖bifundamentalDoubletFirstRep.infinitesimalAction w firstRepBasePointAtOne‖ ^ 2 := by
  have h := inner_infinitesimalAction_quaternionMul 1 w w
  rw [bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_one] at h
  rw [show ((1 : RepresentationSpace →L[ℝ] RepresentationSpace) (bifundamentalDoubletFirstRep.infinitesimalAction w firstRepBasePointAtOne)) = bifundamentalDoubletFirstRep.infinitesimalAction w firstRepBasePointAtOne from rfl,
    real_inner_self_eq_norm_sq] at h
  rw [h]; simp

theorem norm_sq_le_orbitPairing_self (w : InfinitesimalGaugeAlgebra 2 2) : ‖w‖ ^ 2 ≤ orbitPairing w w := by
  rw [norm_sq_eq_sum_sq]; unfold orbitPairing
  nlinarith [sq_nonneg (w (.inl (0, 0)) - w (.inl (1, 0))), sq_nonneg (w (.inl (0, 0))),
    sq_nonneg (w (.inl (1, 0))), sq_nonneg (w (.inl (0, 1))), sq_nonneg (w (.inl (0, 2))),
    sq_nonneg (w (.inl (1, 1))), sq_nonneg (w (.inl (1, 2))), sq_nonneg (w (.inr 0)), sq_nonneg (w (.inr 1))]

theorem norm_le_norm_infinitesimalAction_basePoint (w : InfinitesimalGaugeAlgebra 2 2) : ‖w‖ ≤ ‖bifundamentalDoubletFirstRep.infinitesimalAction w firstRepBasePointAtOne‖ := by
  have h := norm_sq_le_orbitPairing_self w
  rw [orbitPairing_self] at h
  by_contra hc
  push_neg at hc
  nlinarith [norm_nonneg w, norm_nonneg (bifundamentalDoubletFirstRep.infinitesimalAction w firstRepBasePointAtOne)]

theorem diagonalImagUnit_inl (a : Fin 2) (l : Fin 3) : diagonalImagUnit (.inl (a, l)) = if l = 0 then 1 else 0 := by
  fin_cases a <;> fin_cases l <;> simp [diagonalImagUnit, InfinitesimalGaugeAlgebra.basisVector]

theorem bracket_diagonalImagUnit_inl (ζ : InfinitesimalGaugeAlgebra 2 2) (a : Fin 2) : InfinitesimalGaugeAlgebra.bracket diagonalImagUnit ζ (.inl (a, 0)) = 0 ∧
    InfinitesimalGaugeAlgebra.bracket diagonalImagUnit ζ (.inl (a, 1)) = -2 * ζ (.inl (a, 2)) ∧ InfinitesimalGaugeAlgebra.bracket diagonalImagUnit ζ (.inl (a, 2)) = 2 * ζ (.inl (a, 1)) := by
  simp only [InfinitesimalGaugeAlgebra.bracket_inl, diagonalImagUnit_inl]
  refine ⟨?_, ?_, ?_⟩ <;> simp [cross_apply] <;> ring

theorem sliceAdjointOperator_inl (ζ : InfinitesimalGaugeAlgebra 2 2) (a : Fin 2) : sliceAdjointOperator ζ (.inl (a, 0)) = 0 ∧
    sliceAdjointOperator ζ (.inl (a, 1)) = 1 / 3 * ζ (.inl (a, 2)) ∧ sliceAdjointOperator ζ (.inl (a, 2)) = -(1 / 3) * ζ (.inl (a, 1)) := by
  obtain ⟨h0, h1, h2⟩ := bracket_diagonalImagUnit_inl ζ a
  simp only [sliceAdjointOperator, ContinuousLinearMap.coe_smul', Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, h0, h1, h2]
  refine ⟨by ring, by ring, by ring⟩

theorem sliceAdjointOperator_inr (ζ : InfinitesimalGaugeAlgebra 2 2) (b : Fin 2) : sliceAdjointOperator ζ (.inr b) = 0 := by
  simp [sliceAdjointOperator, InfinitesimalGaugeAlgebra.bracket_inr]

theorem orbitPairing_sliceAdjointOperator (ξ ζ : InfinitesimalGaugeAlgebra 2 2) : orbitPairing ξ (sliceAdjointOperator ζ) = -orbitComplexStructureForm ξ ζ := by
  obtain ⟨a0, a1, a2⟩ := sliceAdjointOperator_inl ζ 0
  obtain ⟨b0, b1, b2⟩ := sliceAdjointOperator_inl ζ 1
  unfold orbitPairing orbitComplexStructureForm
  rw [a0, a1, a2, b0, b1, b2, sliceAdjointOperator_inr, sliceAdjointOperator_inr]
  ring

theorem orbitPairing_sub (ξ ζ ζ' : InfinitesimalGaugeAlgebra 2 2) : orbitPairing ξ (ζ - ζ') = orbitPairing ξ ζ - orbitPairing ξ ζ' := by
  unfold orbitPairing; simp only [PiLp.sub_apply]; ring

theorem mem_normalSlice_iff (φ : RepresentationSpace) : φ ∈ normalSlice ↔ orbitMapInverse φ 0 = sliceAdjointOperator (orbitMapInverse φ 1) := by
  have key : ∀ ξ, ⟪bifundamentalDoubletFirstRep.infinitesimalAction ξ firstRepBasePointAtOne, φ⟫ = orbitPairing ξ (orbitMapInverse φ 0 - sliceAdjointOperator (orbitMapInverse φ 1)) := fun ξ => by
    conv_lhs => rw [← quaternionicOrbitMap_orbitMapInverse φ]
    rw [inner_infinitesimalAction_quaternionicOrbitMap, orbitPairing_sub, orbitPairing_sliceAdjointOperator]; ring
  constructor
  · intro h
    have h0 := key (orbitMapInverse φ 0 - sliceAdjointOperator (orbitMapInverse φ 1))
    rw [h] at h0
    have h1 := norm_sq_le_orbitPairing_self (orbitMapInverse φ 0 - sliceAdjointOperator (orbitMapInverse φ 1))
    rw [← h0] at h1
    have : ‖orbitMapInverse φ 0 - sliceAdjointOperator (orbitMapInverse φ 1)‖ = 0 := by nlinarith [norm_nonneg (orbitMapInverse φ 0 - sliceAdjointOperator (orbitMapInverse φ 1))]
    exact sub_eq_zero.1 (norm_eq_zero.1 this)
  · intro h ξ
    rw [key, h, sub_self]
    unfold orbitPairing; simp

theorem inner_polarizedMomentMap_orbitMapInverse (a : Fin 3) (φ : RepresentationSpace) (ζ : InfinitesimalGaugeAlgebra 2 2) :
    ⟪bifundamentalDoubletFirstRep.polarizedMomentMap a firstRepBasePointAtOne φ, ζ⟫ = ![orbitPairing ζ (orbitMapInverse φ 1) - orbitComplexStructureForm ζ (orbitMapInverse φ 0), orbitPairing ζ (orbitMapInverse φ 2) - orbitComplexStructureForm ζ (orbitMapInverse φ 3),
      orbitComplexStructureForm ζ (orbitMapInverse φ 2) + orbitPairing ζ (orbitMapInverse φ 3)] a := by
  rw [QuaternionicRepresentation.inner_polarizedMomentMap]
  conv_lhs => rw [← quaternionicOrbitMap_orbitMapInverse φ]
  rw [inner_quaternionMul_imaginaryUnits_quaternionicOrbitMap]

theorem inner_polarizedMomentMap_one_orbitMapInverse (φ : RepresentationSpace) (ζ : InfinitesimalGaugeAlgebra 2 2) :
    ⟪bifundamentalDoubletFirstRep.polarizedMomentMap 1 firstRepBasePointAtOne φ, ζ⟫ = orbitPairing ζ (orbitMapInverse φ 2) - orbitComplexStructureForm ζ (orbitMapInverse φ 3) := inner_polarizedMomentMap_orbitMapInverse 1 φ ζ

theorem inner_polarizedMomentMap_two_orbitMapInverse (φ : RepresentationSpace) (ζ : InfinitesimalGaugeAlgebra 2 2) :
    ⟪bifundamentalDoubletFirstRep.polarizedMomentMap 2 firstRepBasePointAtOne φ, ζ⟫ = orbitComplexStructureForm ζ (orbitMapInverse φ 2) + orbitPairing ζ (orbitMapInverse φ 3) := inner_polarizedMomentMap_orbitMapInverse 2 φ ζ

theorem half_norm_sq_orbitMapInverse_one_le_of_mem_normalSlice (φ : RepresentationSpace) (hφ : φ ∈ normalSlice) (y : ℝ) (hy : |y| ≤ 11 / 10) : 1 / 2 * ‖orbitMapInverse φ 1‖ ^ 2 ≤
    2 * ⟪bifundamentalDoubletFirstRep.polarizedMomentMap 0 firstRepBasePointAtOne φ, orbitMapInverse φ 1⟫ + y * ⟪InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings⁻¹ (InfinitesimalGaugeAlgebra.bracket diagonalImagUnit (orbitMapInverse φ 0)), orbitMapInverse φ 1⟫ := by
  rw [inner_polarizedMomentMap_orbitMapInverse, (mem_normalSlice_iff φ).1 hφ]
  simp only [Matrix.cons_val_zero]
  generalize orbitMapInverse φ 1 = ζ
  obtain ⟨a0, a1, a2⟩ := sliceAdjointOperator_inl ζ 0
  obtain ⟨b0, b1, b2⟩ := sliceAdjointOperator_inl ζ 1
  obtain ⟨c0, c1, c2⟩ := bracket_diagonalImagUnit_inl (sliceAdjointOperator ζ) 0
  obtain ⟨d0, d1, d2⟩ := bracket_diagonalImagUnit_inl (sliceAdjointOperator ζ) 1
  rw [GaugeAlgebraBracketFormulas.inner_def, norm_sq_eq_sum_sq]
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, InfinitesimalGaugeAlgebra.couplingScale_apply, InfinitesimalGaugeAlgebra.bracket_inr]
  unfold orbitPairing orbitComplexStructureForm
  simp only [c0, c1, c2, d0, d1, d2, a0, a1, a2, b0, b1, b2, sliceAdjointOperator_inr]
  simp [firstRepCouplings, doubletCouplings, GaugeAlgebraBasisIndex.factor]
  have hy1 : -(11 / 10) ≤ y := by linarith [neg_abs_le y]
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ y + 11 / 10) (sq_nonneg (ζ (.inl (0, 1)))),
    mul_nonneg (by linarith : (0 : ℝ) ≤ y + 11 / 10) (sq_nonneg (ζ (.inl (0, 2)))),
    mul_nonneg (by linarith : (0 : ℝ) ≤ y + 11 / 10) (sq_nonneg (ζ (.inl (1, 1)))),
    mul_nonneg (by linarith : (0 : ℝ) ≤ y + 11 / 10) (sq_nonneg (ζ (.inl (1, 2)))),
    sq_nonneg (ζ (.inl (0, 0)) - ζ (.inl (1, 0))), sq_nonneg (ζ (.inl (0, 0))), sq_nonneg (ζ (.inl (1, 0))),
    sq_nonneg (ζ (.inr 0)), sq_nonneg (ζ (.inr 1)), sq_nonneg (ζ (.inl (0, 1))), sq_nonneg (ζ (.inl (0, 2))),
    sq_nonneg (ζ (.inl (1, 1))), sq_nonneg (ζ (.inl (1, 2)))]

theorem half_norm_sq_orbitMapInverse_two_three_le (φ : RepresentationSpace) : 1 / 2 * (‖orbitMapInverse φ 2‖ ^ 2 + ‖orbitMapInverse φ 3‖ ^ 2) ≤
    ⟪bifundamentalDoubletFirstRep.polarizedMomentMap 1 firstRepBasePointAtOne φ, orbitMapInverse φ 2⟫ + ⟪bifundamentalDoubletFirstRep.polarizedMomentMap 2 firstRepBasePointAtOne φ, orbitMapInverse φ 3⟫ := by
  rw [inner_polarizedMomentMap_one_orbitMapInverse, inner_polarizedMomentMap_two_orbitMapInverse]
  generalize orbitMapInverse φ 2 = u
  generalize orbitMapInverse φ 3 = v
  rw [norm_sq_eq_sum_sq, norm_sq_eq_sum_sq]
  unfold orbitPairing orbitComplexStructureForm
  nlinarith [sq_nonneg (u (.inl (0, 0)) - u (.inl (1, 0))), sq_nonneg (v (.inl (0, 0)) - v (.inl (1, 0))),
    sq_nonneg (u (.inl (0, 1)) + v (.inl (0, 2))), sq_nonneg (u (.inl (0, 2)) - v (.inl (0, 1))),
    sq_nonneg (u (.inl (1, 1)) + v (.inl (1, 2))), sq_nonneg (u (.inl (1, 2)) - v (.inl (1, 1))),
    sq_nonneg (u (.inl (0, 1)) - v (.inl (0, 2))), sq_nonneg (u (.inl (0, 2)) + v (.inl (0, 1))),
    sq_nonneg (u (.inl (1, 1)) - v (.inl (1, 2))), sq_nonneg (u (.inl (1, 2)) + v (.inl (1, 1))),
    sq_nonneg (u (.inl (0, 0))), sq_nonneg (u (.inl (1, 0))), sq_nonneg (v (.inl (0, 0))), sq_nonneg (v (.inl (1, 0))),
    sq_nonneg (u (.inr 0)), sq_nonneg (u (.inr 1)), sq_nonneg (v (.inr 0)), sq_nonneg (v (.inr 1)),
    sq_nonneg (u (.inl (0, 1))), sq_nonneg (u (.inl (0, 2))), sq_nonneg (u (.inl (1, 1))), sq_nonneg (u (.inl (1, 2))),
    sq_nonneg (v (.inl (0, 1))), sq_nonneg (v (.inl (0, 2))), sq_nonneg (v (.inl (1, 1))), sq_nonneg (v (.inl (1, 2)))]

end QuaternionicOrbitMapInverse
end MonopoleEquations
