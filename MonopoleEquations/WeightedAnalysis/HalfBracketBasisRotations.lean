import MonopoleEquations.WeightedAnalysis.ModelCoefficientProperties
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
import MonopoleEquations.WeightedAnalysis.CosAddSinMulFixedVectors
open scoped Quaternion RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath
namespace ExponentialProductFixedVectors

def halfBracketBasis (i : Fin 2) : GaugeAlgebra →L[ℝ] GaugeAlgebra := (1 / 2 : ℝ) • InfinitesimalGaugeAlgebra.bracket (InfinitesimalGaugeAlgebra.basisVector (.inl (i, 1)))

theorem halfBracketBasis_apply_inl (i a : Fin 2) (k : Fin 3) (η : GaugeAlgebra) :
    halfBracketBasis i η (.inl (a, k)) = if a = i then ![η (.inl (a, 2)), 0, -η (.inl (a, 0))] k else 0 := by
  simp only [halfBracketBasis, ContinuousLinearMap.smul_apply, PiLp.smul_apply, InfinitesimalGaugeAlgebra.bracket_inl, smul_eq_mul]
  fin_cases a <;> fin_cases i <;> fin_cases k <;> simp [cross_apply, InfinitesimalGaugeAlgebra.basisVector]

theorem halfBracketBasis_apply_inr (i : Fin 2) (b : Fin 2) (η : GaugeAlgebra) : halfBracketBasis i η (.inr b) = 0 := by
  simp [halfBracketBasis, InfinitesimalGaugeAlgebra.bracket_inr]

theorem halfBracketBasis_cube (i : Fin 2) : halfBracketBasis i * halfBracketBasis i * halfBracketBasis i = -halfBracketBasis i := by
  ext η (⟨a, k⟩ | b)
  · simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.neg_apply, PiLp.neg_apply, halfBracketBasis_apply_inl]
    fin_cases a <;> fin_cases i <;> fin_cases k <;> simp
  · simp [halfBracketBasis_apply_inr]

theorem halfBracketBasis_zero_mul_one : halfBracketBasis 0 * halfBracketBasis 1 = 0 := by
  ext η (⟨a, k⟩ | b)
  · simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.zero_apply, PiLp.zero_apply, halfBracketBasis_apply_inl]
    fin_cases a <;> fin_cases k <;> simp
  · simp [halfBracketBasis_apply_inr]

theorem halfBracketBasis_one_mul_zero : halfBracketBasis 1 * halfBracketBasis 0 = 0 := by
  ext η (⟨a, k⟩ | b)
  · simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.zero_apply, PiLp.zero_apply, halfBracketBasis_apply_inl]
    fin_cases a <;> fin_cases k <;> simp
  · simp [halfBracketBasis_apply_inr]

theorem bracket_torusVector (y : Fin 4 → ℝ) : InfinitesimalGaugeAlgebra.bracket (torusVector y) = (2 * y 0) • halfBracketBasis 0 + (2 * y 1) • halfBracketBasis 1 := by
  ext η (⟨a, k⟩ | b)
  · simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, halfBracketBasis_apply_inl, InfinitesimalGaugeAlgebra.bracket_inl]
    fin_cases a <;> fin_cases k <;> simp [torusVector, cross_apply, InfinitesimalGaugeAlgebra.basisVector] <;> ring
  · simp [halfBracketBasis_apply_inr, InfinitesimalGaugeAlgebra.bracket_inr]

theorem adjointAction_imaginaryUnitGauge : InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge = 1 + (2 : ℝ) • (halfBracketBasis 0 * halfBracketBasis 0) + (2 : ℝ) • (halfBracketBasis 1 * halfBracketBasis 1) := by
  ext η (⟨a, k⟩ | b)
  · simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, ContinuousLinearMap.mul_apply, ContinuousLinearMap.one_apply, halfBracketBasis_apply_inl,
      InfinitesimalGaugeAlgebra.adjointAction_inl]
    fin_cases a <;> fin_cases k <;> simp [imaginaryUnitGauge, conjImMatrix, imCoords, imaginaryUnits, Fin.sum_univ_three] <;> ring
  · simp [halfBracketBasis_apply_inr, InfinitesimalGaugeAlgebra.adjointAction_inr, imaginaryUnitGauge]

abbrev GaugeAlgebraPair : Type := GaugeAlgebra × GaugeAlgebra
def prodComplexStructure : GaugeAlgebraPair →L[ℝ] GaugeAlgebraPair := (-(ContinuousLinearMap.snd ℝ GaugeAlgebra GaugeAlgebra)).prod (ContinuousLinearMap.fst ℝ GaugeAlgebra GaugeAlgebra)
def rotationProdMap (i : Fin 2) : GaugeAlgebraPair →L[ℝ] GaugeAlgebraPair := (halfBracketBasis i).prodMap (halfBracketBasis i)

theorem prodComplexStructure_apply (w : GaugeAlgebraPair) : prodComplexStructure w = (-w.2, w.1) := rfl
theorem rotationProdMap_apply (i : Fin 2) (w : GaugeAlgebraPair) : rotationProdMap i w = (halfBracketBasis i w.1, halfBracketBasis i w.2) := rfl

theorem halfBracketBasis_apply_apply_apply (i : Fin 2) (x : GaugeAlgebra) : halfBracketBasis i (halfBracketBasis i (halfBracketBasis i x)) = -halfBracketBasis i x := by
  rw [← ContinuousLinearMap.mul_apply, ← ContinuousLinearMap.mul_apply, halfBracketBasis_cube]; rfl
theorem halfBracketBasis_zero_apply_one_apply (x : GaugeAlgebra) : halfBracketBasis 0 (halfBracketBasis 1 x) = 0 := by
  rw [← ContinuousLinearMap.mul_apply, halfBracketBasis_zero_mul_one]; rfl
theorem halfBracketBasis_one_apply_zero_apply (x : GaugeAlgebra) : halfBracketBasis 1 (halfBracketBasis 0 x) = 0 := by
  rw [← ContinuousLinearMap.mul_apply, halfBracketBasis_one_mul_zero]; rfl

theorem prodComplexStructure_mul_self : prodComplexStructure * prodComplexStructure = -1 := by
  ext w <;> simp [prodComplexStructure_apply]
theorem rotationProdMap_cube (i : Fin 2) : rotationProdMap i * rotationProdMap i * rotationProdMap i = -rotationProdMap i := by
  ext w <;> simp [rotationProdMap_apply, halfBracketBasis_apply_apply_apply]
theorem rotationProdMap_zero_mul_one : rotationProdMap 0 * rotationProdMap 1 = 0 := by
  ext w <;> simp [rotationProdMap_apply, halfBracketBasis_zero_apply_one_apply]
theorem rotationProdMap_one_mul_zero : rotationProdMap 1 * rotationProdMap 0 = 0 := by
  ext w <;> simp [rotationProdMap_apply, halfBracketBasis_one_apply_zero_apply]
theorem commute_prodComplexStructure_rotationProdMap (i : Fin 2) : Commute prodComplexStructure (rotationProdMap i) := by
  show prodComplexStructure * rotationProdMap i = rotationProdMap i * prodComplexStructure
  ext w <;> simp [rotationProdMap_apply, prodComplexStructure_apply]
theorem commute_rotationProdMap_zero_one : Commute (rotationProdMap 0) (rotationProdMap 1) := by
  show rotationProdMap 0 * rotationProdMap 1 = rotationProdMap 1 * rotationProdMap 0
  rw [rotationProdMap_zero_mul_one, rotationProdMap_one_mul_zero]
theorem prodMap_bracket_torusVector (y : Fin 4 → ℝ) :
    (InfinitesimalGaugeAlgebra.bracket (torusVector y)).prodMap (InfinitesimalGaugeAlgebra.bracket (torusVector y)) = (2 * y 0) • rotationProdMap 0 + (2 * y 1) • rotationProdMap 1 := by
  ext w <;> simp [rotationProdMap_apply, bracket_torusVector]
theorem prodMap_adjointAction_imaginaryUnitGauge :
    (InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge).prodMap (InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge) = 1 + (2 : ℝ) • (rotationProdMap 0 * rotationProdMap 0) + (2 : ℝ) • (rotationProdMap 1 * rotationProdMap 1) := by
  ext w <;> simp [rotationProdMap_apply, adjointAction_imaginaryUnitGauge]

theorem rotationProdMap_cube_apply (i : Fin 2) (x : GaugeAlgebraPair) : rotationProdMap i (rotationProdMap i (rotationProdMap i x)) = -rotationProdMap i x := by
  rw [← ContinuousLinearMap.mul_apply, ← ContinuousLinearMap.mul_apply, rotationProdMap_cube]; rfl
theorem rotationProdMap_zero_apply_rotationProdMap_one (x : GaugeAlgebraPair) : rotationProdMap 0 (rotationProdMap 1 x) = 0 := by
  rw [← ContinuousLinearMap.mul_apply, rotationProdMap_zero_mul_one]; rfl
theorem rotationProdMap_one_apply_rotationProdMap_zero (x : GaugeAlgebraPair) : rotationProdMap 1 (rotationProdMap 0 x) = 0 := by
  rw [← ContinuousLinearMap.mul_apply, rotationProdMap_one_mul_zero]; rfl

theorem eq_zero_of_exp_apply_fixed_of_cos_ne_one (θ a b : ℝ) (w : GaugeAlgebraPair)
    (h : (1 + (2 : ℝ) • (rotationProdMap 0 * rotationProdMap 0) + (2 : ℝ) • (rotationProdMap 1 * rotationProdMap 1))
      (NormedSpace.exp (θ • prodComplexStructure + a • rotationProdMap 0 + b • rotationProdMap 1) w) = w)
    (h0 : Real.cos θ ≠ 1) (ha : ∀ ε : ℝ, ε = 1 ∨ ε = -1 → Real.cos (θ + Real.pi + ε * a) ≠ 1)
    (hb : ∀ ε : ℝ, ε = 1 ∨ ε = -1 → Real.cos (θ + Real.pi + ε * b) ≠ 1) : w = 0 := by
  have hc01 := commute_rotationProdMap_zero_one
  have hJ0 := commute_prodComplexStructure_rotationProdMap 0
  have hJ1 := commute_prodComplexStructure_rotationProdMap 1
  have hexp : NormedSpace.exp (θ • prodComplexStructure + a • rotationProdMap 0 + b • rotationProdMap 1) =
      NormedSpace.exp (θ • prodComplexStructure) * NormedSpace.exp (a • rotationProdMap 0) * NormedSpace.exp (b • rotationProdMap 1) := by
    rw [exp_add_of_commute (((hJ1.smul_left θ).smul_right b).add_left ((hc01.smul_left a).smul_right b)),
      exp_add_of_commute ((hJ0.smul_left θ).smul_right a)]
  set M : GaugeAlgebraPair →L[ℝ] GaugeAlgebraPair := 1 + (2 : ℝ) • (rotationProdMap 0 * rotationProdMap 0) + (2 : ℝ) • (rotationProdMap 1 * rotationProdMap 1) with hMdef
  set Φ : GaugeAlgebraPair →L[ℝ] GaugeAlgebraPair := M * (NormedSpace.exp (θ • prodComplexStructure) * NormedSpace.exp (a • rotationProdMap 0) *
    NormedSpace.exp (b • rotationProdMap 1)) with hΦ
  have hΦw : Φ w = w := by rw [hΦ, ← hexp]; exact h
  have hMK : ∀ i, Commute M (rotationProdMap i) := by
    intro i
    have h0i : Commute (rotationProdMap 0) (rotationProdMap i) := by fin_cases i; exacts [Commute.refl _, hc01]
    have h1i : Commute (rotationProdMap 1) (rotationProdMap i) := by fin_cases i; exacts [hc01.symm, Commute.refl _]
    exact ((Commute.one_left _).add_left ((h0i.mul_left h0i).smul_left _)).add_left
      ((h1i.mul_left h1i).smul_left _)
  have hΦK : ∀ i, Commute Φ (rotationProdMap i) := by
    intro i
    have h0i : Commute (rotationProdMap 0) (rotationProdMap i) := by fin_cases i; exacts [Commute.refl _, hc01]
    have h1i : Commute (rotationProdMap 1) (rotationProdMap i) := by fin_cases i; exacts [hc01.symm, Commute.refl _]
    exact (hMK i).mul_left ((((commute_prodComplexStructure_rotationProdMap i).smul_left θ).exp_left.mul_left ((h0i.smul_left a).exp_left)).mul_left
      ((h1i.smul_left b).exp_left))
  have fix : ∀ i, Φ (rotationProdMap i (rotationProdMap i w)) = rotationProdMap i (rotationProdMap i w) := by
    intro i; rw [apply_apply_comm_of_commute (hΦK i), apply_apply_comm_of_commute (hΦK i), hΦw]
  have hK0 := rotationProdMap_cube 0
  have hK1 := rotationProdMap_cube 1
  have p00 : w + rotationProdMap 0 (rotationProdMap 0 w) + rotationProdMap 1 (rotationProdMap 1 w) = 0 := by
    set x := w + rotationProdMap 0 (rotationProdMap 0 w) + rotationProdMap 1 (rotationProdMap 1 w) with hx
    have hx0 : rotationProdMap 0 x = 0 := by simp only [hx, map_add, rotationProdMap_cube_apply, rotationProdMap_zero_apply_rotationProdMap_one]; abel
    have hx1 : rotationProdMap 1 x = 0 := by simp only [hx, map_add, rotationProdMap_cube_apply, rotationProdMap_one_apply_rotationProdMap_zero]; abel
    have hΦx : Φ x = x := by rw [hx, map_add, map_add, hΦw, fix 0, fix 1]
    rw [hΦ, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply,
      exp_smul_apply_of_apply_eq_zero hK1 hx1, exp_smul_apply_of_apply_eq_zero hK0 hx0, exp_smul_apply_of_mul_self_eq_neg_one prodComplexStructure_mul_self] at hΦx
    have hy0 : rotationProdMap 0 (cosAddSinMul θ prodComplexStructure x) = 0 := by
      simp only [cosAddSinMul_apply, map_add, map_smul, ← apply_apply_comm_of_commute hJ0, hx0, map_zero, smul_zero, add_zero]
    have hy1 : rotationProdMap 1 (cosAddSinMul θ prodComplexStructure x) = 0 := by
      simp only [cosAddSinMul_apply, map_add, map_smul, ← apply_apply_comm_of_commute hJ1, hx1, map_zero, smul_zero, add_zero]
    have hMy : M (cosAddSinMul θ prodComplexStructure x) = cosAddSinMul θ prodComplexStructure x := by
      simp only [hMdef, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.mul_apply, ContinuousLinearMap.one_apply, hy0, hy1, map_zero, smul_zero, add_zero]
    rw [hMy] at hΦx
    exact eq_zero_of_cosAddSinMul_apply_eq_self prodComplexStructure x (by rw [← ContinuousLinearMap.mul_apply, prodComplexStructure_mul_self]; rfl) θ hΦx h0
  have p0 : rotationProdMap 0 (rotationProdMap 0 w) = 0 := by
    set x := rotationProdMap 0 (rotationProdMap 0 w) with hx
    have hx1 : rotationProdMap 1 x = 0 := by rw [hx, rotationProdMap_one_apply_rotationProdMap_zero]
    have hx2 : rotationProdMap 0 (rotationProdMap 0 x) = -x := by rw [hx, ← rotationProdMap_cube_apply 0 (rotationProdMap 0 w), rotationProdMap_cube_apply]
    have hΦx : Φ x = x := fix 0
    rw [hΦ, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply,
      exp_smul_apply_of_apply_eq_zero hK1 hx1] at hΦx
    exact eq_zero_of_reflection_exp_exp_apply_eq_self prodComplexStructure (rotationProdMap 0) (rotationProdMap 1) prodComplexStructure_mul_self hK0 hJ0 hJ1 hc01 rotationProdMap_one_apply_rotationProdMap_zero x hx1 hx2 θ a hΦx
      (by simpa using ha 1 (Or.inl rfl)) (by simpa [sub_eq_add_neg] using ha (-1) (Or.inr rfl))
  have p1 : rotationProdMap 1 (rotationProdMap 1 w) = 0 := by
    set x := rotationProdMap 1 (rotationProdMap 1 w) with hx
    have hx1 : rotationProdMap 0 x = 0 := by rw [hx, rotationProdMap_zero_apply_rotationProdMap_one]
    have hx2 : rotationProdMap 1 (rotationProdMap 1 x) = -x := by rw [hx, ← rotationProdMap_cube_apply 1 (rotationProdMap 1 w), rotationProdMap_cube_apply]
    have hΦx : Φ x = x := fix 1
    have hz : rotationProdMap 0 (cosAddSinMul b (rotationProdMap 1) x) = 0 := by
      simp only [cosAddSinMul_apply, map_add, map_smul, hx1, rotationProdMap_zero_apply_rotationProdMap_one, smul_zero, add_zero]
    rw [hΦ, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply,
      exp_smul_apply_of_apply_apply_eq_neg hK1 hx2, exp_smul_apply_of_apply_eq_zero hK0 hz, ← exp_smul_apply_of_apply_apply_eq_neg hK1 hx2] at hΦx
    have hM' : M = 1 + (2 : ℝ) • (rotationProdMap 1 * rotationProdMap 1) + (2 : ℝ) • (rotationProdMap 0 * rotationProdMap 0) := by
      rw [hMdef, add_right_comm]
    rw [hM'] at hΦx
    exact eq_zero_of_reflection_exp_exp_apply_eq_self prodComplexStructure (rotationProdMap 1) (rotationProdMap 0) prodComplexStructure_mul_self hK1 hJ1 hJ0 hc01.symm rotationProdMap_zero_apply_rotationProdMap_one x hx1 hx2 θ b hΦx
      (by simpa using hb 1 (Or.inl rfl)) (by simpa [sub_eq_add_neg] using hb (-1) (Or.inr rfl))
  rw [p0, p1, add_zero, add_zero] at p00
  exact p00

end ExponentialProductFixedVectors
end MonopoleEquations
