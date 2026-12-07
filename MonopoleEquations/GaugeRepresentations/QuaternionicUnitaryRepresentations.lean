import MonopoleEquations.GaugeRepresentations.MatrixRepresentationCriterion
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
variable {r s : ℕ}

namespace MatrixRepresentationCriterion
theorem isMatrixRepresentation_bifundamentalMatrix (a b : Fin r) (c : Fin s) : IsMatrixRepresentation fun g : GaugeAmbientAlgebra r s => bifundamentalMatrix (g.1 a) (g.1 b) (g.2 c) := by
  refine IsMatrixRepresentation.real_smul_star (ι := BifundamentalIndex) (fun g i j => complexMulMatrix (g.2 c) i.1 j.1 * conjImMatrix (g.1 b) i.2 j.2) (fun g => g.1 a)
    (fun i j => (contDiff_complexMulMatrix (contDiff_snd_apply c) _ _).mul (contDiff_conjImMatrix (contDiff_fst_apply b) _ _)) (contDiff_fst_apply a) ?_ (by simp) ?_ (by simp) ?_
    (by simp)
  · rintro ⟨i1, i2⟩ ⟨j1, j2⟩
    simp only [Prod.snd_one, Prod.fst_one, Pi.one_apply, complexMulMatrix_one, conjImMatrix_one, Prod.mk.injEq]
    by_cases h1 : i1 = j1 <;> by_cases h2 : i2 = j2 <;> simp [h1, h2]
  · intro g h i j
    simp only [Prod.snd_mul, Prod.fst_mul, Pi.mul_apply, complexMulMatrix_mul, conjImMatrix_mul]
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · intro g i j
    simp only [Prod.snd_star, Prod.fst_star, Pi.star_apply, complexMulMatrix_star, conjImMatrix_star_apply_swap]

theorem isMatrixRepresentation_doubletMatrix (a : Fin r) (b : Fin s) : IsMatrixRepresentation fun g : GaugeAmbientAlgebra r s => doubletMatrix (g.1 a) (g.2 b) := by
  refine IsMatrixRepresentation.real_smul_star (ι := Fin 2) (fun g i j => complexMulMatrix (g.2 b) i j) (fun g => g.1 a)
    (fun i j => contDiff_complexMulMatrix (contDiff_snd_apply b) _ _) (contDiff_fst_apply a) ?_ (by simp) ?_ (by simp) ?_ (by simp)
  · intro i j; simp [complexMulMatrix_one]
  · intro g h i j; simp [complexMulMatrix_mul]
  · intro g i j; simp only [Prod.snd_star, Pi.star_apply, complexMulMatrix_star]

theorem isMatrixRepresentation_trifundamentalHalfMatrix (a b c : Fin r) : IsMatrixRepresentation fun g : GaugeAmbientAlgebra r s => trifundamentalHalfMatrix (g.1 a) (g.1 b) (g.1 c) := by
  refine IsMatrixRepresentation.real_smul_star (ι := Fin 4) (fun g m n => leftRightMulMatrix (g.1 b) (g.1 c) m n) (fun g => g.1 a)
    (fun m n => contDiff_leftRightMulMatrix (contDiff_fst_apply b) (contDiff_fst_apply c) _ _) (contDiff_fst_apply a) ?_ (by simp) ?_ (by simp) ?_ (by simp)
  · intro i j; simp [leftRightMulMatrix_one]
  · intro g h i j; simp [leftRightMulMatrix_mul]
  · intro g i j; simp [leftRightMulMatrix_star]

theorem isMatrixRepresentation_star_complexToQuaternion : IsMatrixRepresentation (ι := Fin 1) fun g : GaugeAmbientAlgebra 0 1 => fun i j => (if i = j then (1 : ℝ) else 0) • star (complexToQuaternion (g.2 0)) := by
  refine IsMatrixRepresentation.real_smul_star (ι := Fin 1) (fun _ i j => if i = j then (1 : ℝ) else 0) (fun g => complexToQuaternion (g.2 0))
    (fun i j => contDiff_const) ((LinearMap.toContinuousLinearMap complexToQuaternion).contDiff.comp (contDiff_snd_apply 0)) (fun _ _ => rfl) ?_ ?_ ?_
    (fun _ _ _ => by simp [eq_comm]) ?_
  · ext <;> simp [complexToQuaternion]
  · intro g h i j; fin_cases i; fin_cases j; simp
  · intro g h; ext <;> simp [complexToQuaternion]
  · intro g; ext <;> simp [complexToQuaternion]
end MatrixRepresentationCriterion

open MatrixRepresentationCriterion

theorem bifundamentalRep_isQuaternionicUnitary : BifundamentalRepIsQuaternionicUnitary := (isMatrixRepresentation_bifundamentalMatrix 0 1 0).ofMatrix_isQuaternionicUnitary
theorem isQuaternionicUnitary_bifundamentalDoubletFirstRep : BifundamentalDoubletFirstRepIsQuaternionicUnitary := ((isMatrixRepresentation_bifundamentalMatrix 0 1 0).blockDiagonal (isMatrixRepresentation_doubletMatrix 0 1)).ofMatrix_isQuaternionicUnitary
theorem bifundamentalDoubletSecondRep_isQuaternionicUnitary : BifundamentalDoubletSecondRepIsQuaternionicUnitary := ((isMatrixRepresentation_bifundamentalMatrix 0 1 0).blockDiagonal (isMatrixRepresentation_doubletMatrix 1 1)).ofMatrix_isQuaternionicUnitary
theorem bifundamentalTrifundamentalRep_isQuaternionicUnitary : BifundamentalTrifundamentalRepIsQuaternionicUnitary := ((isMatrixRepresentation_bifundamentalMatrix 0 1 0).blockDiagonal (isMatrixRepresentation_trifundamentalHalfMatrix 0 1 2)).ofMatrix_isQuaternionicUnitary
theorem circleQuaternionRep_isQuaternionicUnitary : CircleQuaternionRepIsQuaternionicUnitary := by
  have e : circleQuaternionRep = QuaternionicRepresentation.ofMatrix fun g : GaugeAmbientAlgebra 0 1 => fun i j : Fin 1 =>
      (if i = j then (1 : ℝ) else 0) • star (complexToQuaternion (g.2 0)) := by
    unfold circleQuaternionRep; congr 1; funext g i j; fin_cases i; fin_cases j; ext <;> simp [complexToQuaternion]
  unfold CircleQuaternionRepIsQuaternionicUnitary; rw [e]; exact isMatrixRepresentation_star_complexToQuaternion.ofMatrix_isQuaternionicUnitary

instance instFactBifundamentalRepIsQuaternionicUnitary : Fact BifundamentalRepIsQuaternionicUnitary := ⟨bifundamentalRep_isQuaternionicUnitary⟩
instance instFactBifundamentalDoubletFirstRepIsQuaternionicUnitary : Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary := ⟨isQuaternionicUnitary_bifundamentalDoubletFirstRep⟩
instance instFactBifundamentalDoubletSecondRepIsQuaternionicUnitary : Fact BifundamentalDoubletSecondRepIsQuaternionicUnitary := ⟨bifundamentalDoubletSecondRep_isQuaternionicUnitary⟩
instance instFactBifundamentalTrifundamentalRepIsQuaternionicUnitary : Fact BifundamentalTrifundamentalRepIsQuaternionicUnitary := ⟨bifundamentalTrifundamentalRep_isQuaternionicUnitary⟩
instance instFactCircleQuaternionRepIsQuaternionicUnitary : Fact CircleQuaternionRepIsQuaternionicUnitary := ⟨circleQuaternionRep_isQuaternionicUnitary⟩
end MonopoleEquations
