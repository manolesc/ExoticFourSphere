import ClassicalDifferentialTopology.ClassicalTopology.MappingTorusMonodromy.LinearTorusMonodromy
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Transvection

noncomputable section

open Matrix

namespace ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

namespace LinearTorusMap

open ClassicalDifferentialTopology.ClassicalTopology.LinearTorusMap (linearTorusMap linearTorusMap_apply)

variable {ι κ μ : Type}

def rectangularLinearTorusMap [Fintype κ] (A : Matrix ι κ ℤ) : C(κ → AddCircle (1 : ℝ), ι → AddCircle (1 : ℝ)) :=
  ⟨fun y i => ∑ j, A i j • y j, by fun_prop⟩

@[simp] lemma rectangularLinearTorusMap_apply [Fintype κ] (A : Matrix ι κ ℤ) (y : κ → AddCircle (1 : ℝ)) (i : ι) :
    rectangularLinearTorusMap A y i = ∑ j, A i j • y j := rfl

theorem linearTorusMap_eq_linearTorusMap_of_square [Fintype ι] (A : Matrix ι ι ℤ) : rectangularLinearTorusMap A = linearTorusMap ι A := rfl

theorem linearTorusMap_mul_apply [Fintype κ] [Fintype μ] (A : Matrix ι κ ℤ) (B : Matrix κ μ ℤ)
    (y : μ → AddCircle (1 : ℝ)) :
    rectangularLinearTorusMap (A * B) y = rectangularLinearTorusMap A (rectangularLinearTorusMap B y) := by
  funext i
  simp only [rectangularLinearTorusMap_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]

theorem linearTorusMap_mul_comp [Fintype κ] [Fintype μ] (A : Matrix ι κ ℤ) (B : Matrix κ μ ℤ) :
    rectangularLinearTorusMap (A * B) = (rectangularLinearTorusMap A).comp (rectangularLinearTorusMap B) := by
  ext y i
  rw [linearTorusMap_mul_apply]
  rfl

@[simp] theorem linearTorusMap_map_zero [Fintype κ] (A : Matrix ι κ ℤ) : rectangularLinearTorusMap A 0 = 0 := by
  funext i
  simp

section

variable [DecidableEq ι]

def inclusionMatrix (e : κ ↪ ι) : Matrix ι κ ℤ := (1 : Matrix ι ι ℤ).submatrix id e

def projectionMatrix (e : κ ↪ ι) : Matrix κ ι ℤ := (1 : Matrix ι ι ℤ).submatrix e id

lemma inclusionMatrix_apply (e : κ ↪ ι) (i : ι) (a : κ) : inclusionMatrix e i a = if i = e a then 1 else 0 := by
  simp [inclusionMatrix, Matrix.one_apply]

lemma projectionMatrix_apply (e : κ ↪ ι) (a : κ) (i : ι) : projectionMatrix e a i = if e a = i then 1 else 0 := by
  simp [projectionMatrix, Matrix.one_apply]

theorem projectionMatrix_mul_mul_inclusionMatrix [Fintype ι] {κ' : Type} (e' : κ' ↪ ι) (B : Matrix ι ι ℤ)
    (e : κ ↪ ι) : projectionMatrix e' * B * inclusionMatrix e = B.submatrix e' e := by
  ext a b
  rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single (e' a)]
  · rw [projectionMatrix_apply, if_pos rfl, one_mul, Matrix.mul_apply, Finset.sum_eq_single (e b)]
    · rw [inclusionMatrix_apply, if_pos rfl, mul_one, submatrix_apply]
    · intro i _ hi
      rw [inclusionMatrix_apply, if_neg hi, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro i _ hi
    rw [projectionMatrix_apply, if_neg (Ne.symm hi), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

@[simp] theorem inclusionMatrix_refl : inclusionMatrix (Function.Embedding.refl ι) = 1 := by
  ext i j; rfl

@[simp] theorem projectionMatrix_refl : projectionMatrix (Function.Embedding.refl ι) = 1 := by
  ext i j; rfl

end

section

def permHomeomorph (σ : Equiv.Perm ι) : (ι → AddCircle (1 : ℝ)) ≃ₜ (ι → AddCircle (1 : ℝ)) where
  toFun y := y ∘ σ
  invFun y := y ∘ σ.symm
  left_inv y := by funext i; simp
  right_inv y := by funext i; simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp] lemma permHomeomorph_apply (σ : Equiv.Perm ι) (y : ι → AddCircle (1 : ℝ)) (i : ι) :
    permHomeomorph σ y i = y (σ i) := rfl

@[simp] lemma permHomeomorph_symm_apply (σ : Equiv.Perm ι) (y : ι → AddCircle (1 : ℝ)) (i : ι) :
    (permHomeomorph σ).symm y i = y (σ.symm i) := rfl

lemma permHomeomorph_symm (σ : Equiv.Perm ι) : (permHomeomorph σ).symm = permHomeomorph σ.symm := rfl

theorem linearTorusMap_submatrix_perm [Fintype ι] (M : Matrix ι ι ℤ) (σ : Equiv.Perm ι) :
    linearTorusMap ι (M.submatrix σ σ) =
      (permHomeomorph σ : C(ι → AddCircle (1 : ℝ), ι → AddCircle (1 : ℝ))).comp
        ((linearTorusMap ι M).comp (((permHomeomorph σ).symm :
          (ι → AddCircle (1 : ℝ)) ≃ₜ (ι → AddCircle (1 : ℝ))) :
            C(ι → AddCircle (1 : ℝ), ι → AddCircle (1 : ℝ)))) := by
  ext y i
  change linearTorusMap ι (M.submatrix σ σ) y i = linearTorusMap ι M (fun j => y (σ.symm j)) (σ i)
  simp only [linearTorusMap_apply, submatrix_apply]
  rw [← Equiv.sum_comp σ (fun j => M (σ i) j • y (σ.symm j))]
  simp only [Equiv.symm_apply_apply]

theorem transvection_submatrix_perm [DecidableEq ι] (i j : ι) (c : ℤ) (σ : Equiv.Perm ι) :
    (transvection i j c).submatrix σ σ = transvection (σ.symm i) (σ.symm j) c := by
  ext a b
  simp only [transvection, submatrix_apply, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply,
    σ.apply_eq_iff_eq, Equiv.symm_apply_eq]

theorem diagonal_submatrix_perm [DecidableEq ι] (d : ι → ℤ) (σ : Equiv.Perm ι) :
    (diagonal d).submatrix σ σ = diagonal (d ∘ σ) :=
  submatrix_diagonal_equiv d σ

end

end LinearTorusMap

end ClassicalDifferentialTopology.ClassicalTopology.SingularHomology
