import MonopoleEquations.ProductDecompositionDegree.RepresentationDirectSumDecomposition
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace BifundamentalDoubletRepresentation

section
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def inlL : QuaternionInnerProductSpace ι →L[ℝ] QuaternionInnerProductSpace (ι ⊕ κ) := LinearMap.toContinuousLinearMap
  { toFun := QuaternionInnerProductSpace.inl
    map_add' := fun x y => by
      ext1 i; rcases i with i | i <;> simp [QuaternionInnerProductSpace.inl]
    map_smul' := fun c x => by
      ext1 i; rcases i with i | i <;> simp [QuaternionInnerProductSpace.inl] }
def inrL : QuaternionInnerProductSpace κ →L[ℝ] QuaternionInnerProductSpace (ι ⊕ κ) := LinearMap.toContinuousLinearMap
  { toFun := QuaternionInnerProductSpace.inr
    map_add' := fun x y => by
      ext1 i; rcases i with i | i <;> simp [QuaternionInnerProductSpace.inr]
    map_smul' := fun c x => by
      ext1 i; rcases i with i | i <;> simp [QuaternionInnerProductSpace.inr] }
def projLeftL : QuaternionInnerProductSpace (ι ⊕ κ) →L[ℝ] QuaternionInnerProductSpace ι := LinearMap.toContinuousLinearMap
  { toFun := fun w => WithLp.toLp 2 fun i => w (.inl i)
    map_add' := fun x y => by ext1 i; simp
    map_smul' := fun c x => by ext1 i; simp }
def projRightL : QuaternionInnerProductSpace (ι ⊕ κ) →L[ℝ] QuaternionInnerProductSpace κ := LinearMap.toContinuousLinearMap
  { toFun := fun w => WithLp.toLp 2 fun i => w (.inr i)
    map_add' := fun x y => by ext1 i; simp
    map_smul' := fun c x => by ext1 i; simp }

@[simp] theorem inlL_apply_inl (v : QuaternionInnerProductSpace ι) (i : ι) : (inlL v : QuaternionInnerProductSpace (ι ⊕ κ)) (.inl i) = v i := rfl
@[simp] theorem inlL_apply_inr (v : QuaternionInnerProductSpace ι) (i : κ) : (inlL v : QuaternionInnerProductSpace (ι ⊕ κ)) (.inr i) = 0 := rfl
@[simp] theorem inrL_apply_inl (v : QuaternionInnerProductSpace κ) (i : ι) : (inrL v : QuaternionInnerProductSpace (ι ⊕ κ)) (.inl i) = 0 := rfl
@[simp] theorem inrL_apply_inr (v : QuaternionInnerProductSpace κ) (i : κ) : (inrL v : QuaternionInnerProductSpace (ι ⊕ κ)) (.inr i) = v i := rfl
@[simp] theorem projLeftL_apply (w : QuaternionInnerProductSpace (ι ⊕ κ)) (i : ι) : projLeftL w i = w (.inl i) := rfl
@[simp] theorem projRightL_apply (w : QuaternionInnerProductSpace (ι ⊕ κ)) (i : κ) : projRightL w i = w (.inr i) := rfl
@[simp] theorem projInl_apply_inl (w : QuaternionInnerProductSpace (ι ⊕ κ)) (i : ι) : QuaternionInnerProductSpace.projInl w (.inl i) = w (.inl i) := by
  simp [QuaternionInnerProductSpace.projInl, QuaternionInnerProductSpace.rightMatrixAction, blockDiagonal, Fintype.sum_sum_type]
@[simp] theorem projInl_apply_inr (w : QuaternionInnerProductSpace (ι ⊕ κ)) (i : κ) : QuaternionInnerProductSpace.projInl w (.inr i) = 0 := by
  simp [QuaternionInnerProductSpace.projInl, QuaternionInnerProductSpace.rightMatrixAction, blockDiagonal, Fintype.sum_sum_type]
@[simp] theorem projInr_apply_inl (w : QuaternionInnerProductSpace (ι ⊕ κ)) (i : ι) : QuaternionInnerProductSpace.projInr w (.inl i) = 0 := by
  simp [QuaternionInnerProductSpace.projInr, QuaternionInnerProductSpace.rightMatrixAction, blockDiagonal, Fintype.sum_sum_type]
@[simp] theorem projInr_apply_inr (w : QuaternionInnerProductSpace (ι ⊕ κ)) (i : κ) : QuaternionInnerProductSpace.projInr w (.inr i) = w (.inr i) := by
  simp [QuaternionInnerProductSpace.projInr, QuaternionInnerProductSpace.rightMatrixAction, blockDiagonal, Fintype.sum_sum_type]

theorem inner_inlL_eq_inner_projLeftL (v : QuaternionInnerProductSpace ι) (w : QuaternionInnerProductSpace (ι ⊕ κ)) : ⟪(inlL v : QuaternionInnerProductSpace (ι ⊕ κ)), w⟫ = ⟪v, projLeftL w⟫ := by
  simp [PiLp.inner_apply, Fintype.sum_sum_type]
theorem inner_inrL_eq_inner_projRightL (v : QuaternionInnerProductSpace κ) (w : QuaternionInnerProductSpace (ι ⊕ κ)) : ⟪(inrL v : QuaternionInnerProductSpace (ι ⊕ κ)), w⟫ = ⟪v, projRightL w⟫ := by
  simp [PiLp.inner_apply, Fintype.sum_sum_type]
end

def embedBifundamentalSecondDoublet : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2) →L[ℝ] BifundamentalTwoDoubletSpace := LinearMap.toContinuousLinearMap
  { toFun := fun w => WithLp.toLp 2 (Sum.elim (Sum.elim (fun i => w (.inl i)) 0) fun b => w (.inr b))
    map_add' := fun x y => by ext1 i; rcases i with (i | i) | i <;> simp
    map_smul' := fun c x => by ext1 i; rcases i with (i | i) | i <;> simp }
def projBifundamentalSecondDoublet : BifundamentalTwoDoubletSpace →L[ℝ] QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2) := LinearMap.toContinuousLinearMap
  { toFun := fun v => WithLp.toLp 2 (Sum.elim (fun i => v (.inl (.inl i))) fun b => v (.inr b))
    map_add' := fun x y => by ext1 i; rcases i with i | i <;> simp
    map_smul' := fun c x => by ext1 i; rcases i with i | i <;> simp }
def embedFirstDoublet : QuaternionInnerProductSpace (Fin 2) →L[ℝ] BifundamentalTwoDoubletSpace := LinearMap.toContinuousLinearMap
  { toFun := fun w => WithLp.toLp 2 (Sum.elim (Sum.elim 0 fun b => w b) 0)
    map_add' := fun x y => by ext1 i; rcases i with (i | i) | i <;> simp
    map_smul' := fun c x => by ext1 i; rcases i with (i | i) | i <;> simp }
def projFirstDoublet : BifundamentalTwoDoubletSpace →L[ℝ] QuaternionInnerProductSpace (Fin 2) := LinearMap.toContinuousLinearMap
  { toFun := fun v => WithLp.toLp 2 fun b => v (.inl (.inr b))
    map_add' := fun x y => by ext1 i; simp
    map_smul' := fun c x => by ext1 i; simp }

@[simp] theorem embedBifundamentalSecondDoublet_apply_inl_inl (w : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) (i : BifundamentalIndex) : embedBifundamentalSecondDoublet w (.inl (.inl i)) = w (.inl i) := rfl
@[simp] theorem embedBifundamentalSecondDoublet_apply_inl_inr (w : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) (i : Fin 2) : embedBifundamentalSecondDoublet w (.inl (.inr i)) = 0 := rfl
@[simp] theorem embedBifundamentalSecondDoublet_apply_inr (w : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) (i : Fin 2) : embedBifundamentalSecondDoublet w (.inr i) = w (.inr i) := rfl
@[simp] theorem projBifundamentalSecondDoublet_apply_inl (v : BifundamentalTwoDoubletSpace) (i : BifundamentalIndex) : projBifundamentalSecondDoublet v (.inl i) = v (.inl (.inl i)) := rfl
@[simp] theorem projBifundamentalSecondDoublet_apply_inr (v : BifundamentalTwoDoubletSpace) (i : Fin 2) : projBifundamentalSecondDoublet v (.inr i) = v (.inr i) := rfl
@[simp] theorem embedFirstDoublet_apply_inl_inl (w : QuaternionInnerProductSpace (Fin 2)) (i : BifundamentalIndex) : embedFirstDoublet w (.inl (.inl i)) = 0 := rfl
@[simp] theorem embedFirstDoublet_apply_inl_inr (w : QuaternionInnerProductSpace (Fin 2)) (i : Fin 2) : embedFirstDoublet w (.inl (.inr i)) = w i := rfl
@[simp] theorem embedFirstDoublet_apply_inr (w : QuaternionInnerProductSpace (Fin 2)) (i : Fin 2) : embedFirstDoublet w (.inr i) = 0 := rfl
@[simp] theorem projFirstDoublet_apply (v : BifundamentalTwoDoubletSpace) (i : Fin 2) : projFirstDoublet v i = v (.inl (.inr i)) := rfl

def firstDoubletRep : QuaternionicRepresentation 2 3 (QuaternionInnerProductSpace (Fin 2)) := .ofMatrix fun g => doubletMatrix (g.1 0) (g.2 1)

section
open MatrixRepresentationCriterion
theorem isMatrixRepresentation_bifundamentalMatrix {r s : ℕ} (a b : Fin r) (c : Fin s) :
    IsMatrixRepresentation fun g : GaugeAmbientAlgebra r s => bifundamentalMatrix (g.1 a) (g.1 b) (g.2 c) := by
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

theorem isMatrixRepresentation_doubletMatrix {r s : ℕ} (a : Fin r) (b : Fin s) : IsMatrixRepresentation fun g : GaugeAmbientAlgebra r s => doubletMatrix (g.1 a) (g.2 b) := by
  refine IsMatrixRepresentation.real_smul_star (ι := Fin 2) (fun g i j => complexMulMatrix (g.2 b) i j) (fun g => g.1 a)
    (fun i j => contDiff_complexMulMatrix (contDiff_snd_apply b) _ _) (contDiff_fst_apply a) ?_ (by simp) ?_ (by simp) ?_ (by simp)
  · intro i j; simp [complexMulMatrix_one]
  · intro g h i j; simp [complexMulMatrix_mul]
  · intro g i j; simp only [Prod.snd_star, Pi.star_apply, complexMulMatrix_star]

theorem bifundamentalTwoDoubletRep_isQuaternionicUnitary : bifundamentalTwoDoubletRep.IsQuaternionicUnitary := (((isMatrixRepresentation_bifundamentalMatrix 0 1 0).blockDiagonal (isMatrixRepresentation_doubletMatrix 0 1)).blockDiagonal (isMatrixRepresentation_doubletMatrix 1 2)).ofMatrix_isQuaternionicUnitary
theorem jointSecondDoubletRep_isQuaternionicUnitary : jointSecondDoubletRep.IsQuaternionicUnitary := (isMatrixRepresentation_doubletMatrix 1 2).ofMatrix_isQuaternionicUnitary
theorem firstDoubletRep_isQuaternionicUnitary : firstDoubletRep.IsQuaternionicUnitary := (isMatrixRepresentation_doubletMatrix 0 1).ofMatrix_isQuaternionicUnitary
theorem bifundamentalDoubletFirstRep_isQuaternionicUnitary : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := ((isMatrixRepresentation_bifundamentalMatrix 0 1 0).blockDiagonal (isMatrixRepresentation_doubletMatrix 0 1)).ofMatrix_isQuaternionicUnitary
theorem doubletSecondRep_isQuaternionicUnitary : bifundamentalDoubletSecondRep.IsQuaternionicUnitary := ((isMatrixRepresentation_bifundamentalMatrix 0 1 0).blockDiagonal (isMatrixRepresentation_doubletMatrix 1 1)).ofMatrix_isQuaternionicUnitary
end

end BifundamentalDoubletRepresentation
end MonopoleEquations
