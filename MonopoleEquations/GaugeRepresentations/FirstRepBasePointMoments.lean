import MonopoleEquations.GaugeRepresentations.ConjugationLiftsAndKernels
import MonopoleEquations.GaugeRepresentations.QuaternionCoordinates
open scoped Quaternion RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace FirstRepBasePoint

def seedBifundamentalBlock (τ : ℝ) (i : BifundamentalIndex) : ℍ := (![![1, 0, 0], ![0, τ, τ]] i.1 i.2 : ℝ) • imaginaryUnits i.2

def seedDoubletBlock : Fin 2 → ℍ := ![1, 0]

theorem firstRepBasePoint_inl (σ : ℝ) (i : BifundamentalIndex) : firstRepBasePoint σ (.inl i) = seedBifundamentalBlock (σ / √2) i := rfl

theorem apply_inr (σ : ℝ) (b : Fin 2) : firstRepBasePoint σ (.inr b) = seedDoubletBlock b := rfl

theorem div_sqrt_two_mul_self_of_isSign {σ : ℝ} (h : IsSign σ) : (σ / √2) * (σ / √2) = 1 / 2 := by
  have h2 : σ * σ = 1 := by rcases h with rfl | rfl <;> norm_num
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [div_mul_div_comm, h2, hs]

theorem groupAction_inl (g : GaugeAmbientAlgebra 2 2) (v : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) (i : BifundamentalIndex) :
    bifundamentalDoubletFirstRep.groupAction g v (.inl i) =
      ∑ j : BifundamentalIndex, v (.inl j) * ((complexMulMatrix (g.2 0) i.1 j.1 * conjImMatrix (g.1 1) i.2 j.2) • star (g.1 0)) := by
  simp [bifundamentalDoubletFirstRep, QuaternionicRepresentation.ofMatrix, QuaternionInnerProductSpace.rightMatrixAction, Fintype.sum_sum_type, blockDiagonal, bifundamentalMatrix]

theorem groupAction_inr (g : GaugeAmbientAlgebra 2 2) (v : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) (a : Fin 2) :
    bifundamentalDoubletFirstRep.groupAction g v (.inr a) = ∑ b : Fin 2, v (.inr b) * (complexMulMatrix (g.2 1) a b • star (g.1 0)) := by
  simp [bifundamentalDoubletFirstRep, QuaternionicRepresentation.ofMatrix, QuaternionInnerProductSpace.rightMatrixAction, Fintype.sum_sum_type, blockDiagonal, doubletMatrix]

variable {τ : ℝ}

theorem bifundamentalMomentFirst_add_doubletMomentSp_seed (hτ : τ * τ = 1 / 2) (k j : Fin 3) :
    bifundamentalMomentFirst (seedBifundamentalBlock τ) k j + doubletMomentSp seedDoubletBlock k j = if k = 0 ∧ j = 0 then 1 else 0 := by
  unfold bifundamentalMomentFirst doubletMomentSp quaternionMomentMatrix
  fin_cases k <;> fin_cases j <;> simp [seedBifundamentalBlock, seedDoubletBlock, quaternion_inner_eq_coords, quaternion_norm_sq_eq_coords, imaginaryUnits, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> linarith

theorem bifundamentalMomentSecond_seedBifundamentalBlock (hτ : τ * τ = 1 / 2) (k j : Fin 3) :
    bifundamentalMomentSecond (seedBifundamentalBlock τ) k j = if k = 0 ∧ j = 0 then 2 else 0 := by
  unfold bifundamentalMomentSecond
  fin_cases k <;> fin_cases j <;> simp [seedBifundamentalBlock, seedDoubletBlock, quaternion_inner_eq_coords, quaternion_norm_sq_eq_coords, imaginaryUnits, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, alternatingSymbolThree] <;> linarith

theorem bifundamentalMomentCircle_seedBifundamentalBlock (k : Fin 3) : bifundamentalMomentCircle (seedBifundamentalBlock τ) k = 0 := by
  unfold bifundamentalMomentCircle
  fin_cases k <;> simp [seedBifundamentalBlock, seedDoubletBlock, quaternion_inner_eq_coords, quaternion_norm_sq_eq_coords, imaginaryUnits, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]

theorem doubletMomentCircle_seedDoubletBlock (k : Fin 3) : doubletMomentCircle seedDoubletBlock k = 0 := by
  unfold doubletMomentCircle
  fin_cases k <;> simp [seedBifundamentalBlock, seedDoubletBlock, quaternion_inner_eq_coords, quaternion_norm_sq_eq_coords, imaginaryUnits, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]

theorem normSqSum_seedBifundamentalBlock (hτ : τ * τ = 1 / 2) : normSqSum (seedBifundamentalBlock τ) = 2 := by
  unfold normSqSum
  simp [seedBifundamentalBlock, seedDoubletBlock, quaternion_inner_eq_coords, quaternion_norm_sq_eq_coords, imaginaryUnits, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
  linarith

theorem normSqSum_seedDoubletBlock : normSqSum seedDoubletBlock = 1 := by
  unfold normSqSum
  simp [seedBifundamentalBlock, seedDoubletBlock, quaternion_inner_eq_coords, quaternion_norm_sq_eq_coords, imaginaryUnits, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]

theorem doubletFirstSumOfSquares_seedBlocks (hτ : τ * τ = 1 / 2) : doubletFirstSumOfSquares (seedBifundamentalBlock τ) seedDoubletBlock = 0 := by
  have h1 : bifundamentalRowNormSq (seedBifundamentalBlock τ) 0 - bifundamentalRowNormSq (seedBifundamentalBlock τ) 1 = 0 := by
    unfold bifundamentalRowNormSq; simp [seedBifundamentalBlock, seedDoubletBlock, quaternion_inner_eq_coords, quaternion_norm_sq_eq_coords, imaginaryUnits, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]; linarith
  have h2 : bifundamentalRowInner (seedBifundamentalBlock τ) = 0 := by unfold bifundamentalRowInner; simp [seedBifundamentalBlock, seedDoubletBlock, quaternion_inner_eq_coords, quaternion_norm_sq_eq_coords, imaginaryUnits, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
  have h3 : vectorEntriesSqSum (bifundamentalCrossInner (seedBifundamentalBlock τ)) = 0 := by
    unfold vectorEntriesSqSum bifundamentalCrossInner; simp [seedBifundamentalBlock, seedDoubletBlock, quaternion_inner_eq_coords, quaternion_norm_sq_eq_coords, imaginaryUnits, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, alternatingSymbolThree]
  have h4 : ∑ i, ∑ b, ⟪seedBifundamentalBlock τ i, seedDoubletBlock b⟫ ^ 2 = 0 := by simp [seedBifundamentalBlock, seedDoubletBlock, quaternion_inner_eq_coords, quaternion_norm_sq_eq_coords, imaginaryUnits, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
  have h5 : vectorEntriesSqSum (bifundamentalRightMomentCircle (seedBifundamentalBlock τ)) = 0 := by unfold vectorEntriesSqSum bifundamentalRightMomentCircle; simp [seedBifundamentalBlock, seedDoubletBlock, quaternion_inner_eq_coords, quaternion_norm_sq_eq_coords, imaginaryUnits, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
  unfold doubletFirstSumOfSquares
  rw [normSqSum_seedBifundamentalBlock hτ, normSqSum_seedDoubletBlock, h1, h2, h3, h4, h5]
  norm_num

end FirstRepBasePoint
end MonopoleEquations
