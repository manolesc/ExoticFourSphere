import MonopoleEquations.GaugeRepresentations.NormalFormsAndComplexMoments
import MonopoleEquations.GaugeRepresentations.QuaternionCoordinates
open scoped Quaternion RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace FirstRepNormalFormClassification

theorem groupAction_inl (g : GaugeAmbientAlgebra 2 2) (v : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) (i : BifundamentalIndex) :
    bifundamentalDoubletFirstRep.groupAction g v (.inl i) =
      ∑ j : BifundamentalIndex, v (.inl j) * ((complexMulMatrix (g.2 0) i.1 j.1 * conjImMatrix (g.1 1) i.2 j.2) • star (g.1 0)) := by
  simp [bifundamentalDoubletFirstRep, QuaternionicRepresentation.ofMatrix, QuaternionInnerProductSpace.rightMatrixAction, Fintype.sum_sum_type, blockDiagonal, bifundamentalMatrix]

theorem groupAction_inr (g : GaugeAmbientAlgebra 2 2) (v : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) (a : Fin 2) :
    bifundamentalDoubletFirstRep.groupAction g v (.inr a) = ∑ b : Fin 2, v (.inr b) * (complexMulMatrix (g.2 1) a b • star (g.1 0)) := by
  simp [bifundamentalDoubletFirstRep, QuaternionicRepresentation.ofMatrix, QuaternionInnerProductSpace.rightMatrixAction, Fintype.sum_sum_type, blockDiagonal, doubletMatrix]

theorem quaternionMul_apply (p : ℍ) (w : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) (i : BifundamentalIndex ⊕ Fin 2) : bifundamentalDoubletFirstRep.quaternionMul p w i = p * w i := rfl

theorem firstRepNormalForm_inl (c : ℝ) (d : Fin 2 → Fin 3 → ℝ) (i : BifundamentalIndex) : firstRepNormalForm c d (.inl i) = d i.1 i.2 • imaginaryUnits i.2 := rfl
theorem firstRepNormalForm_inr (c : ℝ) (d : Fin 2 → Fin 3 → ℝ) (b : Fin 2) : firstRepNormalForm c d (.inr b) = ![(c : ℍ), 0] b := rfl

theorem conjImMatrix_imaginaryUnits (l m n : Fin 3) : conjImMatrix (imaginaryUnits l) m n = if m = n then (if m = l then 1 else -1) else 0 := by
  fin_cases l <;> fin_cases m <;> fin_cases n <;>
    simp [conjImMatrix, imCoords, imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]

def halfOnesQuaternion : ℍ := quaternionMk (1 / 2) (1 / 2) (1 / 2) (1 / 2)

theorem conjImMatrix_halfOnesQuaternion (m n : Fin 3) : conjImMatrix halfOnesQuaternion m n = if m = n + 1 then 1 else 0 := by
  fin_cases m <;> fin_cases n <;>
    simp [conjImMatrix, imCoords, imaginaryUnits, halfOnesQuaternion, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;>
    norm_num

theorem norm_halfOnesQuaternion : ‖halfOnesQuaternion‖ = 1 := QuaternionStarNorm.norm_eq_one_of_sum_sq_eq_one (by simp [halfOnesQuaternion]; norm_num)

theorem basePointSignFlip : BasePointSignFlip := by
  intro σ
  ext i : 1
  rcases i with ⟨a, k⟩ | b
  · rw [groupAction_inl]
    fin_cases a <;> fin_cases k <;>
      simp [firstRepBasePoint, conjImMatrix_imaginaryUnits, complexMulMatrix, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, neg_div]
  · rw [groupAction_inr]
    fin_cases b <;> simp [firstRepBasePoint, complexMulMatrix, Fin.sum_univ_two]

theorem groupAction_halfOnesQuaternion_firstRepNormalForm (c : ℝ) (d : Fin 2 → Fin 3 → ℝ) :
    bifundamentalDoubletFirstRep.quaternionMul halfOnesQuaternion (bifundamentalDoubletFirstRep.groupAction (![halfOnesQuaternion, halfOnesQuaternion], 1) (firstRepNormalForm c d)) = firstRepNormalForm c (fun a m => d a (m + 2)) := by
  ext i : 1
  rw [quaternionMul_apply]
  rcases i with ⟨a, m⟩ | b
  · rw [groupAction_inl]
    fin_cases a <;> fin_cases m <;>
      simp [firstRepNormalForm_inl, conjImMatrix_halfOnesQuaternion, complexMulMatrix, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three] <;>
      ext <;> simp [halfOnesQuaternion, imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring
  · rw [groupAction_inr]
    fin_cases b <;> simp [firstRepNormalForm_inr, complexMulMatrix, Fin.sum_univ_two]
    ext <;> simp [halfOnesQuaternion, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

theorem groupAction_rotation_firstRepNormalForm (c : ℝ) (d : Fin 2 → Fin 3 → ℝ) (f : ℍ) (s : Fin 3 → ℝ)
    (hf : ∀ m n, conjImMatrix f m n = if m = n then s m else 0) (z : ℂ) :
    bifundamentalDoubletFirstRep.quaternionMul 1 (bifundamentalDoubletFirstRep.groupAction (![1, f], ![z, 1]) (firstRepNormalForm c d)) =
      firstRepNormalForm c (fun a m => s m * ∑ b, complexMulMatrix z a b * d b m) := by
  ext i : 1
  rw [quaternionMul_apply, one_mul]
  rcases i with ⟨a, m⟩ | b
  · rw [groupAction_inl]
    fin_cases m <;>
      simp [hf, firstRepNormalForm_inl, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three] <;>
      ext <;> simp [imaginaryUnits] <;> ring
  · rw [groupAction_inr]
    fin_cases b <;> simp [firstRepNormalForm_inr, complexMulMatrix, Fin.sum_univ_two]

end FirstRepNormalFormClassification
end MonopoleEquations
