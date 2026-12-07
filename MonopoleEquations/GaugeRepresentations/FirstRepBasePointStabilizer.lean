import MonopoleEquations.GaugeRepresentations.FirstRepBasePointMoments
open scoped Quaternion RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace FirstRepBasePoint

theorem eq_centralElement_of_groupAction_firstRepBasePoint [Fact ConjImMatrixKernelSign] {σ : ℝ} (hσ : IsSign σ) (G : Fin 2 → ℍ) (Z : Fin 2 → ℂ)
    (hg : ((G, Z) : GaugeAmbientAlgebra 2 2) ∈ unitary (GaugeAmbientAlgebra 2 2))
    (hfix : bifundamentalDoubletFirstRep.groupAction ((G, Z) : GaugeAmbientAlgebra 2 2) (firstRepBasePoint σ) = firstRepBasePoint σ) :
    ∃ e₁ e₂ : ℝ, IsSign e₁ ∧ IsSign e₂ ∧ ((G, Z) : GaugeAmbientAlgebra 2 2) = centralElement ![e₁, e₂] ![e₁, e₁] := by
  obtain ⟨hq, hc⟩ := (mem_unitary_iff _).1 hg
  have E : ∀ i, bifundamentalDoubletFirstRep.groupAction ((G, Z) : GaugeAmbientAlgebra 2 2) (firstRepBasePoint σ) i = firstRepBasePoint σ i := fun i => by rw [hfix]
  have hτ := div_sqrt_two_mul_self_of_isSign hσ
  have hτ0 : σ / √2 ≠ 0 := by intro h0; rw [h0] at hτ; norm_num at hτ
  have nP : (G 0).re ^ 2 + (G 0).imI ^ 2 + (G 0).imJ ^ 2 + (G 0).imK ^ 2 = 1 := by
    rw [← quaternion_norm_sq_eq_coords, hq 0]; norm_num
  have nw : ∀ b, (Z b).re * (Z b).re + (Z b).im * (Z b).im = 1 := fun b => by
    have : ‖Z b‖ ^ 2 = 1 := by rw [hc b]; norm_num
    rwa [Complex.sq_norm, Complex.normSq_apply] at this
  have A1 : (Z 1).re * (G 0).re = 1 := by
    have := congrArg (fun q : ℍ => q.re) (E (.inr 0)); simp [groupAction_inl, groupAction_inr, firstRepBasePoint_inl, apply_inr, seedBifundamentalBlock, seedDoubletBlock, imaginaryUnits, complexMulMatrix, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, -mul_eq_zero] at this; linarith
  have A2 : (Z 1).re * (G 0).imI = 0 := by
    have := congrArg (fun q : ℍ => q.imI) (E (.inr 0)); simp [groupAction_inl, groupAction_inr, firstRepBasePoint_inl, apply_inr, seedBifundamentalBlock, seedDoubletBlock, imaginaryUnits, complexMulMatrix, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, -mul_eq_zero] at this; linarith
  have A3 : (Z 1).re * (G 0).imJ = 0 := by
    have := congrArg (fun q : ℍ => q.imJ) (E (.inr 0)); simp [groupAction_inl, groupAction_inr, firstRepBasePoint_inl, apply_inr, seedBifundamentalBlock, seedDoubletBlock, imaginaryUnits, complexMulMatrix, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, -mul_eq_zero] at this; linarith
  have A4 : (Z 1).re * (G 0).imK = 0 := by
    have := congrArg (fun q : ℍ => q.imK) (E (.inr 0)); simp [groupAction_inl, groupAction_inr, firstRepBasePoint_inl, apply_inr, seedBifundamentalBlock, seedDoubletBlock, imaginaryUnits, complexMulMatrix, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, -mul_eq_zero] at this; linarith
  have B1 : (Z 1).im * (G 0).re = 0 := by
    have := congrArg (fun q : ℍ => q.re) (E (.inr 1)); simp [groupAction_inl, groupAction_inr, firstRepBasePoint_inl, apply_inr, seedBifundamentalBlock, seedDoubletBlock, imaginaryUnits, complexMulMatrix, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, -mul_eq_zero] at this; linarith
  have hwr0 : (Z 1).re ≠ 0 := by intro h0; rw [h0] at A1; simp at A1
  have hPr0 : (G 0).re ≠ 0 := by intro h0; rw [h0] at A1; simp at A1
  have hPi : (G 0).imI = 0 := (mul_eq_zero.1 A2).resolve_left hwr0
  have hPj : (G 0).imJ = 0 := (mul_eq_zero.1 A3).resolve_left hwr0
  have hPk : (G 0).imK = 0 := (mul_eq_zero.1 A4).resolve_left hwr0
  have hw'i : (Z 1).im = 0 := (mul_eq_zero.1 B1).resolve_right hPr0
  have hPr2 : (G 0).re * (G 0).re = 1 := by rw [hPi, hPj, hPk] at nP; nlinarith
  have hw'r : (Z 1).re = (G 0).re := by linear_combination (-(Z 1).re) * hPr2 + (G 0).re * A1
  have C1 : (Z 0).re * conjImMatrix (G 1) 0 0 * (G 0).re = 1 := by
    have := congrArg (fun q : ℍ => q.imI) (E (.inl (0, 0)))
    simp [groupAction_inl, groupAction_inr, firstRepBasePoint_inl, apply_inr, seedBifundamentalBlock, seedDoubletBlock, imaginaryUnits, complexMulMatrix, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, -mul_eq_zero, hPi, hPj, hPk] at this; linarith
  have C2 : (Z 0).im * conjImMatrix (G 1) 0 0 * (G 0).re = 0 := by
    have := congrArg (fun q : ℍ => q.imI) (E (.inl (1, 0)))
    simp [groupAction_inl, groupAction_inr, firstRepBasePoint_inl, apply_inr, seedBifundamentalBlock, seedDoubletBlock, imaginaryUnits, complexMulMatrix, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, -mul_eq_zero, hPi, hPj, hPk] at this; linarith
  have hwi : (Z 0).im = 0 := by linear_combination (-(Z 0).im) * C1 + (Z 0).re * C2
  have hwr2 : (Z 0).re * (Z 0).re = 1 := by have := nw 0; rw [hwi] at this; linarith
  have D0 : ∀ k, (Z 0).re * (G 0).re * conjImMatrix (G 1) k 0 = if k = 0 then 1 else 0 := by
    intro k
    have := congrArg (fun q : ℍ => q.imI) (E (.inl (0, k)))
    fin_cases k <;> simp [groupAction_inl, groupAction_inr, firstRepBasePoint_inl, apply_inr, seedBifundamentalBlock, seedDoubletBlock, imaginaryUnits, complexMulMatrix, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, -mul_eq_zero, hPi, hPj, hPk, hwi] at this ⊢ <;> linarith
  have D1 : ∀ k, σ / √2 * ((Z 0).re * (G 0).re * conjImMatrix (G 1) k 1) =
      σ / √2 * (if k = 1 then 1 else 0) := by
    intro k
    have := congrArg (fun q : ℍ => q.imJ) (E (.inl (1, k)))
    fin_cases k <;> simp [groupAction_inl, groupAction_inr, firstRepBasePoint_inl, apply_inr, seedBifundamentalBlock, seedDoubletBlock, imaginaryUnits, complexMulMatrix, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, -mul_eq_zero, hPi, hPj, hPk, hwi] at this ⊢ <;> linarith
  have D2 : ∀ k, σ / √2 * ((Z 0).re * (G 0).re * conjImMatrix (G 1) k 2) =
      σ / √2 * (if k = 2 then 1 else 0) := by
    intro k
    have := congrArg (fun q : ℍ => q.imK) (E (.inl (1, k)))
    fin_cases k <;> simp [groupAction_inl, groupAction_inr, firstRepBasePoint_inl, apply_inr, seedBifundamentalBlock, seedDoubletBlock, imaginaryUnits, complexMulMatrix, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, -mul_eq_zero, hPi, hPj, hPk, hwi] at this ⊢ <;> linarith
  have hs2 : ((Z 0).re * (G 0).re) * ((Z 0).re * (G 0).re) = 1 := by
    linear_combination ((G 0).re * (G 0).re) * hwr2 + hPr2
  have hO : ∀ k l, conjImMatrix (G 1) k l = ((Z 0).re * (G 0).re) * (if k = l then 1 else 0) := by
    have key : ∀ k l, (Z 0).re * (G 0).re * conjImMatrix (G 1) k l = if k = l then 1 else 0 := by
      intro k l
      fin_cases l
      · exact D0 k
      · exact mul_left_cancel₀ hτ0 (D1 k)
      · exact mul_left_cancel₀ hτ0 (D2 k)
    intro k l
    rw [← key k l]
    linear_combination (-conjImMatrix (G 1) k l) * hs2
  obtain ⟨-, hdet, hiff⟩ := (Fact.out : ConjImMatrixKernelSign) (G 1) (hq 1)
  rw [Matrix.det_fin_three] at hdet
  simp only [Matrix.of_apply, hO] at hdet
  norm_num [Fin.ext_iff] at hdet
  have hs1 : (Z 0).re * (G 0).re = 1 := by
    linear_combination hdet - ((Z 0).re * (G 0).re) * hs2
  have hH : G 1 = 1 ∨ G 1 = -1 := hiff.1 fun k l => by rw [hO, hs1, one_mul]
  have hwr : (Z 0).re = (G 0).re := by linear_combination (-(Z 0).re) * hPr2 + (G 0).re * hs1
  have sg1 : IsSign (G 0).re := mul_self_eq_one_iff.1 hPr2
  have hG0 : G 0 = (((G 0).re : ℝ) : ℍ) := by
    ext <;> simp [hPi, hPj, hPk]
  have hZ0 : Z 0 = (((G 0).re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [hwr, hwi]
  have hZ1 : Z 1 = (((G 0).re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [hw'r, hw'i]
  rcases hH with hH | hH
  · refine ⟨(G 0).re, 1, sg1, Or.inl rfl, Prod.ext (funext fun a => ?_) (funext fun b => ?_)⟩
    · fin_cases a
      · exact hG0
      · simp [centralElement, hH]
    · fin_cases b
      · exact hZ0
      · exact hZ1
  · refine ⟨(G 0).re, -1, sg1, Or.inr rfl, Prod.ext (funext fun a => ?_) (funext fun b => ?_)⟩
    · fin_cases a
      · exact hG0
      · simp [centralElement, hH]
    · fin_cases b
      · exact hZ0
      · exact hZ1

end FirstRepBasePoint
end MonopoleEquations
