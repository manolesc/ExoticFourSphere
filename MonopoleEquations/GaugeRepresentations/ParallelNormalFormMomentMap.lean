import MonopoleEquations.GaugeRepresentations.ParallelNormalFormRotation
import MonopoleEquations.GaugeRepresentations.InfinitesimalActionIdentities
import MonopoleEquations.GaugeRepresentations.MomentMapFormula
open scoped Quaternion RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace FirstRepNormalFormClassification

def firstMomentDiagEntry (c : ℝ) (d : Fin 2 → Fin 3 → ℝ) (k : Fin 3) : ℝ :=
  c ^ 2 + ∑ a, (d a k ^ 2 - d a (k + 1) ^ 2 - d a (k + 2) ^ 2)

def secondMomentHalfDiagEntry (d : Fin 2 → Fin 3 → ℝ) (k : Fin 3) : ℝ := 2 * ∑ a, d a (k + 1) * d a (k + 2)

theorem bifundamentalMomentFirst_add_doubletMomentSp_normalForm (c : ℝ) (d : Fin 2 → Fin 3 → ℝ) (k j : Fin 3) :
    bifundamentalMomentFirst (fun i => firstRepNormalForm c d (.inl i)) k j + doubletMomentSp (fun b => firstRepNormalForm c d (.inr b)) k j =
      if j = k then firstMomentDiagEntry c d k else 0 := by
  unfold bifundamentalMomentFirst doubletMomentSp quaternionMomentMatrix firstMomentDiagEntry
  fin_cases k <;> fin_cases j <;>
    simp [firstRepNormalForm_inl, firstRepNormalForm_inr, quaternion_inner_eq_coords, imaginaryUnits, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three,
      Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

theorem bifundamentalMomentSecond_normalForm (c : ℝ) (d : Fin 2 → Fin 3 → ℝ) (k j : Fin 3) :
    bifundamentalMomentSecond (fun i => firstRepNormalForm c d (.inl i)) k j = if j = k then 2 * secondMomentHalfDiagEntry d k else 0 := by
  unfold bifundamentalMomentSecond secondMomentHalfDiagEntry
  fin_cases k <;> fin_cases j <;>
    simp [firstRepNormalForm_inl, quaternion_inner_eq_coords, imaginaryUnits, alternatingSymbolThree, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three,
      Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

theorem bifundamentalMomentCircle_normalForm (c : ℝ) (d : Fin 2 → Fin 3 → ℝ) (k : Fin 3) : bifundamentalMomentCircle (fun i => firstRepNormalForm c d (.inl i)) k = 0 := by
  unfold bifundamentalMomentCircle
  fin_cases k <;>
    simp [firstRepNormalForm_inl, quaternion_inner_eq_coords, imaginaryUnits, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three,
      Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]

theorem doubletMomentCircle_normalForm (c : ℝ) (d : Fin 2 → Fin 3 → ℝ) (k : Fin 3) : doubletMomentCircle (fun b => firstRepNormalForm c d (.inr b)) k = 0 := by
  unfold doubletMomentCircle
  fin_cases k <;> simp [firstRepNormalForm_inr]

variable (t₀ t' c : ℝ) (d : Fin 2 → Fin 3 → ℝ) (k : Fin 3)

theorem spComponent_zero_couplingScale_momentMap_normalForm [Fact BifundamentalDoubletFirstRepInfinitesimalActionEq] : (InfinitesimalGaugeAlgebra.couplingScale (doubletCouplings t₀ t') (bifundamentalDoubletFirstRep.momentMap (firstRepNormalForm c d) k)).spComponent 0 = firstMomentDiagEntry c d k • imaginaryUnits k := by
  obtain ⟨h1, -, -, -⟩ := (Fact.out : BifundamentalDoubletFirstRepMomentMapEq) (firstRepNormalForm c d) k
  have e : ∀ j, InfinitesimalGaugeAlgebra.couplingScale (doubletCouplings t₀ t') (bifundamentalDoubletFirstRep.momentMap (firstRepNormalForm c d) k) (.inl (0, j)) = if j = k then firstMomentDiagEntry c d k else 0 := by
    intro j
    simp [InfinitesimalGaugeAlgebra.couplingScale, doubletCouplings, GaugeAlgebraBasisIndex.factor, h1, bifundamentalMomentFirst_add_doubletMomentSp_normalForm]
  ext <;> simp [InfinitesimalGaugeAlgebra.spComponent, e] <;> fin_cases k <;> simp [imaginaryUnits]

theorem spComponent_one_couplingScale_momentMap_normalForm [Fact BifundamentalDoubletFirstRepInfinitesimalActionEq] : (InfinitesimalGaugeAlgebra.couplingScale (doubletCouplings t₀ t') (bifundamentalDoubletFirstRep.momentMap (firstRepNormalForm c d) k)).spComponent 1 = secondMomentHalfDiagEntry d k • imaginaryUnits k := by
  obtain ⟨-, h2, -, -⟩ := (Fact.out : BifundamentalDoubletFirstRepMomentMapEq) (firstRepNormalForm c d) k
  have e : ∀ j, InfinitesimalGaugeAlgebra.couplingScale (doubletCouplings t₀ t') (bifundamentalDoubletFirstRep.momentMap (firstRepNormalForm c d) k) (.inl (1, j)) = if j = k then secondMomentHalfDiagEntry d k else 0 := by
    intro j
    simp [InfinitesimalGaugeAlgebra.couplingScale, doubletCouplings, GaugeAlgebraBasisIndex.factor, h2, bifundamentalMomentSecond_normalForm]
  ext <;> simp [InfinitesimalGaugeAlgebra.spComponent, e] <;> fin_cases k <;> simp [imaginaryUnits]

theorem couplingScale_momentMap_normalForm_inr [Fact BifundamentalDoubletFirstRepInfinitesimalActionEq] (b : Fin 2) : InfinitesimalGaugeAlgebra.couplingScale (doubletCouplings t₀ t') (bifundamentalDoubletFirstRep.momentMap (firstRepNormalForm c d) k) (.inr b) = 0 := by
  obtain ⟨-, -, h3, h4⟩ := (Fact.out : BifundamentalDoubletFirstRepMomentMapEq) (firstRepNormalForm c d) k
  fin_cases b <;> simp [InfinitesimalGaugeAlgebra.couplingScale, doubletCouplings, GaugeAlgebraBasisIndex.factor, h3, h4, bifundamentalMomentCircle_normalForm, doubletMomentCircle_normalForm]

theorem firstMomentDiagEntry_mul_eq_of_stationary [Fact BifundamentalDoubletFirstRepInfinitesimalActionEq] (w : Fin 3 → ℍ) (hc : c ≠ 0)
    (H : ∀ k, bifundamentalDoubletFirstRep.quaternionMul (w k) (firstRepNormalForm c d) + bifundamentalDoubletFirstRep.infinitesimalAction (InfinitesimalGaugeAlgebra.couplingScale (doubletCouplings t₀ t') (bifundamentalDoubletFirstRep.momentMap (firstRepNormalForm c d) k)) (firstRepNormalForm c d) = 0)
    (a : Fin 2) :
    firstMomentDiagEntry c d k * d a (k + 1) = secondMomentHalfDiagEntry d k * d a (k + 2) ∧ firstMomentDiagEntry c d k * d a (k + 2) = secondMomentHalfDiagEntry d k * d a (k + 1) := by
  obtain ⟨hR1, hR2⟩ := (Fact.out : BifundamentalDoubletFirstRepInfinitesimalActionEq) (InfinitesimalGaugeAlgebra.couplingScale (doubletCouplings t₀ t') (bifundamentalDoubletFirstRep.momentMap (firstRepNormalForm c d) k)) (firstRepNormalForm c d)
  have hw : w k = firstMomentDiagEntry c d k • imaginaryUnits k := by
    have h := congrArg (fun v => v (.inr 0)) (H k)
    simp only [PiLp.add_apply, quaternionMul_apply, hR2, doubletAction, spComponent_zero_couplingScale_momentMap_normalForm, couplingScale_momentMap_normalForm_inr, firstRepNormalForm_inr, PiLp.zero_apply] at h
    simp at h
    rw [Quaternion.coe_commutes, ← smul_mul_assoc, add_neg_eq_zero] at h
    exact mul_right_cancel₀ (fun h0 => hc (by simpa using congrArg (fun q : ℍ => q.re) h0)) h
  have e1 := congrArg (fun v => v (.inl (a, k + 1))) (H k)
  have e2 := congrArg (fun v => v (.inl (a, k + 2))) (H k)
  simp only [PiLp.add_apply, quaternionMul_apply, hR1, bifundamentalAction, spComponent_zero_couplingScale_momentMap_normalForm, spComponent_one_couplingScale_momentMap_normalForm, couplingScale_momentMap_normalForm_inr, firstRepNormalForm_inl, PiLp.zero_apply, hw,
    Quaternion.ext_iff] at e1 e2
  obtain ⟨-, e1i, e1j, e1k⟩ := e1
  obtain ⟨-, e2i, e2j, e2k⟩ := e2
  fin_cases k <;> fin_cases a <;>
    simp [imCoords, imaginaryUnits, Fin.sum_univ_three, Fin.sum_univ_two, complexMulMatrix, Quaternion.re_mul, Quaternion.imI_mul,
      Quaternion.imJ_mul, Quaternion.imK_mul] at e1i e1j e1k e2i e2j e2k ⊢ <;>
    constructor <;> linarith

end FirstRepNormalFormClassification
end MonopoleEquations
