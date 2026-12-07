import FourManifoldQuotient.CellHolonomy.ZeroSectionComplementRankSum

open scoped ContinuousMap
open Set ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

namespace FourManifoldQuotient.LineArrangementComplement

theorem hasAlternatingRankSum_sub_of_remove_zero_locus [Fact AlternatingRankSumBasicProperties] [Fact AlternatingRankSumOpenUnionFormula] [Fact AlternatingRankSumProdCircleZero] {X E : Type} [TopologicalSpace X]
    [MetricSpace E] (Φ : X ≃ₜ E × ℂ) {Y Z : Set X} {W : Set E} (hY : IsOpen Y)
    (hZ : ∀ p, p ∈ Z ↔ p ∈ Y ∧ (Φ p).2 ≠ 0) (hW : ∀ e, e ∈ W ↔ Φ.symm (e, 0) ∈ Y)
    {a b : ℤ} (ha : HasAlternatingRankSum ↥Y a) (hb : HasAlternatingRankSum ↥W b) : IsOpen Z ∧ HasAlternatingRankSum ↥Z (a - b) := by
  have hZ' : Z = Y ∩ {p | (Φ p).2 ≠ 0} := by
    ext p; exact hZ p
  refine ⟨hZ' ▸ hY.inter (isOpen_ne_fun (by fun_prop) continuous_const), ?_⟩
  have hY' : IsOpen (Φ.symm ⁻¹' Y) := hY.preimage Φ.symm.continuous
  have ha' : HasAlternatingRankSum ↥(Φ.symm ⁻¹' Y) a :=
    hasAlternatingRankSum_map_homeomorph (Φ.subtype (p := fun x => x ∈ Y) (q := fun y => y ∈ Φ.symm ⁻¹' Y)
      (fun x => by simp)) ha
  have hW' : W = zeroSection (Φ.symm ⁻¹' Y) := by
    ext e; exact hW e
  have hb' : HasAlternatingRankSum ↥(zeroSection (Φ.symm ⁻¹' Y)) b := hW' ▸ hb
  have h := hasAlternatingRankSum_compl_zeroSection hY' ha' hb'
  exact hasAlternatingRankSum_map_homeomorph (Φ.subtype (p := fun x => x ∈ Z)
    (q := fun y => y ∈ {p | p ∈ Φ.symm ⁻¹' Y ∧ p.2 ≠ 0}) (fun x => by simp [hZ])).symm h

theorem hasAlternatingRankSum_univ [Fact AlternatingRankSumBasicProperties] (X : Type) [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] : HasAlternatingRankSum ↥(univ : Set X) 1 := by
  have : ContractibleSpace ↥(univ : Set X) := convex_univ.contractibleSpace univ_nonempty
  exact hasAlternatingRankSum_one_of_contractible _

def translationToUnitProd (c : ℂ) : ℂ ≃ₜ Unit × ℂ where
  toFun z := ((), z - c)
  invFun p := p.2 + c
  left_inv z := by simp
  right_inv p := Prod.ext rfl (by simp)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem hasAlternatingRankSum_compl_finset [Fact AlternatingRankSumBasicProperties] [Fact AlternatingRankSumOpenUnionFormula] [Fact AlternatingRankSumProdCircleZero] (S : Finset ℂ) :
    HasAlternatingRankSum ↥((S : Set ℂ)ᶜ) (1 - S.card) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, compl_empty, Finset.card_empty]
    simpa using hasAlternatingRankSum_univ ℂ
  | insert c S hc ih =>
    have hU : HasAlternatingRankSum ↥(univ : Set Unit) 1 := by
      have : ContractibleSpace ↥(univ : Set Unit) := inferInstance
      exact hasAlternatingRankSum_one_of_contractible _
    have hop : IsOpen ((S : Set ℂ)ᶜ) := S.finite_toSet.isClosed.isOpen_compl
    have h := (hasAlternatingRankSum_sub_of_remove_zero_locus (translationToUnitProd c) (Z := ((insert c S : Finset ℂ) : Set ℂ)ᶜ) hop
      (fun p => by simp [translationToUnitProd, sub_eq_zero]; tauto)
      (fun e => by simp [translationToUnitProd, hc]) ih hU).2
    rw [Finset.card_insert_of_notMem hc]
    convert h using 1
    push_cast
    ring

def affineShear (c s : ℂ) : ℂ × ℂ ≃ₜ ℂ × ℂ where
  toFun p := (p.1, p.2 + c + s * p.1)
  invFun p := (p.1, p.2 - c - s * p.1)
  left_inv p := Prod.ext rfl (by simp only; ring)
  right_inv p := Prod.ext rfl (by simp only; ring)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem affineShear_apply (c s : ℂ) (p : ℂ × ℂ) : affineShear c s p = (p.1, p.2 + c + s * p.1) := rfl

theorem affineShear_symm_apply (c s : ℂ) (p : ℂ × ℂ) :
    (affineShear c s).symm p = (p.1, p.2 - c - s * p.1) := rfl

def complOneLine : Set (ℂ × ℂ) := {p | p.1 ≠ 0}
def complTwoLines : Set (ℂ × ℂ) := {p | p.1 ≠ 0 ∧ p.2 + 1 + p.1 ≠ 0}
def complThreeLines : Set (ℂ × ℂ) := {p | p.1 ≠ 0 ∧ p.2 + 1 + p.1 ≠ 0 ∧ p.2 + 1 - p.1 ≠ 0}
def complFourLines : Set (ℂ × ℂ) :=
  {p | p.1 ≠ 0 ∧ p.2 + 1 + p.1 ≠ 0 ∧ p.2 + 1 - p.1 ≠ 0 ∧ p.2 - 1 + p.1 ≠ 0}

theorem complOneLine_isOpen_hasAlternatingRankSum_zero [Fact AlternatingRankSumBasicProperties] [Fact AlternatingRankSumOpenUnionFormula] [Fact AlternatingRankSumProdCircleZero] : IsOpen complOneLine ∧ HasAlternatingRankSum ↥complOneLine 0 := by
  have h0 := hasAlternatingRankSum_compl_finset ∅
  rw [Finset.coe_empty, compl_empty, Finset.card_empty] at h0
  exact hasAlternatingRankSum_sub_of_remove_zero_locus (Homeomorph.prodComm ℂ ℂ) isOpen_univ (fun p => by simp [complOneLine])
    (fun e => by simp) (hasAlternatingRankSum_univ (ℂ × ℂ)) h0

theorem complTwoLines_isOpen_hasAlternatingRankSum_zero [Fact AlternatingRankSumBasicProperties] [Fact AlternatingRankSumOpenUnionFormula] [Fact AlternatingRankSumProdCircleZero] : IsOpen complTwoLines ∧ HasAlternatingRankSum ↥complTwoLines 0 := by
  have h := hasAlternatingRankSum_sub_of_remove_zero_locus (affineShear 1 1) (Z := complTwoLines) (W := (({0} : Finset ℂ) : Set ℂ)ᶜ) complOneLine_isOpen_hasAlternatingRankSum_zero.1
    (fun p => by simp [complOneLine, complTwoLines, affineShear_apply])
    (fun e => by
      simp only [complOneLine, affineShear_symm_apply, Finset.coe_singleton, mem_compl_iff, mem_singleton_iff,
        mem_ofPred_eq])
    complOneLine_isOpen_hasAlternatingRankSum_zero.2 (hasAlternatingRankSum_compl_finset {0})
  simpa using h

theorem complThreeLines_isOpen_hasAlternatingRankSum_zero [Fact AlternatingRankSumBasicProperties] [Fact AlternatingRankSumOpenUnionFormula] [Fact AlternatingRankSumProdCircleZero] : IsOpen complThreeLines ∧ HasAlternatingRankSum ↥complThreeLines 0 := by
  have h := hasAlternatingRankSum_sub_of_remove_zero_locus (affineShear 1 (-1)) (Z := complThreeLines) (W := (({0} : Finset ℂ) : Set ℂ)ᶜ) complTwoLines_isOpen_hasAlternatingRankSum_zero.1
    (fun p => by simp [complTwoLines, complThreeLines, affineShear_apply, sub_eq_add_neg, and_assoc])
    (fun e => by
      simp only [complTwoLines, affineShear_symm_apply, Finset.coe_singleton, mem_compl_iff, mem_singleton_iff,
        mem_ofPred_eq]
      constructor
      · intro h
        refine ⟨h, fun h' => h ?_⟩
        linear_combination h' / 2
      · exact fun h => h.1)
    complTwoLines_isOpen_hasAlternatingRankSum_zero.2 (hasAlternatingRankSum_compl_finset {0})
  simpa using h

theorem complFourLines_isOpen_hasAlternatingRankSum_one [Fact AlternatingRankSumBasicProperties] [Fact AlternatingRankSumOpenUnionFormula] [Fact AlternatingRankSumProdCircleZero] : IsOpen complFourLines ∧ HasAlternatingRankSum ↥complFourLines 1 := by
  have h := hasAlternatingRankSum_sub_of_remove_zero_locus (affineShear (-1) 1) (Z := complFourLines) (W := (({0, 1} : Finset ℂ) : Set ℂ)ᶜ) complThreeLines_isOpen_hasAlternatingRankSum_zero.1
    (fun p => by simp [complThreeLines, complFourLines, affineShear_apply, sub_eq_add_neg, and_assoc])
    (fun e => by
      simp only [complThreeLines, affineShear_symm_apply, Finset.coe_insert, Finset.coe_singleton, mem_compl_iff,
        mem_insert_iff, mem_singleton_iff, not_or, mem_ofPred_eq]
      constructor
      · rintro ⟨h0, h1⟩
        refine ⟨h0, fun h => ?_, fun h => h1 ?_⟩
        · have h2 : (2 : ℂ) = 0 := by linear_combination h
          norm_num at h2
        · linear_combination -h / 2
      · rintro ⟨h0, -, h2⟩
        exact ⟨h0, fun h => h2 (by subst h; ring)⟩)
    complThreeLines_isOpen_hasAlternatingRankSum_zero.2 (hasAlternatingRankSum_compl_finset {0, 1})
  have hc : ({0, 1} : Finset ℂ).card = 2 := Finset.card_pair zero_ne_one
  rw [hc] at h
  norm_num at h
  exact h

theorem hasAlternatingRankSum_arrangementComplement_two [Fact AlternatingRankSumBasicProperties] [Fact AlternatingRankSumOpenUnionFormula] [Fact AlternatingRankSumProdCircleZero] : HasAlternatingRankSum ↥arrangementComplement 2 := by
  have h := hasAlternatingRankSum_sub_of_remove_zero_locus (affineShear (-1) (-1)) (Z := arrangementComplement) (W := (({0, -1} : Finset ℂ) : Set ℂ)ᶜ) complFourLines_isOpen_hasAlternatingRankSum_one.1
    (fun p => by simp [complFourLines, arrangementComplement, arrangementForm, Fin.forall_fin_succ, affineShear_apply, sub_eq_add_neg, and_assoc])
    (fun e => by
      simp only [complFourLines, affineShear_symm_apply, Finset.coe_insert, Finset.coe_singleton, mem_compl_iff,
        mem_insert_iff, mem_singleton_iff, not_or, mem_ofPred_eq]
      constructor
      · rintro ⟨h0, h1⟩
        refine ⟨h0, fun h => h1 ?_, fun h => ?_, fun h => h0 ?_⟩
        · linear_combination h / 2
        · have h2 : (2 : ℂ) = 0 := by linear_combination h
          norm_num at h2
        · linear_combination h / 2
      · rintro ⟨h0, h2, -, -⟩
        exact ⟨h0, fun h => h2 (by subst h; ring)⟩)
    complFourLines_isOpen_hasAlternatingRankSum_one.2 (hasAlternatingRankSum_compl_finset {0, -1})
  have hc : ({0, -1} : Finset ℂ).card = 2 := Finset.card_pair (by norm_num)
  rw [hc] at h
  norm_num at h
  exact h.2

end FourManifoldQuotient.LineArrangementComplement

namespace FourManifoldQuotient

theorem alternatingRankSumPuncturedPlaneAndArrangement_holds [Fact AlternatingRankSumBasicProperties] [Fact AlternatingRankSumOpenUnionFormula] [Fact AlternatingRankSumProdCircleZero] : AlternatingRankSumPuncturedPlaneAndArrangement :=
  ⟨LineArrangementComplement.hasAlternatingRankSum_compl_finset, LineArrangementComplement.hasAlternatingRankSum_arrangementComplement_two⟩

instance instFactAlternatingRankSumPuncturedPlaneAndArrangement [Fact AlternatingRankSumBasicProperties] [Fact AlternatingRankSumOpenUnionFormula]
    [Fact AlternatingRankSumProdCircleZero] : Fact AlternatingRankSumPuncturedPlaneAndArrangement := ⟨alternatingRankSumPuncturedPlaneAndArrangement_holds⟩

end FourManifoldQuotient
