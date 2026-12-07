import FourManifoldQuotient.CellHolonomy.FiveTupleWords

namespace FourManifoldQuotient

def consReduce (l : ℤ) : List ℤ → List ℤ
  | [] => [l]
  | m :: t => if m = -l then t else l :: m :: t

def freeReduce (w : List ℤ) : List ℤ := w.foldr consReduce []

def wordInv (w : List ℤ) : List ℤ := (w.map (fun n => -n)).reverse

def conjWordOfPos (s l : ℤ) : List ℤ :=
  if s = 1 then
    (if l = 3 then [-4, 3, 4] else if l = 4 then [-4, -3, 4, 3, 4] else if l = 5 then [5]
      else [s, l, -s])
  else if s = -1 then
    (if l = 3 then [3, 4, 3, -4, -3] else if l = 4 then [3, 4, -3] else if l = 5 then [5]
      else [s, l, -s])
  else if s = 2 then
    (if l = 3 then [3] else if l = 4 then [-5, 4, 5] else if l = 5 then [-5, -4, 5, 4, 5]
      else [s, l, -s])
  else if s = -2 then
    (if l = 3 then [3] else if l = 4 then [4, 5, 4, -5, -4] else if l = 5 then [4, 5, -4]
      else [s, l, -s])
  else [s, l, -s]

def conjWord (s l : ℤ) : List ℤ := if 0 < l then conjWordOfPos s l else wordInv (conjWordOfPos s (-l))

def isBaseLetter (l : ℤ) : Bool := l == 1 || l == -1 || l == 2 || l == -2

def isFiberLetter (l : ℤ) : Bool := l == 3 || l == -3 || l == 4 || l == -4 || l == 5 || l == -5

def normalFormCons (l : ℤ) (p : List ℤ × List ℤ) : List ℤ × List ℤ :=
  if isBaseLetter l then (freeReduce (p.1.flatMap (conjWord l)), consReduce l p.2)
  else if isFiberLetter l then (consReduce l p.1, p.2) else p

def normalFormPair (w : List ℤ) : List ℤ × List ℤ := w.foldr normalFormCons ([], [])

def normalForm (w : List ℤ) : List ℤ := (normalFormPair w).1 ++ (normalFormPair w).2

variable {G : Type} [Group G] (v : FiveTuple G)

namespace FiveTuple

@[simp] theorem letterValue_one : v.letterValue 1 = v.first := by simp [letterValue]
@[simp] theorem letterValue_two : v.letterValue 2 = v.second := by simp [letterValue]
@[simp] theorem letterValue_three : v.letterValue 3 = v.third := by simp [letterValue]
@[simp] theorem letterValue_four : v.letterValue 4 = v.fourth := by simp [letterValue]
@[simp] theorem letterValue_five : v.letterValue 5 = v.fifth := by simp [letterValue]
@[simp] theorem letterValue_neg_one : v.letterValue (-1) = v.first⁻¹ := by simp [letterValue]
@[simp] theorem letterValue_neg_two : v.letterValue (-2) = v.second⁻¹ := by simp [letterValue]
@[simp] theorem letterValue_neg_three : v.letterValue (-3) = v.third⁻¹ := by simp [letterValue]
@[simp] theorem letterValue_neg_four : v.letterValue (-4) = v.fourth⁻¹ := by simp [letterValue]
@[simp] theorem letterValue_neg_five : v.letterValue (-5) = v.fifth⁻¹ := by simp [letterValue]

theorem letterValue_neg (n : ℤ) : v.letterValue (-n) = (v.letterValue n)⁻¹ := by
  rcases (show n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = -1 ∨ n = -2 ∨ n = -3 ∨ n = -4 ∨
      n = -5 ∨ (n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 3 ∧ n ≠ 4 ∧ n ≠ 5 ∧ n ≠ -1 ∧ n ≠ -2 ∧ n ≠ -3 ∧ n ≠ -4 ∧
      n ≠ -5) by omega) with h | h | h | h | h | h | h | h | h | h | h
  any_goals (subst h; simp)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  simp only [letterValue, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, show ¬-n = 1 by omega,
    show ¬-n = 2 by omega, show ¬-n = 3 by omega, show ¬-n = 4 by omega, show ¬-n = 5 by omega,
    show ¬-n = -1 by omega, show ¬-n = -2 by omega, show ¬-n = -3 by omega,
    show ¬-n = -4 by omega, show ¬-n = -5 by omega, if_false, inv_one]

@[simp] theorem evalWord_nil : v.evalWord [] = 1 := rfl
@[simp] theorem evalWord_cons (n : ℤ) (w : List ℤ) : v.evalWord (n :: w) = v.letterValue n * v.evalWord w := by
  simp [evalWord]
@[simp] theorem evalWord_append (w w' : List ℤ) : v.evalWord (w ++ w') = v.evalWord w * v.evalWord w' := by
  simp [evalWord]
@[simp] theorem evalWord_wordInv (w : List ℤ) : v.evalWord (wordInv w) = (v.evalWord w)⁻¹ := by
  induction w with
  | nil => simp [wordInv]
  | cons n w ih =>
    have : wordInv (n :: w) = wordInv w ++ [-n] := by simp [wordInv]
    rw [this, evalWord_append, ih, evalWord_cons, evalWord_cons, evalWord_nil, letterValue_neg]; group

theorem evalWord_consReduce (l : ℤ) (w : List ℤ) : v.evalWord (consReduce l w) = v.letterValue l * v.evalWord w := by
  cases w with
  | nil => simp [consReduce]
  | cons m t =>
    simp only [consReduce]
    split_ifs with h
    · subst h; rw [evalWord_cons, letterValue_neg]; group
    · rfl

@[simp] theorem evalWord_freeReduce (w : List ℤ) : v.evalWord (freeReduce w) = v.evalWord w := by
  induction w with
  | nil => rfl
  | cons n w ih => simp only [freeReduce, List.foldr_cons] at ih ⊢; rw [evalWord_consReduce, ih, evalWord_cons]

theorem letterValue_mem_vertexSubgroup (n : ℤ) : v.letterValue n ∈ v.vertexSubgroup := by
  have ha : v.first ∈ v.vertexSubgroup := Subgroup.subset_closure (by simp)
  have hb : v.second ∈ v.vertexSubgroup := Subgroup.subset_closure (by simp)
  have h1 : v.third ∈ v.vertexSubgroup := Subgroup.subset_closure (by simp)
  have h2 : v.fourth ∈ v.vertexSubgroup := Subgroup.subset_closure (by simp)
  have h3 : v.fifth ∈ v.vertexSubgroup := Subgroup.subset_closure (by simp)
  unfold letterValue
  split_ifs <;> first | assumption | exact Subgroup.inv_mem _ (by assumption) | exact Subgroup.one_mem _

theorem evalWord_mem_vertexSubgroup (w : List ℤ) : v.evalWord w ∈ v.vertexSubgroup := by
  induction w with
  | nil => exact Subgroup.one_mem _
  | cons n w ih => rw [evalWord_cons]; exact Subgroup.mul_mem _ (letterValue_mem_vertexSubgroup v n) ih

end FiveTuple

namespace GeneratorRelations

variable {v}

theorem first_third_relator_eq_one (h : v.SatisfiesPureMappingClassRelations) : (v.first * v.third * v.first⁻¹) * (v.fourth⁻¹ * v.third * v.fourth)⁻¹ = 1 := mul_inv_eq_one.mpr h.conj_a_x1
theorem first_fourth_relator_eq_one (h : v.SatisfiesPureMappingClassRelations) : (v.first * v.fourth * v.first⁻¹) * (v.fourth⁻¹ * v.third⁻¹ * v.fourth * v.third * v.fourth)⁻¹ = 1 := mul_inv_eq_one.mpr h.conj_a_x2
theorem first_fifth_relator_eq_one (h : v.SatisfiesPureMappingClassRelations) : (v.first * v.fifth * v.first⁻¹) * (v.fifth)⁻¹ = 1 := mul_inv_eq_one.mpr h.conj_a_x3
theorem second_third_relator_eq_one (h : v.SatisfiesPureMappingClassRelations) : (v.second * v.third * v.second⁻¹) * (v.third)⁻¹ = 1 := mul_inv_eq_one.mpr h.conj_b_x1
theorem second_fourth_relator_eq_one (h : v.SatisfiesPureMappingClassRelations) : (v.second * v.fourth * v.second⁻¹) * (v.fifth⁻¹ * v.fourth * v.fifth)⁻¹ = 1 := mul_inv_eq_one.mpr h.conj_b_x2
theorem second_fifth_relator_eq_one (h : v.SatisfiesPureMappingClassRelations) : (v.second * v.fifth * v.second⁻¹) * (v.fifth⁻¹ * v.fourth⁻¹ * v.fifth * v.fourth * v.fifth)⁻¹ = 1 := mul_inv_eq_one.mpr h.conj_b_x3

theorem inv_first_mul_third_mul_first (h : v.SatisfiesPureMappingClassRelations) : (v.first⁻¹ * v.third * v.first) = (v.third * v.fourth * v.third * v.fourth⁻¹ * v.third⁻¹) := by
  rw [← mul_inv_eq_one]
  calc (v.first⁻¹ * v.third * v.first) * (v.third * v.fourth * v.third * v.fourth⁻¹ * v.third⁻¹)⁻¹ = ((v.first⁻¹ * v.third * v.first * v.third * v.fourth * v.third⁻¹ * v.fourth⁻¹ * v.first⁻¹ * v.fourth⁻¹ * v.third⁻¹ * v.fourth) * ((v.first * v.third * v.first⁻¹) * (v.fourth⁻¹ * v.third * v.fourth)⁻¹)⁻¹ * (v.first⁻¹ * v.third * v.first * v.third * v.fourth * v.third⁻¹ * v.fourth⁻¹ * v.first⁻¹ * v.fourth⁻¹ * v.third⁻¹ * v.fourth)⁻¹) * ((v.first⁻¹ * v.third * v.first * v.third * v.fourth * v.third⁻¹ * v.fourth⁻¹ * v.first⁻¹) * ((v.first * v.fourth * v.first⁻¹) * (v.fourth⁻¹ * v.third⁻¹ * v.fourth * v.third * v.fourth)⁻¹)⁻¹ * (v.first⁻¹ * v.third * v.first * v.third * v.fourth * v.third⁻¹ * v.fourth⁻¹ * v.first⁻¹)⁻¹) * ((v.first⁻¹ * v.third * v.first * v.third * v.fourth * v.third⁻¹ * v.first⁻¹) * ((v.first * v.third * v.first⁻¹) * (v.fourth⁻¹ * v.third * v.fourth)⁻¹)⁻¹ * (v.first⁻¹ * v.third * v.first * v.third * v.fourth * v.third⁻¹ * v.first⁻¹)⁻¹) * ((v.first⁻¹ * v.third * v.first * v.third * v.first⁻¹) * ((v.first * v.fourth * v.first⁻¹) * (v.fourth⁻¹ * v.third⁻¹ * v.fourth * v.third * v.fourth)⁻¹) * (v.first⁻¹ * v.third * v.first * v.third * v.first⁻¹)⁻¹) * ((v.first⁻¹ * v.third) * ((v.first * v.third * v.first⁻¹) * (v.fourth⁻¹ * v.third * v.fourth)⁻¹) * (v.first⁻¹ * v.third)⁻¹) := by group
    _ = 1 := by rw [first_third_relator_eq_one h, first_fourth_relator_eq_one h]; group

theorem inv_first_mul_fourth_mul_first (h : v.SatisfiesPureMappingClassRelations) : (v.first⁻¹ * v.fourth * v.first) = (v.third * v.fourth * v.third⁻¹) := by
  rw [← mul_inv_eq_one]
  calc (v.first⁻¹ * v.fourth * v.first) * (v.third * v.fourth * v.third⁻¹)⁻¹ = ((v.first⁻¹ * v.fourth * v.first * v.third * v.fourth⁻¹ * v.third⁻¹ * v.first⁻¹ * v.third * v.fourth * v.first * v.third⁻¹ * v.first⁻¹) * ((v.first * v.third * v.first⁻¹) * (v.fourth⁻¹ * v.third * v.fourth)⁻¹) * (v.first⁻¹ * v.fourth * v.first * v.third * v.fourth⁻¹ * v.third⁻¹ * v.first⁻¹ * v.third * v.fourth * v.first * v.third⁻¹ * v.first⁻¹)⁻¹) * ((v.first⁻¹ * v.fourth * v.first * v.third * v.fourth⁻¹ * v.third⁻¹ * v.first⁻¹ * v.fourth⁻¹ * v.third * v.fourth) * ((v.first * v.fourth * v.first⁻¹) * (v.fourth⁻¹ * v.third⁻¹ * v.fourth * v.third * v.fourth)⁻¹)⁻¹ * (v.first⁻¹ * v.fourth * v.first * v.third * v.fourth⁻¹ * v.third⁻¹ * v.first⁻¹ * v.fourth⁻¹ * v.third * v.fourth)⁻¹) * ((v.first⁻¹ * v.fourth * v.first * v.third * v.fourth⁻¹ * v.third⁻¹ * v.first⁻¹) * ((v.first * v.third * v.first⁻¹) * (v.fourth⁻¹ * v.third * v.fourth)⁻¹)⁻¹ * (v.first⁻¹ * v.fourth * v.first * v.third * v.fourth⁻¹ * v.third⁻¹ * v.first⁻¹)⁻¹) := by group
    _ = 1 := by rw [first_third_relator_eq_one h, first_fourth_relator_eq_one h]; group

theorem inv_first_mul_fifth_mul_first (h : v.SatisfiesPureMappingClassRelations) : (v.first⁻¹ * v.fifth * v.first) = (v.fifth) := by
  rw [← mul_inv_eq_one]
  calc (v.first⁻¹ * v.fifth * v.first) * (v.fifth)⁻¹ = ((v.first⁻¹) * ((v.first * v.fifth * v.first⁻¹) * (v.fifth)⁻¹)⁻¹ * (v.first⁻¹)⁻¹) := by group
    _ = 1 := by rw [first_fifth_relator_eq_one h]; group

theorem inv_second_mul_third_mul_second (h : v.SatisfiesPureMappingClassRelations) : (v.second⁻¹ * v.third * v.second) = (v.third) := by
  rw [← mul_inv_eq_one]
  calc (v.second⁻¹ * v.third * v.second) * (v.third)⁻¹ = ((v.second⁻¹) * ((v.second * v.third * v.second⁻¹) * (v.third)⁻¹)⁻¹ * (v.second⁻¹)⁻¹) := by group
    _ = 1 := by rw [second_third_relator_eq_one h]; group

theorem inv_second_mul_fourth_mul_second (h : v.SatisfiesPureMappingClassRelations) : (v.second⁻¹ * v.fourth * v.second) = (v.fourth * v.fifth * v.fourth * v.fifth⁻¹ * v.fourth⁻¹) := by
  rw [← mul_inv_eq_one]
  calc (v.second⁻¹ * v.fourth * v.second) * (v.fourth * v.fifth * v.fourth * v.fifth⁻¹ * v.fourth⁻¹)⁻¹ = ((v.second⁻¹ * v.fourth * v.second * v.fourth * v.fifth * v.fourth⁻¹ * v.fifth⁻¹ * v.second⁻¹ * v.fifth⁻¹ * v.fourth⁻¹ * v.fifth) * ((v.second * v.fourth * v.second⁻¹) * (v.fifth⁻¹ * v.fourth * v.fifth)⁻¹)⁻¹ * (v.second⁻¹ * v.fourth * v.second * v.fourth * v.fifth * v.fourth⁻¹ * v.fifth⁻¹ * v.second⁻¹ * v.fifth⁻¹ * v.fourth⁻¹ * v.fifth)⁻¹) * ((v.second⁻¹ * v.fourth * v.second * v.fourth * v.fifth * v.fourth⁻¹ * v.fifth⁻¹ * v.second⁻¹) * ((v.second * v.fifth * v.second⁻¹) * (v.fifth⁻¹ * v.fourth⁻¹ * v.fifth * v.fourth * v.fifth)⁻¹)⁻¹ * (v.second⁻¹ * v.fourth * v.second * v.fourth * v.fifth * v.fourth⁻¹ * v.fifth⁻¹ * v.second⁻¹)⁻¹) * ((v.second⁻¹ * v.fourth * v.second * v.fourth * v.fifth * v.fourth⁻¹ * v.second⁻¹) * ((v.second * v.fourth * v.second⁻¹) * (v.fifth⁻¹ * v.fourth * v.fifth)⁻¹)⁻¹ * (v.second⁻¹ * v.fourth * v.second * v.fourth * v.fifth * v.fourth⁻¹ * v.second⁻¹)⁻¹) * ((v.second⁻¹ * v.fourth * v.second * v.fourth * v.second⁻¹) * ((v.second * v.fifth * v.second⁻¹) * (v.fifth⁻¹ * v.fourth⁻¹ * v.fifth * v.fourth * v.fifth)⁻¹) * (v.second⁻¹ * v.fourth * v.second * v.fourth * v.second⁻¹)⁻¹) * ((v.second⁻¹ * v.fourth) * ((v.second * v.fourth * v.second⁻¹) * (v.fifth⁻¹ * v.fourth * v.fifth)⁻¹) * (v.second⁻¹ * v.fourth)⁻¹) := by group
    _ = 1 := by rw [second_fourth_relator_eq_one h, second_fifth_relator_eq_one h]; group

theorem inv_second_mul_fifth_mul_second (h : v.SatisfiesPureMappingClassRelations) : (v.second⁻¹ * v.fifth * v.second) = (v.fourth * v.fifth * v.fourth⁻¹) := by
  rw [← mul_inv_eq_one]
  calc (v.second⁻¹ * v.fifth * v.second) * (v.fourth * v.fifth * v.fourth⁻¹)⁻¹ = ((v.second⁻¹ * v.fifth * v.second * v.fourth * v.fifth⁻¹ * v.fourth⁻¹ * v.second⁻¹ * v.fourth * v.fifth * v.second * v.fourth⁻¹ * v.second⁻¹) * ((v.second * v.fourth * v.second⁻¹) * (v.fifth⁻¹ * v.fourth * v.fifth)⁻¹) * (v.second⁻¹ * v.fifth * v.second * v.fourth * v.fifth⁻¹ * v.fourth⁻¹ * v.second⁻¹ * v.fourth * v.fifth * v.second * v.fourth⁻¹ * v.second⁻¹)⁻¹) * ((v.second⁻¹ * v.fifth * v.second * v.fourth * v.fifth⁻¹ * v.fourth⁻¹ * v.second⁻¹ * v.fifth⁻¹ * v.fourth * v.fifth) * ((v.second * v.fifth * v.second⁻¹) * (v.fifth⁻¹ * v.fourth⁻¹ * v.fifth * v.fourth * v.fifth)⁻¹)⁻¹ * (v.second⁻¹ * v.fifth * v.second * v.fourth * v.fifth⁻¹ * v.fourth⁻¹ * v.second⁻¹ * v.fifth⁻¹ * v.fourth * v.fifth)⁻¹) * ((v.second⁻¹ * v.fifth * v.second * v.fourth * v.fifth⁻¹ * v.fourth⁻¹ * v.second⁻¹) * ((v.second * v.fourth * v.second⁻¹) * (v.fifth⁻¹ * v.fourth * v.fifth)⁻¹)⁻¹ * (v.second⁻¹ * v.fifth * v.second * v.fourth * v.fifth⁻¹ * v.fourth⁻¹ * v.second⁻¹)⁻¹) := by group
    _ = 1 := by rw [second_fourth_relator_eq_one h, second_fifth_relator_eq_one h]; group

theorem evalWord_conjWordOfPos (h : v.SatisfiesPureMappingClassRelations) (s l : ℤ) :
    v.evalWord (conjWordOfPos s l) = v.letterValue s * v.letterValue l * (v.letterValue s)⁻¹ := by
  have e1 := h.conj_a_x1; have e2 := h.conj_a_x2; have e3 := h.conj_a_x3; have e4 := h.conj_b_x1; have e5 := h.conj_b_x2
  have e6 := h.conj_b_x3; have f1 := inv_first_mul_third_mul_first h; have f2 := inv_first_mul_fourth_mul_first h; have f3 := inv_first_mul_fifth_mul_first h; have f4 := inv_second_mul_third_mul_second h
  have f5 := inv_second_mul_fourth_mul_second h; have f6 := inv_second_mul_fifth_mul_second h
  simp only [mul_assoc] at e1 e2 e3 e4 e5 e6 f1 f2 f3 f4 f5 f6
  replace e1 := e1.symm; replace e2 := e2.symm; replace e3 := e3.symm; replace e4 := e4.symm
  replace e5 := e5.symm; replace e6 := e6.symm; replace f1 := f1.symm; replace f2 := f2.symm
  replace f3 := f3.symm; replace f4 := f4.symm; replace f5 := f5.symm; replace f6 := f6.symm
  unfold conjWordOfPos
  split_ifs <;> subst_vars <;>
    simp only [FiveTuple.evalWord_cons, FiveTuple.evalWord_nil, FiveTuple.letterValue_one, FiveTuple.letterValue_two, FiveTuple.letterValue_three,
      FiveTuple.letterValue_four, FiveTuple.letterValue_five, FiveTuple.letterValue_neg, mul_one, inv_inv, mul_assoc] <;>
    first | rfl | assumption

theorem evalWord_conjWord (h : v.SatisfiesPureMappingClassRelations) (s l : ℤ) :
    v.evalWord (conjWord s l) = v.letterValue s * v.letterValue l * (v.letterValue s)⁻¹ := by
  unfold conjWord
  split_ifs
  · exact evalWord_conjWordOfPos h s l
  · rw [FiveTuple.evalWord_wordInv, evalWord_conjWordOfPos h, FiveTuple.letterValue_neg]; group

theorem evalWord_flatMap_conjWord (h : v.SatisfiesPureMappingClassRelations) (s : ℤ) (X : List ℤ) :
    v.evalWord (X.flatMap (conjWord s)) = v.letterValue s * v.evalWord X * (v.letterValue s)⁻¹ := by
  induction X with
  | nil => simp
  | cons n X ih => rw [List.flatMap_cons, FiveTuple.evalWord_append, ih, evalWord_conjWord h, FiveTuple.evalWord_cons]; group

theorem letterValue_eq_one (l : ℤ) (h1 : ¬ isBaseLetter l = true) (h2 : ¬ isFiberLetter l = true) : v.letterValue l = 1 := by
  unfold FiveTuple.letterValue
  simp_all [isBaseLetter, isFiberLetter]

theorem evalWord_normalFormCons_mul (h : v.SatisfiesPureMappingClassRelations) (l : ℤ) (p : List ℤ × List ℤ) :
    v.evalWord (normalFormCons l p).1 * v.evalWord (normalFormCons l p).2 = v.letterValue l * (v.evalWord p.1 * v.evalWord p.2) := by
  unfold normalFormCons
  split_ifs with h1 h2
  · simp only [FiveTuple.evalWord_freeReduce, FiveTuple.evalWord_consReduce, evalWord_flatMap_conjWord h]; group
  · simp only [FiveTuple.evalWord_consReduce]; group
  · rw [letterValue_eq_one l h1 h2, one_mul]

theorem evalWord_normalFormPair_mul (h : v.SatisfiesPureMappingClassRelations) (w : List ℤ) : v.evalWord (normalFormPair w).1 * v.evalWord (normalFormPair w).2 = v.evalWord w := by
  induction w with
  | nil => simp [normalFormPair]
  | cons n w ih =>
    have : normalFormPair (n :: w) = normalFormCons n (normalFormPair w) := rfl
    rw [this, evalWord_normalFormCons_mul h, ih, FiveTuple.evalWord_cons]

end GeneratorRelations

theorem FiveTuple.SatisfiesPureMappingClassRelations.evalWord_normalForm {v : FiveTuple G} (h : v.SatisfiesPureMappingClassRelations) (w : List ℤ) : v.evalWord (normalForm w) = v.evalWord w := by
  rw [normalForm, FiveTuple.evalWord_append]; exact GeneratorRelations.evalWord_normalFormPair_mul h w

theorem FiveTuple.SatisfiesPureMappingClassRelations.evalWord_eq_of_normalForm_eq {v : FiveTuple G} (h : v.SatisfiesPureMappingClassRelations) {w w' : List ℤ} (hw : normalForm w = normalForm w') :
    v.evalWord w = v.evalWord w' := by
  rw [← h.evalWord_normalForm w, ← h.evalWord_normalForm w', hw]

end FourManifoldQuotient
