import ClassicalDifferentialTopology.ClassicalTopology.FundamentalGroupPushout.StraightLineHomotopy
import Mathlib.Topology.UnitInterval
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section

open unitInterval Set
open scoped Classical

namespace ClassicalDifferentialTopology.ClassicalTopology.FundamentalGroupOfUnion

universe u v w
variable {X : Type u} [TopologicalSpace X] {ι : Type v} {K : Type w} [Group K]

structure CompatiblePathFunctions (W : ι → Set X) (K : Type w) [Group K] where
  valueOnCover : ι → C(I, X) → K
  pathValue_eq_of_homotopy : ∀ (i : ι) {a b : X} {γ₀ γ₁ : Path a b} (F : γ₀.Homotopy γ₁),
    (∀ p, F p ∈ W i) → valueOnCover i γ₀ = valueOnCover i γ₁
  pathValue_trans : ∀ (i : ι) {a b c : X} (γ : Path a b) (γ' : Path b c),
    (∀ t, γ t ∈ W i) → (∀ t, γ' t ∈ W i) → valueOnCover i (γ.trans γ') = valueOnCover i γ * valueOnCover i γ'
  pathValue_eq_of_mem_inter : ∀ (i j : ι) {a b : X} (γ : Path a b),
    (∀ t, γ t ∈ W i) → (∀ t, γ t ∈ W j) → valueOnCover i γ = valueOnCover j γ

namespace CompatiblePathFunctions

variable {W : ι → Set X} (L : CompatiblePathFunctions W K)

lemma pathValue_congr_coe (i : ι) {a b a' b' : X} {γ : Path a b} {γ' : Path a' b'}
    (h : (γ : C(I, X)) = γ') : L.valueOnCover i γ = L.valueOnCover i γ' := by rw [h]

lemma pathValue_refl (i : ι) {a : X} (ha : a ∈ W i) : L.valueOnCover i (Path.refl a) = 1 := by
  have h := L.pathValue_trans i (Path.refl a) (Path.refl a) (fun _ => ha) (fun _ => ha)
  rw [Path.refl_trans_refl] at h
  simpa using h

lemma pathValue_cast (i : ι) {a b a' b' : X} (γ : Path a b) (ha : a' = a) (hb : b' = b) :
    L.valueOnCover i (γ.cast ha hb) = L.valueOnCover i γ := rfl

def IsSmall (W : ι → Set X) {a b : X} (γ : Path a b) : Prop := ∃ i, ∀ t, γ t ∈ W i

def commonPathValue {a b : X} (γ : Path a b) : K :=
  if h : IsSmall W γ then L.valueOnCover h.choose γ else 1

lemma commonValue_eq_pathValue {a b : X} {γ : Path a b} {i : ι} (h : ∀ t, γ t ∈ W i) : L.commonPathValue γ = L.valueOnCover i γ := by
  have hg : IsSmall W γ := ⟨i, h⟩
  rw [commonPathValue, dif_pos hg]
  exact L.pathValue_eq_of_mem_inter _ _ γ hg.choose_spec h

lemma commonValue_congr {a b a' b' : X} {γ : Path a b} {γ' : Path a' b'} (h : (γ : C(I, X)) = γ') :
    L.commonPathValue γ = L.commonPathValue γ' := by
  have hfun : ∀ t, γ t = γ' t := fun t => by
    simpa using congrArg (fun f : C(I, X) => f t) h
  by_cases hg : IsSmall W γ
  · obtain ⟨i, hi⟩ := hg
    rw [L.commonValue_eq_pathValue hi, L.commonValue_eq_pathValue (i := i) (fun t => (hfun t) ▸ hi t), L.pathValue_congr_coe i h]
  · have hg' : ¬ IsSmall W γ' := fun ⟨i, hi⟩ => hg ⟨i, fun t => (hfun t).symm ▸ hi t⟩
    rw [commonPathValue, commonPathValue, dif_neg hg, dif_neg hg']

lemma commonValue_refl (a : X) (hcov : ⋃ i, W i = univ) : L.commonPathValue (Path.refl a) = 1 := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov ▸ mem_univ a : a ∈ ⋃ i, W i)
  rw [L.commonValue_eq_pathValue (i := i) (fun _ => hi), L.pathValue_refl i hi]

def SubpathMapsTo (W : ι → Set X) (γ : C(I, X)) (s t : I) (i : ι) : Prop := ∀ x ∈ uIcc s t, γ x ∈ W i

lemma SubpathMapsTo.mono {γ : C(I, X)} {s t s' t' : I} {i : ι} (h : SubpathMapsTo W γ s t i)
    (hs : s' ∈ uIcc s t) (ht : t' ∈ uIcc s t) : SubpathMapsTo W γ s' t' i :=
  fun x hx => h x (uIcc_subset_uIcc hs ht hx)

lemma SubpathMapsTo.subpath_mem {a b : X} {γ : Path a b} {s t : I} {i : ι} (h : SubpathMapsTo W γ s t i)
    (x : I) : γ.subpath s t x ∈ W i :=
  h _ (segmentPath_mem_uIcc s t x)

def subpathValue {a b : X} (γ : Path a b) (s t : I) : K := L.commonPathValue (γ.subpath s t)

lemma subpathValue_eq {a b : X} {γ : Path a b} {s t : I} {i : ι} (h : SubpathMapsTo W γ s t i) :
    L.subpathValue γ s t = L.valueOnCover i (γ.subpath s t) :=
  L.commonValue_eq_pathValue h.subpath_mem

lemma subpathValue_self {a b : X} (γ : Path a b) (s : I) (hcov : ⋃ i, W i = univ) :
    L.subpathValue γ s s = 1 := by
  rw [subpathValue, Path.subpath_self]; exact L.commonValue_refl _ hcov

lemma subpathValue_eq_mul {a b : X} (γ : Path a b) {s t u : I} {i : ι} (h : SubpathMapsTo W γ s u i)
    (ht : t ∈ uIcc s u) : L.subpathValue γ s u = L.subpathValue γ s t * L.subpathValue γ t u := by
  have hst : SubpathMapsTo W γ s t i := h.mono left_mem_uIcc ht
  have htu : SubpathMapsTo W γ t u i := h.mono ht right_mem_uIcc
  rw [L.subpathValue_eq h, L.subpathValue_eq hst, L.subpathValue_eq htu, ← L.pathValue_trans i _ _ hst.subpath_mem htu.subpath_mem]
  let F := (lineHomotopy ((segmentPath s t).trans (segmentPath t u)) (segmentPath s u)).map (γ : C(I, X))
  have hF : ∀ p, F p ∈ W i := by
    intro p
    rw [Path.Homotopy.map_apply_eq]
    refine h _ (lineHomotopy_mem_uIcc_of_forall_mem _ _ (fun x => ?_) (fun x => segmentPath_mem_uIcc s u x) p)
    have hx : ((segmentPath s t).trans (segmentPath t u)) x ∈ range ((segmentPath s t).trans (segmentPath t u)) := mem_range_self x
    rw [Path.trans_range] at hx
    rcases hx with ⟨y, hy⟩ | ⟨y, hy⟩ <;> rw [← hy]
    · exact uIcc_subset_uIcc left_mem_uIcc ht (segmentPath_mem_uIcc s t y)
    · exact uIcc_subset_uIcc ht right_mem_uIcc (segmentPath_mem_uIcc t u y)
  have := L.pathValue_eq_of_homotopy i F hF
  rw [Path.map_trans] at this
  exact this.symm

noncomputable def subdivisionProduct {a b : X} (γ : Path a b) : List I → K
  | [] => 1
  | [_] => 1
  | s :: t :: l => L.subpathValue γ s t * subdivisionProduct γ (t :: l)

@[simp] lemma subdivisionProduct_nil {a b : X} (γ : Path a b) : L.subdivisionProduct γ [] = 1 := rfl
@[simp] lemma subdivisionProduct_singleton {a b : X} (γ : Path a b) (s : I) : L.subdivisionProduct γ [s] = 1 := rfl
@[simp] lemma subdivisionProduct_cons_cons {a b : X} (γ : Path a b) (s t : I) (l : List I) :
    L.subdivisionProduct γ (s :: t :: l) = L.subpathValue γ s t * L.subdivisionProduct γ (t :: l) := rfl

noncomputable def IsAdmissibleList (W : ι → Set X) (γ : C(I, X)) : List I → Prop
  | [] => True
  | [_] => True
  | s :: t :: l => (∃ i, SubpathMapsTo W γ s t i) ∧ IsAdmissibleList W γ (t :: l)

@[simp] lemma isAdmissibleList_nil (γ : C(I, X)) : IsAdmissibleList W γ [] := trivial
@[simp] lemma isAdmissibleList_singleton (γ : C(I, X)) (s : I) : IsAdmissibleList W γ [s] := trivial
@[simp] lemma isAdmissibleList_cons_cons (γ : C(I, X)) (s t : I) (l : List I) :
    IsAdmissibleList W γ (s :: t :: l) ↔ (∃ i, SubpathMapsTo W γ s t i) ∧ IsAdmissibleList W γ (t :: l) := Iff.rfl

variable (hcov : ⋃ i, W i = univ)
include hcov

omit [TopologicalSpace X] in
lemma exists_mem (x : X) : ∃ i, x ∈ W i := mem_iUnion.mp (hcov ▸ mem_univ x)

lemma exists_subpathMapsTo_self (γ : C(I, X)) (s : I) : ∃ i, SubpathMapsTo W γ s s i := by
  obtain ⟨i, hi⟩ := exists_mem hcov (γ s)
  exact ⟨i, fun x hx => by rw [uIcc_self, mem_singleton_iff] at hx; exact hx ▸ hi⟩

lemma subdivisionProduct_orderedInsert {a b : X} (γ : Path a b) (u : I) :
    ∀ (l : List I) (s : I), IsAdmissibleList W γ (s :: l) → s ≤ u → u ≤ (s :: l).getLast (List.cons_ne_nil _ _) →
      L.subdivisionProduct γ ((s :: l).orderedInsert (· ≤ ·) u) = L.subdivisionProduct γ (s :: l) ∧
        IsAdmissibleList W γ ((s :: l).orderedInsert (· ≤ ·) u)
  | [], s, _, hsu, hul => by
    have hus : u = s := le_antisymm (by simpa using hul) hsu
    subst hus
    simp [L.subpathValue_self γ u hcov, exists_subpathMapsTo_self hcov]
  | t :: l, s, hadm, hsu, hul => by
    by_cases hus : u ≤ s
    · have : u = s := le_antisymm hus hsu
      subst this
      simp [hadm.1, hadm.2, L.subpathValue_self γ u hcov, exists_subpathMapsTo_self hcov]
    · rw [List.orderedInsert_cons, if_neg hus]
      by_cases hut : u ≤ t
      · rw [List.orderedInsert_cons, if_pos hut]
        obtain ⟨⟨i, hi⟩, hadm'⟩ := hadm
        have hu : u ∈ uIcc s t := by
          rw [uIcc_of_le (hsu.trans hut)]; exact ⟨hsu, hut⟩
        refine ⟨?_, ⟨i, hi.mono left_mem_uIcc hu⟩, ⟨i, hi.mono hu right_mem_uIcc⟩, hadm'⟩
        rw [subdivisionProduct_cons_cons, subdivisionProduct_cons_cons, subdivisionProduct_cons_cons, ← mul_assoc,
          ← L.subpathValue_eq_mul γ hi hu]
      · have htu : t ≤ u := le_of_not_ge hut
        have hul' : u ≤ (t :: l).getLast (List.cons_ne_nil _ _) := by
          simpa [List.getLast_cons (List.cons_ne_nil t l)] using hul
        obtain ⟨ih, ihadm⟩ := subdivisionProduct_orderedInsert γ u l t hadm.2 htu hul'
        rw [List.orderedInsert_cons, if_neg hut] at ih ihadm ⊢
        exact ⟨by rw [subdivisionProduct_cons_cons, subdivisionProduct_cons_cons, ih], hadm.1, ihadm⟩

def orderedInsertAll (m l : List I) : List I := m.foldr (fun u acc => acc.orderedInsert (· ≤ ·) u) l

omit hcov in
lemma orderedInsertAll_nil (l : List I) : orderedInsertAll [] l = l := rfl
omit hcov in
lemma orderedInsertAll_cons (u : I) (m l : List I) :
    orderedInsertAll (u :: m) l = (orderedInsertAll m l).orderedInsert (· ≤ ·) u := rfl

omit hcov in
lemma perm_orderedInsertAll (m l : List I) : (orderedInsertAll m l).Perm (m ++ l) := by
  induction m with
  | nil => simp [orderedInsertAll_nil]
  | cons u m ih =>
    rw [orderedInsertAll_cons]
    exact (List.perm_orderedInsert _ _ _).trans (ih.cons u)

omit hcov in
lemma headOption_orderedInsert (u s : I) (l : List I) :
    ((s :: l).orderedInsert (· ≤ ·) u).head? = some (if u ≤ s then u else s) := by
  rw [List.orderedInsert_cons]; split <;> simp

omit hcov in
lemma getLastOption_orderedInsert (u : I) : ∀ (l : List I) (s : I),
    u ≤ (s :: l).getLast (List.cons_ne_nil _ _) →
      ((s :: l).orderedInsert (· ≤ ·) u).getLast? = (s :: l).getLast?
  | [], s, h => by
    have h : u ≤ s := by simpa using h
    simp [h]
  | t :: l, s, h => by
    rw [List.orderedInsert_cons]
    split
    · simp [List.getLast?_cons_cons]
    · have h' : u ≤ (t :: l).getLast (List.cons_ne_nil _ _) := by
        simpa [List.getLast_cons (List.cons_ne_nil t l)] using h
      have ih := getLastOption_orderedInsert u l t h'
      have hne : (t :: l).orderedInsert (· ≤ ·) u ≠ [] := by
        rw [List.orderedInsert_cons]; split <;> simp
      obtain ⟨x, L', hL⟩ := List.exists_cons_of_ne_nil hne
      rw [hL, List.getLast?_cons_cons, ← hL, ih, List.getLast?_cons_cons]

omit hcov in
structure IsSubdivision (W : ι → Set X) (γ : C(I, X)) (l : List I) : Prop where
  head_eq_zero : l.head? = some 0
  getLast_eq_one : l.getLast? = some 1
  sorted : l.Pairwise (· ≤ ·)
  isAdmissibleList : IsAdmissibleList W γ l

omit hcov in
lemma IsSubdivision.exists_eq_zero_cons {γ : C(I, X)} {l : List I} (h : IsSubdivision W γ l) :
    ∃ l', l = 0 :: l' := by
  obtain ⟨hd, -, -, -⟩ := h
  cases l with
  | nil => simp at hd
  | cons s l' => exact ⟨l', by simp at hd; rw [hd]⟩

lemma subdivisionProduct_orderedInsertAll {a b : X} (γ : Path a b) {l : List I} (hl : IsSubdivision W γ l) :
    ∀ m : List I, L.subdivisionProduct γ (orderedInsertAll m l) = L.subdivisionProduct γ l ∧ IsSubdivision W γ (orderedInsertAll m l)
  | [] => ⟨rfl, hl⟩
  | u :: m => by
    obtain ⟨ih, ihs⟩ := subdivisionProduct_orderedInsertAll γ hl m
    obtain ⟨l', hl'⟩ := ihs.exists_eq_zero_cons
    rw [orderedInsertAll_cons, ← ih, hl']
    rw [hl'] at ihs
    have hlast : (0 :: l').getLast (List.cons_ne_nil _ _) = 1 := by
      have := ihs.getLast_eq_one
      rw [List.getLast?_eq_getLast_of_ne_nil (List.cons_ne_nil _ _)] at this
      simpa using this
    obtain ⟨hc, hadm⟩ := L.subdivisionProduct_orderedInsert hcov γ u l' 0 ihs.isAdmissibleList bot_le (hlast ▸ le_top)
    refine ⟨hc, ?_, ?_, List.Pairwise.orderedInsert u _ ihs.sorted, hadm⟩
    · rw [headOption_orderedInsert]; split
      · next h => simp [le_antisymm h bot_le]
      · rfl
    · rw [getLastOption_orderedInsert u l' 0 (hlast ▸ le_top), ihs.getLast_eq_one]

omit hcov in
lemma subpathValue_congr {a b a' b' : X} {γ : Path a b} {γ' : Path a' b'} (h : (γ : C(I, X)) = γ')
    (s t : I) : L.subpathValue γ s t = L.subpathValue γ' s t := by
  apply L.commonValue_congr
  ext x
  simpa [Path.subpath] using congrArg (fun f : C(I, X) => f (Set.Icc.convexComb s t x)) h

omit hcov in
lemma subdivisionProduct_congr {a b a' b' : X} {γ : Path a b} {γ' : Path a' b'} (h : (γ : C(I, X)) = γ') :
    ∀ l : List I, L.subdivisionProduct γ l = L.subdivisionProduct γ' l
  | [] => rfl
  | [_] => rfl
  | s :: t :: l => by rw [subdivisionProduct_cons_cons, subdivisionProduct_cons_cons, L.subpathValue_congr h, subdivisionProduct_congr h (t :: l)]

lemma subdivisionProduct_eq_of_isSubdivision {a b : X} (γ : Path a b) {l l' : List I}
    (hl : IsSubdivision W γ l) (hl' : IsSubdivision W γ l') : L.subdivisionProduct γ l = L.subdivisionProduct γ l' := by
  obtain ⟨h₁, hs₁⟩ := L.subdivisionProduct_orderedInsertAll hcov γ hl l'
  obtain ⟨h₂, hs₂⟩ := L.subdivisionProduct_orderedInsertAll hcov γ hl' l
  have : orderedInsertAll l' l = orderedInsertAll l l' := by
    apply List.Perm.eq_of_pairwise' hs₁.sorted hs₂.sorted
    exact (perm_orderedInsertAll l' l).trans (List.perm_append_comm.trans (perm_orderedInsertAll l l').symm)
  rw [← h₁, this, h₂]

noncomputable def consecutiveTerms (t : ℕ → I) : ℕ → ℕ → List I
  | k, 0 => [t k]
  | k, m + 1 => t k :: consecutiveTerms t (k + 1) m

omit hcov

@[simp] lemma consecutiveTerms_zero (t : ℕ → I) (k : ℕ) : consecutiveTerms t k 0 = [t k] := rfl
@[simp] lemma consecutiveTerms_succ (t : ℕ → I) (k m : ℕ) :
    consecutiveTerms t k (m + 1) = t k :: consecutiveTerms t (k + 1) m := rfl

lemma consecutiveTerms_ne_nil (t : ℕ → I) (k m : ℕ) : consecutiveTerms t k m ≠ [] := by
  cases m <;> simp

lemma headOption_consecutiveTerms (t : ℕ → I) (k m : ℕ) : (consecutiveTerms t k m).head? = some (t k) := by
  cases m <;> simp

lemma getLastOption_consecutiveTerms (t : ℕ → I) : ∀ (k m : ℕ), (consecutiveTerms t k m).getLast? = some (t (k + m))
  | k, 0 => by simp
  | k, m + 1 => by
    rw [consecutiveTerms_succ]
    obtain ⟨x, L', hL⟩ := List.exists_cons_of_ne_nil (consecutiveTerms_ne_nil t (k + 1) m)
    rw [hL, List.getLast?_cons_cons, ← hL, getLastOption_consecutiveTerms t (k + 1) m, Nat.add_right_comm,
      Nat.add_assoc]

lemma exists_eq_of_mem_consecutiveTerms (t : ℕ → I) : ∀ {k m : ℕ} {x : I}, x ∈ consecutiveTerms t k m → ∃ j, k ≤ j ∧ x = t j
  | k, 0, x, h => ⟨k, le_rfl, by simpa using h⟩
  | k, m + 1, x, h => by
    rw [consecutiveTerms_succ, List.mem_cons] at h
    rcases h with h | h
    · exact ⟨k, le_rfl, h⟩
    · obtain ⟨j, hj, rfl⟩ := exists_eq_of_mem_consecutiveTerms t h
      exact ⟨j, (Nat.le_succ k).trans hj, rfl⟩

lemma pairwise_consecutiveTerms {t : ℕ → I} (ht : Monotone t) : ∀ (k m : ℕ),
    (consecutiveTerms t k m).Pairwise (· ≤ ·)
  | k, 0 => by simp
  | k, m + 1 => by
    rw [consecutiveTerms_succ, List.pairwise_cons]
    refine ⟨fun x hx => ?_, pairwise_consecutiveTerms ht (k + 1) m⟩
    obtain ⟨j, hj, rfl⟩ := exists_eq_of_mem_consecutiveTerms t hx
    exact ht ((Nat.le_succ k).trans hj)

lemma isAdmissibleList_consecutiveTerms {γ : C(I, X)} {t : ℕ → I} (h : ∀ j, ∃ i, SubpathMapsTo W γ (t j) (t (j + 1)) i) :
    ∀ (k m : ℕ), IsAdmissibleList W γ (consecutiveTerms t k m)
  | k, 0 => by simp
  | k, 1 => by simpa using h k
  | k, m + 2 => by
    rw [consecutiveTerms_succ, consecutiveTerms_succ, isAdmissibleList_cons_cons, ← consecutiveTerms_succ]
    exact ⟨h k, isAdmissibleList_consecutiveTerms h (k + 1) (m + 1)⟩

lemma isSubdivision_consecutiveTerms {γ : C(I, X)} {t : ℕ → I} (ht0 : t 0 = 0) (ht : Monotone t) {n : ℕ}
    (hn : t n = 1) (h : ∀ j, ∃ i, SubpathMapsTo W γ (t j) (t (j + 1)) i) :
    IsSubdivision W γ (consecutiveTerms t 0 n) where
  head_eq_zero := by rw [headOption_consecutiveTerms, ht0]
  getLast_eq_one := by rw [getLastOption_consecutiveTerms, Nat.zero_add, hn]
  sorted := pairwise_consecutiveTerms ht 0 n
  isAdmissibleList := isAdmissibleList_consecutiveTerms h 0 n

include hcov

lemma exists_isSubdivision (hWo : ∀ i, IsOpen (W i)) (γ : C(I, X)) :
    ∃ l, IsSubdivision W γ l := by
  obtain ⟨t, ht0, ht, ⟨n, hn⟩, hsub⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun i => γ ⁻¹' W i) (fun i => (hWo i).preimage γ.continuous)
    (fun x _ => mem_iUnion.mpr (exists_mem hcov (γ x)))
  refine ⟨consecutiveTerms t 0 n, isSubdivision_consecutiveTerms ht0 ht (hn n le_rfl) fun j => ?_⟩
  obtain ⟨i, hi⟩ := hsub j
  exact ⟨i, fun x hx => hi (by rwa [uIcc_of_le (ht (Nat.le_succ j))] at hx)⟩

def extend {a b : X} (γ : Path a b) : K :=
  if h : ∃ l, IsSubdivision W (γ : C(I, X)) l then L.subdivisionProduct γ h.choose else 1

lemma extend_eq_subdivisionProduct {a b : X} (γ : Path a b) {l : List I} (hl : IsSubdivision W γ l) :
    L.extend γ = L.subdivisionProduct γ l := by
  have h : ∃ l, IsSubdivision W (γ : C(I, X)) l := ⟨l, hl⟩
  rw [extend, dif_pos h]
  exact L.subdivisionProduct_eq_of_isSubdivision hcov γ h.choose_spec hl

lemma extend_eq_pathValue_of_forall_mem {a b : X} (γ : Path a b) {i : ι} (h : ∀ t, γ t ∈ W i) :
    L.extend γ = L.valueOnCover i γ := by
  have hsub : IsSubdivision W γ [0, 1] :=
    ⟨rfl, rfl, by simp, ⟨i, fun x _ => h x⟩, trivial⟩
  rw [L.extend_eq_subdivisionProduct hcov γ hsub, subdivisionProduct_cons_cons, subdivisionProduct_singleton, mul_one,
    L.subpathValue_eq (i := i) (fun x _ => h x), Path.subpath_zero_one]
  rfl

omit hcov

def rowPath (G : C(I × I, X)) (r₀ : I) : Path (G (r₀, 0)) (G (r₀, 1)) where
  toFun x := G (r₀, x)
  continuous_toFun := by fun_prop
  source' := rfl
  target' := rfl

@[simp] lemma rowPath_apply (G : C(I × I, X)) (r₀ x : I) : rowPath G r₀ x = G (r₀, x) := rfl

def columnPath (G : C(I × I, X)) (x r₀ r₁ : I) : Path (G (r₀, x)) (G (r₁, x)) :=
  (verticalSegment r₀ r₁ x).map G.continuous

lemma rowPath_subpath (G : C(I × I, X)) (r₀ s t : I) :
    (rowPath G r₀).subpath s t = (horizontalSegment r₀ s t).map G.continuous := rfl

def RectMapsTo (W : ι → Set X) (G : C(I × I, X)) (r₀ r₁ s t : I) (i : ι) : Prop :=
  ∀ p ∈ uIcc r₀ r₁ ×ˢ uIcc s t, G p ∈ W i

lemma subpathValue_mul_columnPath_eq_of_rectMapsTo {G : C(I × I, X)} {r₀ r₁ s t : I} {i : ι} (h : RectMapsTo W G r₀ r₁ s t i) :
    L.subpathValue (rowPath G r₀) s t * L.commonPathValue (columnPath G t r₀ r₁) =
      L.commonPathValue (columnPath G s r₀ r₁) * L.subpathValue (rowPath G r₁) s t := by
  have hb : ∀ x, (rowPath G r₀).subpath s t x ∈ W i :=
    fun x => h _ ⟨left_mem_uIcc, segmentPath_mem_uIcc s t x⟩
  have ht : ∀ x, (rowPath G r₁).subpath s t x ∈ W i :=
    fun x => h _ ⟨right_mem_uIcc, segmentPath_mem_uIcc s t x⟩
  have hl : ∀ x, columnPath G s r₀ r₁ x ∈ W i :=
    fun x => h _ ⟨segmentPath_mem_uIcc r₀ r₁ x, left_mem_uIcc⟩
  have hr : ∀ x, columnPath G t r₀ r₁ x ∈ W i :=
    fun x => h _ ⟨segmentPath_mem_uIcc r₀ r₁ x, right_mem_uIcc⟩
  rw [subpathValue, subpathValue, L.commonValue_eq_pathValue hb, L.commonValue_eq_pathValue ht, L.commonValue_eq_pathValue hl, L.commonValue_eq_pathValue hr]
  have e1 : L.valueOnCover i ((rowPath G r₀).subpath s t) * L.valueOnCover i (columnPath G t r₀ r₁) =
      L.valueOnCover i (((horizontalSegment r₀ s t).trans (verticalSegment r₀ r₁ t)).map G.continuous) := by
    rw [Path.map_trans]; exact (L.pathValue_trans i _ _ hb hr).symm
  have e2 : L.valueOnCover i (columnPath G s r₀ r₁) * L.valueOnCover i ((rowPath G r₁).subpath s t) =
      L.valueOnCover i (((verticalSegment r₀ r₁ s).trans (horizontalSegment r₁ s t)).map G.continuous) := by
    rw [Path.map_trans]; exact (L.pathValue_trans i _ _ hl ht).symm
  rw [e1, e2]
  let F := (lineHomotopySquare ((horizontalSegment r₀ s t).trans (verticalSegment r₀ r₁ t)) ((verticalSegment r₀ r₁ s).trans (horizontalSegment r₁ s t))).map G
  refine L.pathValue_eq_of_homotopy i F fun p => ?_
  rw [Path.Homotopy.map_apply_eq]
  refine h _ (lineHomotopySquare_mem_of_forall_mem _ _ (fun x => ?_) (fun x => ?_) p)
  · have hx : ((horizontalSegment r₀ s t).trans (verticalSegment r₀ r₁ t)) x ∈ range ((horizontalSegment r₀ s t).trans (verticalSegment r₀ r₁ t)) :=
      mem_range_self x
    rw [Path.trans_range] at hx
    rcases hx with ⟨y, hy⟩ | ⟨y, hy⟩ <;> rw [← hy]
    · rw [horizontalSegment_apply]; exact ⟨left_mem_uIcc, segmentPath_mem_uIcc s t y⟩
    · rw [verticalSegment_apply]; exact ⟨segmentPath_mem_uIcc r₀ r₁ y, right_mem_uIcc⟩
  · have hx : ((verticalSegment r₀ r₁ s).trans (horizontalSegment r₁ s t)) x ∈ range ((verticalSegment r₀ r₁ s).trans (horizontalSegment r₁ s t)) :=
      mem_range_self x
    rw [Path.trans_range] at hx
    rcases hx with ⟨y, hy⟩ | ⟨y, hy⟩ <;> rw [← hy]
    · rw [verticalSegment_apply]; exact ⟨segmentPath_mem_uIcc r₀ r₁ y, left_mem_uIcc⟩
    · rw [horizontalSegment_apply]; exact ⟨right_mem_uIcc, segmentPath_mem_uIcc s t y⟩

noncomputable def IsAdmissibleRectList (W : ι → Set X) (G : C(I × I, X)) (r₀ r₁ : I) : List I → Prop
  | [] => True
  | [_] => True
  | s :: t :: l => (∃ i, RectMapsTo W G r₀ r₁ s t i) ∧ IsAdmissibleRectList W G r₀ r₁ (t :: l)

lemma subdivisionProduct_rowPath_mul_columnPath {G : C(I × I, X)} {r₀ r₁ : I} :
    ∀ (l : List I) (s : I), IsAdmissibleRectList W G r₀ r₁ (s :: l) →
      L.subdivisionProduct (rowPath G r₀) (s :: l) * L.commonPathValue (columnPath G ((s :: l).getLast (List.cons_ne_nil _ _)) r₀ r₁) =
        L.commonPathValue (columnPath G s r₀ r₁) * L.subdivisionProduct (rowPath G r₁) (s :: l)
  | [], s, _ => by simp
  | t :: l, s, ⟨⟨i, hi⟩, h⟩ => by
    have ih := subdivisionProduct_rowPath_mul_columnPath l t h
    rw [List.getLast_cons (List.cons_ne_nil _ _), subdivisionProduct_cons_cons, subdivisionProduct_cons_cons, mul_assoc, ih,
      ← mul_assoc, L.subpathValue_mul_columnPath_eq_of_rectMapsTo hi, mul_assoc]

include hcov

lemma subdivisionProduct_rowPath_eq_of_homotopy {a b : X} {γ₀ γ₁ : Path a b} (F : γ₀.Homotopy γ₁) {r₀ r₁ : I} {l : List I}
    (h0 : l.head? = some 0) (h1 : l.getLast? = some 1)
    (h : IsAdmissibleRectList W (F : C(I × I, X)) r₀ r₁ l) :
    L.subdivisionProduct (rowPath F r₀) l = L.subdivisionProduct (rowPath F r₁) l := by
  cases l with
  | nil => rfl
  | cons s l =>
    have hs : s = 0 := by simpa using h0
    subst hs
    have hlast : (0 :: l).getLast (List.cons_ne_nil _ _) = 1 := by
      rw [List.getLast?_eq_getLast_of_ne_nil (List.cons_ne_nil _ _)] at h1; simpa using h1
    have := L.subdivisionProduct_rowPath_mul_columnPath l 0 h
    rw [hlast] at this
    have hc0 : L.commonPathValue (columnPath (F : C(I × I, X)) 0 r₀ r₁) = 1 := by
      rw [L.commonValue_congr (γ' := Path.refl a) (by ext x; simp [columnPath]), L.commonValue_refl a hcov]
    have hc1 : L.commonPathValue (columnPath (F : C(I × I, X)) 1 r₀ r₁) = 1 := by
      rw [L.commonValue_congr (γ' := Path.refl b) (by ext x; simp [columnPath]), L.commonValue_refl b hcov]
    rw [hc0, hc1, mul_one, one_mul] at this
    exact this

omit hcov in
lemma isAdmissibleRectList_consecutiveTerms {G : C(I × I, X)} {r₀ r₁ : I} {t : ℕ → I}
    (h : ∀ j, ∃ i, RectMapsTo W G r₀ r₁ (t j) (t (j + 1)) i) :
    ∀ (k m : ℕ), IsAdmissibleRectList W G r₀ r₁ (consecutiveTerms t k m)
  | k, 0 => by simp [IsAdmissibleRectList]
  | k, 1 => by simpa [IsAdmissibleRectList] using h k
  | k, m + 2 => by
    rw [consecutiveTerms_succ, consecutiveTerms_succ, IsAdmissibleRectList, ← consecutiveTerms_succ]
    exact ⟨h k, isAdmissibleRectList_consecutiveTerms h (k + 1) (m + 1)⟩

lemma extend_eq_of_homotopy (hWo : ∀ i, IsOpen (W i)) {a b : X} {γ₀ γ₁ : Path a b}
    (F : γ₀.Homotopy γ₁) : L.extend γ₀ = L.extend γ₁ := by
  obtain ⟨t, ht0, ht, ⟨N, hN⟩, hsub⟩ := exists_monotone_Icc_subset_open_cover_unitInterval_prod_self
    (c := fun i => (F : C(I × I, X)) ⁻¹' W i) (fun i => (hWo i).preimage (F : C(I × I, X)).continuous)
    (fun p _ => mem_iUnion.mpr (exists_mem hcov (F p)))
  have hrect : ∀ n m, ∃ i, RectMapsTo W (F : C(I × I, X)) (t n) (t (n + 1)) (t m) (t (m + 1)) i := by
    intro n m
    obtain ⟨i, hi⟩ := hsub n m
    refine ⟨i, fun p hp => hi ?_⟩
    rwa [uIcc_of_le (ht (Nat.le_succ n)), uIcc_of_le (ht (Nat.le_succ m))] at hp
  let l := consecutiveTerms t 0 N
  have hrow : ∀ n, IsSubdivision W (rowPath (F : C(I × I, X)) (t n) : C(I, X)) l := fun n =>
    isSubdivision_consecutiveTerms ht0 ht (hN N le_rfl) fun m => by
      obtain ⟨i, hi⟩ := hrect n m
      exact ⟨i, fun x hx => hi _ ⟨left_mem_uIcc, hx⟩⟩
  have hclimb : ∀ n, L.subdivisionProduct (rowPath (F : C(I × I, X)) (t 0)) l =
      L.subdivisionProduct (rowPath (F : C(I × I, X)) (t n)) l := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [ih]
      exact L.subdivisionProduct_rowPath_eq_of_homotopy hcov F (hrow n).head_eq_zero (hrow n).getLast_eq_one (isAdmissibleRectList_consecutiveTerms (hrect n ·) 0 N)
  have h0 : ((rowPath (F : C(I × I, X)) (t 0)) : C(I, X)) = γ₀ := by
    ext x
    show F (t 0, x) = γ₀ x
    rw [ht0]; exact F.apply_zero x
  have h1 : ((rowPath (F : C(I × I, X)) (t N)) : C(I, X)) = γ₁ := by
    ext x
    show F (t N, x) = γ₁ x
    rw [hN N le_rfl]; exact F.apply_one x
  rw [L.extend_eq_subdivisionProduct hcov γ₀ (h0 ▸ hrow 0), L.extend_eq_subdivisionProduct hcov γ₁ (h1 ▸ hrow N),
    ← L.subdivisionProduct_congr h0, ← L.subdivisionProduct_congr h1]
  exact hclimb N

omit hcov

def divTwo (x : I) : I := ⟨x / 2, by constructor <;> linarith [x.2.1, x.2.2]⟩
def addOneDivTwo (x : I) : I := ⟨(x + 1) / 2, by constructor <;> linarith [x.2.1, x.2.2]⟩
def half : I := ⟨1 / 2, by constructor <;> norm_num⟩

@[simp] lemma coe_divTwo (x : I) : (divTwo x : ℝ) = x / 2 := rfl
@[simp] lemma coe_addOneDivTwo (x : I) : (addOneDivTwo x : ℝ) = (x + 1) / 2 := rfl
@[simp] lemma coe_half : (half : ℝ) = 1 / 2 := rfl
lemma divTwo_zero : divTwo 0 = 0 := Subtype.ext (by simp)
lemma divTwo_one : divTwo 1 = half := Subtype.ext (by simp)
lemma addOneDivTwo_zero : addOneDivTwo 0 = half := Subtype.ext (by norm_num)
lemma addOneDivTwo_one : addOneDivTwo 1 = 1 := Subtype.ext (by norm_num)
lemma divTwo_mono {x y : I} (h : x ≤ y) : divTwo x ≤ divTwo y := by
  change (x : ℝ) / 2 ≤ y / 2; have : (x : ℝ) ≤ y := h; linarith
lemma addOneDivTwo_mono {x y : I} (h : x ≤ y) : addOneDivTwo x ≤ addOneDivTwo y := by
  change ((x : ℝ) + 1) / 2 ≤ (y + 1) / 2; have : (x : ℝ) ≤ y := h; linarith
lemma divTwo_le_addOneDivTwo (x y : I) : divTwo x ≤ addOneDivTwo y := by
  change (x : ℝ) / 2 ≤ (y + 1) / 2; linarith [x.2.2, y.2.1]

lemma trans_apply_divTwo {a b c : X} (γ : Path a b) (γ' : Path b c) (x : I) :
    (γ.trans γ') (divTwo x) = γ x := by
  rw [Path.trans_apply, dif_pos (by simp; linarith [x.2.2])]
  congr 1; ext; simp; ring

lemma trans_apply_addOneDivTwo {a b c : X} (γ : Path a b) (γ' : Path b c) (x : I) :
    (γ.trans γ') (addOneDivTwo x) = γ' x := by
  rw [Path.trans_apply]
  split
  · next h =>
    have hx : (x : ℝ) = 0 := by simp at h; linarith [x.2.1]
    have hx' : x = 0 := Subtype.ext hx
    subst hx'
    rw [γ'.source]
    convert γ.target using 2
    ext; simp
  · congr 1; ext; simp; ring

lemma convexComb_divTwo (s t x : I) :
    Set.Icc.convexComb (divTwo s) (divTwo t) x = divTwo (Set.Icc.convexComb s t x) := by
  ext; simp [Set.Icc.coe_convexComb]; ring

lemma convexComb_addOneDivTwo (s t x : I) :
    Set.Icc.convexComb (addOneDivTwo s) (addOneDivTwo t) x = addOneDivTwo (Set.Icc.convexComb s t x) := by
  ext; simp [Set.Icc.coe_convexComb]; ring

lemma trans_subpath_divTwo {a b c : X} (γ : Path a b) (γ' : Path b c) (s t : I) :
    (((γ.trans γ').subpath (divTwo s) (divTwo t) : Path _ _) : C(I, X)) = γ.subpath s t := by
  ext x
  show (γ.trans γ') (Set.Icc.convexComb (divTwo s) (divTwo t) x) = γ (Set.Icc.convexComb s t x)
  rw [convexComb_divTwo, trans_apply_divTwo]

lemma trans_subpath_addOneDivTwo {a b c : X} (γ : Path a b) (γ' : Path b c) (s t : I) :
    (((γ.trans γ').subpath (addOneDivTwo s) (addOneDivTwo t) : Path _ _) : C(I, X)) = γ'.subpath s t := by
  ext x
  show (γ.trans γ') (Set.Icc.convexComb (addOneDivTwo s) (addOneDivTwo t) x) = γ' (Set.Icc.convexComb s t x)
  rw [convexComb_addOneDivTwo, trans_apply_addOneDivTwo]

lemma exists_eq_divTwo_of_mem_uIcc {s t x : I} (hx : x ∈ uIcc (divTwo s) (divTwo t)) :
    ∃ y ∈ uIcc s t, x = divTwo y := by
  rw [mem_uIcc] at hx
  have hs : ((divTwo s : I) : ℝ) = s / 2 := rfl
  have ht : ((divTwo t : I) : ℝ) = t / 2 := rfl
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  · have h1' := Subtype.coe_le_coe.mpr h1
    have h2' := Subtype.coe_le_coe.mpr h2
    rw [hs] at *; rw [ht] at *
    refine ⟨⟨2 * x, by constructor <;> nlinarith [x.2.1, s.2.1, t.2.1, s.2.2, t.2.2]⟩, ?_,
      Subtype.ext (by simp)⟩
    rw [mem_uIcc]
    first
    | exact Or.inl ⟨Subtype.coe_le_coe.mp (by simp; linarith), Subtype.coe_le_coe.mp (by simp; linarith)⟩
    | exact Or.inr ⟨Subtype.coe_le_coe.mp (by simp; linarith), Subtype.coe_le_coe.mp (by simp; linarith)⟩

lemma exists_eq_addOneDivTwo_of_mem_uIcc {s t x : I} (hx : x ∈ uIcc (addOneDivTwo s) (addOneDivTwo t)) :
    ∃ y ∈ uIcc s t, x = addOneDivTwo y := by
  rw [mem_uIcc] at hx
  have hs : ((addOneDivTwo s : I) : ℝ) = (s + 1) / 2 := rfl
  have ht : ((addOneDivTwo t : I) : ℝ) = (t + 1) / 2 := rfl
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  · have h1' := Subtype.coe_le_coe.mpr h1
    have h2' := Subtype.coe_le_coe.mpr h2
    rw [hs] at *; rw [ht] at *
    refine ⟨⟨2 * x - 1, by constructor <;> nlinarith [x.2.2, s.2.1, t.2.1, s.2.2, t.2.2]⟩, ?_,
      Subtype.ext (by simp)⟩
    rw [mem_uIcc]
    first
    | exact Or.inl ⟨Subtype.coe_le_coe.mp (by simp; linarith), Subtype.coe_le_coe.mp (by simp; linarith)⟩
    | exact Or.inr ⟨Subtype.coe_le_coe.mp (by simp; linarith), Subtype.coe_le_coe.mp (by simp; linarith)⟩

lemma SubpathMapsTo.trans_divTwo {a b c : X} {γ : Path a b} {γ' : Path b c} {s t : I} {i : ι}
    (h : SubpathMapsTo W γ s t i) : SubpathMapsTo W (γ.trans γ') (divTwo s) (divTwo t) i := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := exists_eq_divTwo_of_mem_uIcc hx
  simpa [trans_apply_divTwo] using h y hy

lemma SubpathMapsTo.trans_addOneDivTwo {a b c : X} {γ : Path a b} {γ' : Path b c} {s t : I} {i : ι}
    (h : SubpathMapsTo W γ' s t i) : SubpathMapsTo W (γ.trans γ') (addOneDivTwo s) (addOneDivTwo t) i := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := exists_eq_addOneDivTwo_of_mem_uIcc hx
  simpa [trans_apply_addOneDivTwo] using h y hy

lemma isAdmissibleList_map_divTwo {a b c : X} {γ : Path a b} {γ' : Path b c} :
    ∀ {l : List I}, IsAdmissibleList W γ l → IsAdmissibleList W (γ.trans γ') (l.map divTwo)
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: _ :: _, ⟨⟨i, hi⟩, h⟩ => ⟨⟨i, hi.trans_divTwo⟩, isAdmissibleList_map_divTwo h⟩

lemma isAdmissibleList_map_addOneDivTwo {a b c : X} {γ : Path a b} {γ' : Path b c} :
    ∀ {l : List I}, IsAdmissibleList W γ' l → IsAdmissibleList W (γ.trans γ') (l.map addOneDivTwo)
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: _ :: _, ⟨⟨i, hi⟩, h⟩ => ⟨⟨i, hi.trans_addOneDivTwo⟩, isAdmissibleList_map_addOneDivTwo h⟩

lemma subdivisionProduct_map_divTwo {a b c : X} (γ : Path a b) (γ' : Path b c) :
    ∀ l : List I, L.subdivisionProduct (γ.trans γ') (l.map divTwo) = L.subdivisionProduct γ l
  | [] => rfl
  | [_] => rfl
  | s :: t :: l => by
    rw [List.map_cons, List.map_cons, subdivisionProduct_cons_cons, subdivisionProduct_cons_cons, ← List.map_cons,
      subdivisionProduct_map_divTwo γ γ' (t :: l), subpathValue, subpathValue, L.commonValue_congr (trans_subpath_divTwo γ γ' s t)]

lemma subdivisionProduct_map_addOneDivTwo {a b c : X} (γ : Path a b) (γ' : Path b c) :
    ∀ l : List I, L.subdivisionProduct (γ.trans γ') (l.map addOneDivTwo) = L.subdivisionProduct γ' l
  | [] => rfl
  | [_] => rfl
  | s :: t :: l => by
    rw [List.map_cons, List.map_cons, subdivisionProduct_cons_cons, subdivisionProduct_cons_cons, ← List.map_cons,
      subdivisionProduct_map_addOneDivTwo γ γ' (t :: l), subpathValue, subpathValue, L.commonValue_congr (trans_subpath_addOneDivTwo γ γ' s t)]

lemma isAdmissibleList_append {γ : C(I, X)} {q : I} {B : List I} (hB : IsAdmissibleList W γ (q :: B)) :
    ∀ (A : List I) (s p : I), IsAdmissibleList W γ (s :: A) → (s :: A).getLast? = some p →
      (∃ i, SubpathMapsTo W γ p q i) → IsAdmissibleList W γ (s :: A ++ q :: B)
  | [], s, p, _, hp, hg => by
    simp only [List.getLast?_singleton, Option.some_inj] at hp
    subst hp; simpa using ⟨hg, hB⟩
  | t :: A, s, p, ⟨hst, h⟩, hp, hg => by
    rw [List.cons_append, List.cons_append, isAdmissibleList_cons_cons, ← List.cons_append]
    refine ⟨hst, isAdmissibleList_append hB A t p h ?_ hg⟩
    rwa [List.getLast?_cons_cons] at hp

lemma subdivisionProduct_append {a b : X} (γ : Path a b) (q : I) (B : List I) :
    ∀ (A : List I) (s p : I), (s :: A).getLast? = some p → L.subdivisionProduct γ (s :: A ++ q :: B) =
      L.subdivisionProduct γ (s :: A) * L.subpathValue γ p q * L.subdivisionProduct γ (q :: B)
  | [], s, p, hp => by
    simp only [List.getLast?_singleton, Option.some_inj] at hp
    subst hp; simp
  | t :: A, s, p, hp => by
    rw [List.getLast?_cons_cons] at hp
    rw [List.cons_append, List.cons_append, subdivisionProduct_cons_cons, ← List.cons_append,
      subdivisionProduct_append γ q B A t p hp, subdivisionProduct_cons_cons, mul_assoc, mul_assoc, mul_assoc]

include hcov

lemma extend_trans (hWo : ∀ i, IsOpen (W i)) {a b c : X} (γ : Path a b) (γ' : Path b c) :
    L.extend (γ.trans γ') = L.extend γ * L.extend γ' := by
  obtain ⟨l, hl⟩ := exists_isSubdivision hcov hWo (γ : C(I, X))
  obtain ⟨l', hl'⟩ := exists_isSubdivision hcov hWo (γ' : C(I, X))
  obtain ⟨l₀, rfl⟩ := hl.exists_eq_zero_cons
  obtain ⟨l₀', rfl⟩ := hl'.exists_eq_zero_cons
  have hlast : ((0 :: l₀).map divTwo).getLast? = some half := by
    rw [List.getLast?_map, hl.getLast_eq_one, Option.map_some, divTwo_one]
  have hsub : IsSubdivision W ((γ.trans γ') : C(I, X))
      ((0 :: l₀).map divTwo ++ (0 :: l₀').map addOneDivTwo) := by
    refine ⟨by simp [divTwo_zero], ?_, ?_, ?_⟩
    · rw [List.getLast?_append, List.getLast?_map, hl'.getLast_eq_one]; simp [addOneDivTwo_one]
    · rw [List.pairwise_append]
      refine ⟨List.pairwise_map.mpr (hl.sorted.imp divTwo_mono),
        List.pairwise_map.mpr (hl'.sorted.imp addOneDivTwo_mono), ?_⟩
      intro x hx y hy
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp hx
      obtain ⟨y, -, rfl⟩ := List.mem_map.mp hy
      exact divTwo_le_addOneDivTwo x y
    · rw [List.map_cons, List.map_cons]
      refine isAdmissibleList_append (by rw [← List.map_cons]; exact isAdmissibleList_map_addOneDivTwo hl'.isAdmissibleList) _ _ half
        (by rw [← List.map_cons]; exact isAdmissibleList_map_divTwo hl.isAdmissibleList) (by rw [← List.map_cons]; exact hlast) ?_
      rw [addOneDivTwo_zero]
      exact exists_subpathMapsTo_self hcov _ _
  rw [L.extend_eq_subdivisionProduct hcov _ hsub, L.extend_eq_subdivisionProduct hcov _ hl, L.extend_eq_subdivisionProduct hcov _ hl', List.map_cons,
    List.map_cons, L.subdivisionProduct_append _ _ _ _ _ half (by rw [← List.map_cons]; exact hlast),
    ← List.map_cons, ← List.map_cons, L.subdivisionProduct_map_divTwo, L.subdivisionProduct_map_addOneDivTwo, addOneDivTwo_zero,
    L.subpathValue_self _ _ hcov, mul_one]

theorem extend_spec (hWo : ∀ i, IsOpen (W i)) :
    (∀ {a b : X} {γ₀ γ₁ : Path a b}, γ₀.Homotopic γ₁ → L.extend γ₀ = L.extend γ₁) ∧
    (∀ {a b c : X} (γ : Path a b) (γ' : Path b c),
      L.extend (γ.trans γ') = L.extend γ * L.extend γ') ∧
    (∀ (i : ι) {a b : X} (γ : Path a b), (∀ t, γ t ∈ W i) → L.extend γ = L.valueOnCover i γ) :=
  ⟨fun ⟨F⟩ => L.extend_eq_of_homotopy hcov hWo F, fun γ γ' => L.extend_trans hcov hWo γ γ',
    fun _ _ _ γ h => L.extend_eq_pathValue_of_forall_mem hcov γ h⟩

theorem extend_unique (hWo : ∀ i, IsOpen (W i)) (P : ∀ {a b : X}, Path a b → K)
    (hP₁ : ∀ {a b : X} {γ₀ γ₁ : Path a b}, γ₀.Homotopic γ₁ → P γ₀ = P γ₁)
    (hP₂ : ∀ {a b c : X} (γ : Path a b) (γ' : Path b c), P (γ.trans γ') = P γ * P γ')
    (hP₃ : ∀ (i : ι) {a b : X} (γ : Path a b), (∀ t, γ t ∈ W i) → P γ = L.valueOnCover i γ)
    {a b : X} (γ : Path a b) : P γ = L.extend γ := by
  obtain ⟨l, hl⟩ := exists_isSubdivision hcov hWo (γ : C(I, X))
  have hcast : ∀ {a₁ b₁ a₂ b₂ : X} (δ : Path a₁ b₁) (ha : a₂ = a₁) (hb : b₂ = b₁),
      P (δ.cast ha hb) = P δ := by
    intro _ _ _ _ δ ha hb; subst ha; subst hb; rfl
  have hpiece : ∀ {s t : I} {i : ι}, SubpathMapsTo W γ s t i → P (γ.subpath s t) = L.subpathValue γ s t :=
    fun h => by rw [L.subpathValue_eq h, hP₃ _ _ h.subpath_mem]
  suffices h : ∀ (m : List I) (s : I), IsAdmissibleList W γ (s :: m) →
      ∀ u, (s :: m).getLast? = some u → P (γ.subpath s u) = L.subdivisionProduct γ (s :: m) by
    obtain ⟨l₀, rfl⟩ := hl.exists_eq_zero_cons
    have := h l₀ 0 hl.isAdmissibleList 1 hl.getLast_eq_one
    rw [Path.subpath_zero_one, hcast] at this
    rw [L.extend_eq_subdivisionProduct hcov γ hl, ← this]
  intro m
  induction m with
  | nil =>
    intro s _ u hu
    simp only [List.getLast?_singleton, Option.some_inj] at hu
    subst hu
    obtain ⟨i, hi⟩ := exists_subpathMapsTo_self hcov (γ : C(I, X)) s
    rw [subdivisionProduct_singleton, hP₃ i _ hi.subpath_mem, Path.subpath_self,
      L.pathValue_refl i (a := γ s) (by simpa using hi s left_mem_uIcc)]
  | cons t m ih =>
    intro s hadm u hu
    rw [List.getLast?_cons_cons] at hu
    obtain ⟨⟨i, hi⟩, hadm'⟩ := hadm
    rw [subdivisionProduct_cons_cons, ← ih t hadm' u hu, ← hpiece hi, ← hP₂]
    exact hP₁ ⟨(Path.Homotopy.subpathTransSubpath γ s t u).symm⟩

end CompatiblePathFunctions

end ClassicalDifferentialTopology.ClassicalTopology.FundamentalGroupOfUnion
