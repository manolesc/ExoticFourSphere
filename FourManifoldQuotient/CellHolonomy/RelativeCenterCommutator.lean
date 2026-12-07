import FourManifoldQuotient.CellHolonomy.InverseConjugation
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.FreeGroup.Basic

open Subgroup
open scoped commutatorElement

namespace FaceGroupPresentation
variable {G : Type*} [Group G]

theorem commutator_le_of_commutator_mem_of_closure {S : Set G} {A E : Subgroup G} (hS : A ≤ closure S) (hSA : closure S ≤ A)
    (hn : ∀ g ∈ A, ∀ e ∈ E, g * e * g⁻¹ ∈ E) (hc : ∀ x ∈ S, ∀ y ∈ S, ⁅x, y⁆ ∈ E) : ⁅A, A⁆ ≤ E := by
  have h1 : ∀ x ∈ S, ∀ y ∈ closure S, ⁅x, y⁆ ∈ E := by
    intro x hx y hy
    induction hy using closure_induction with
    | mem y hy => exact hc x hx y hy
    | one => simp
    | mul y z hy _ ihy ihz =>
      have : ⁅x, y * z⁆ = ⁅x, y⁆ * (y * ⁅x, z⁆ * y⁻¹) := by simp only [commutatorElement_def]; group
      rw [this]; exact E.mul_mem ihy (hn y (hSA hy) _ ihz)
    | inv y hy ihy =>
      have : ⁅x, y⁻¹⁆ = y⁻¹ * ⁅x, y⁆⁻¹ * y⁻¹⁻¹ := by simp only [commutatorElement_def]; group
      rw [this]; exact hn _ (A.inv_mem (hSA hy)) _ (E.inv_mem ihy)
  rw [commutator_le]
  intro x hx y hy
  have hx' := hS hx
  have hy' := hS hy
  clear hx
  induction hx' using closure_induction with
  | mem x hx => exact h1 x hx y hy'
  | one => simp
  | mul x z hx _ ihx ihz =>
    have : ⁅x * z, y⁆ = (x * ⁅z, y⁆ * x⁻¹) * ⁅x, y⁆ := by simp only [commutatorElement_def]; group
    rw [this]; exact E.mul_mem (hn x (hSA hx) _ ihz) ihx
  | inv x hx ihx =>
    have : ⁅x⁻¹, y⁆ = x⁻¹ * ⁅x, y⁆⁻¹ * x⁻¹⁻¹ := by simp only [commutatorElement_def]; group
    rw [this]; exact hn _ (A.inv_mem (hSA hx)) _ (E.inv_mem ihx)

theorem commutator_le_self (J : Subgroup G) : ⁅J, J⁆ ≤ J := by
  rw [commutator_le]; intro x hx y hy
  rw [commutatorElement_def]
  exact J.mul_mem (J.mul_mem (J.mul_mem hx hy) (J.inv_mem hx)) (J.inv_mem hy)

theorem commutator_eq_of_le_closure_union_singleton {A J : Subgroup G} {n k : G} (hJ : J ≤ A) (hn : n ∈ A)
    (hA : A ≤ closure ((J : Set G) ∪ {n})) (hk : k ∈ ⁅J, J⁆) (hnk : ∀ y ∈ A, ⁅n, y⁆ ∈ zpowers k) :
    ⁅A, A⁆ = ⁅J, J⁆ := by
  have hz : zpowers k ≤ ⁅J, J⁆ := by rw [zpowers_le]; exact hk
  have hSA : closure ((J : Set G) ∪ {n}) ≤ A := by
    rw [closure_le]; rintro y (h | h)
    · exact hJ h
    · rw [Set.mem_singleton_iff.1 h]; exact hn
  apply le_antisymm _ (commutator_mono hJ hJ)
  have norm : ∀ g ∈ closure ((J : Set G) ∪ {n}), (∀ e ∈ ⁅J, J⁆, g * e * g⁻¹ ∈ ⁅J, J⁆) ∧ (∀ e ∈ ⁅J, J⁆, g⁻¹ * e * g ∈ ⁅J, J⁆) := by
    intro g hg
    induction hg using closure_induction with
    | mem g hg =>
      have key : ∀ e ∈ ⁅J, J⁆, ⁅g, e⁆ ∈ ⁅J, J⁆ ∧ ⁅g⁻¹, e⁆ ∈ ⁅J, J⁆ := by
        intro e he
        rcases hg with h | h
        · exact ⟨commutator_mem_commutator h (commutator_le_self J he), commutator_mem_commutator (J.inv_mem h) (commutator_le_self J he)⟩
        · rw [Set.mem_singleton_iff.1 h]
          have heA := hJ (commutator_le_self J he)
          refine ⟨hz (hnk e heA), ?_⟩
          have : ⁅n⁻¹, e⁆ = ⁅n, n⁻¹ * e * n⁆⁻¹ := by simp only [commutatorElement_def]; group
          rw [this]
          exact inv_mem (hz (hnk _ (A.mul_mem (A.mul_mem (A.inv_mem hn) heA) hn)))
      constructor
      · intro e he
        have : g * e * g⁻¹ = ⁅g, e⁆ * e := by simp only [commutatorElement_def]; group
        rw [this]; exact mul_mem (key e he).1 he
      · intro e he
        have : g⁻¹ * e * g = ⁅g⁻¹, e⁆ * e := by simp only [commutatorElement_def]; group
        rw [this]; exact mul_mem (key e he).2 he
    | one => simp
    | mul x y _ _ ihx ihy =>
      constructor
      · intro e he
        have : x * y * e * (x * y)⁻¹ = x * (y * e * y⁻¹) * x⁻¹ := by group
        rw [this]; exact ihx.1 _ (ihy.1 e he)
      · intro e he
        have : (x * y)⁻¹ * e * (x * y) = y⁻¹ * (x⁻¹ * e * x) * y := by group
        rw [this]; exact ihy.2 _ (ihx.2 e he)
    | inv x _ ihx =>
      constructor
      · intro e he; rw [inv_inv]; exact ihx.2 e he
      · intro e he; rw [inv_inv]; exact ihx.1 e he
  refine commutator_le_of_commutator_mem_of_closure hA hSA (fun g hg e he => (norm g (hA hg)).1 e he) ?_
  rintro x (hx | hx) y (hy | hy)
  · exact commutator_mem_commutator hx hy
  · rw [Set.mem_singleton_iff.1 hy, ← commutatorElement_inv]; exact inv_mem (hz (hnk x (hJ hx)))
  · rw [Set.mem_singleton_iff.1 hx]; exact hz (hnk y (hJ hy))
  · rw [Set.mem_singleton_iff.1 hx, Set.mem_singleton_iff.1 hy]; simp

theorem conj_mem_commutator_of_conj_mem {J K : Subgroup G} {g : G} (h : ∀ y ∈ J, g⁻¹ * y * g ∈ K) :
    ∀ e ∈ ⁅J, J⁆, g⁻¹ * e * g ∈ ⁅K, K⁆ := by
  intro e he
  have hm : map (MulAut.conj g⁻¹).toMonoidHom J ≤ K := by
    rintro _ ⟨y, hy, rfl⟩
    simpa using h y hy
  have : (MulAut.conj g⁻¹).toMonoidHom e ∈ map (MulAut.conj g⁻¹).toMonoidHom ⁅J, J⁆ := mem_map_of_mem _ he
  rw [map_commutator] at this
  simpa using commutator_mono hm hm this

theorem mem_normalizer_of_commutator_eq {D J K : Subgroup G} {g : G} (hJ : D = ⁅J, J⁆) (hK : D = ⁅K, K⁆)
    (h : ∀ y, y ∈ J ↔ g⁻¹ * y * g ∈ K) : g ∈ normalizer (D : Set G) := by
  rw [mem_normalizer_iff]
  intro e
  constructor
  · intro he
    have := conj_mem_commutator_of_conj_mem (J := K) (K := J) (g := g⁻¹) (fun y hy => (h _).2 (by simpa [mul_assoc] using hy)) e (hK ▸ he)
    rw [hJ]; simpa using this
  · intro he
    have := conj_mem_commutator_of_conj_mem (J := J) (K := K) (g := g) (fun y hy => (h _).1 hy) _ (hJ ▸ he)
    rw [hK]; simpa [mul_assoc] using this

def centerOfSubgroup (A : Subgroup G) : Subgroup G where
  carrier := {g | g ∈ A ∧ ∀ y ∈ A, Commute g y}
  one_mem' := ⟨A.one_mem, fun y _ => Commute.one_left y⟩
  mul_mem' := fun ha hb => ⟨A.mul_mem ha.1 hb.1, fun y hy => (ha.2 y hy).mul_left (hb.2 y hy)⟩
  inv_mem' := fun ha => ⟨A.inv_mem ha.1, fun y hy => (ha.2 y hy).inv_left⟩

theorem conj_eq_self_of_mem_centerOfSubgroup {A : Subgroup G} {g e : G} (hg : g ∈ A) (he : e ∈ centerOfSubgroup A) : g * e * g⁻¹ = e := by
  rw [← (he.2 g hg).eq]; group

def secondCenterOfSubgroup (A : Subgroup G) : Subgroup G where
  carrier := {g | g ∈ A ∧ ∀ y ∈ A, ⁅g, y⁆ ∈ centerOfSubgroup A}
  one_mem' := ⟨A.one_mem, fun y _ => by simp⟩
  mul_mem' := by
    intro a b ha hb
    refine ⟨A.mul_mem ha.1 hb.1, fun y hy => ?_⟩
    have : ⁅a * b, y⁆ = (a * ⁅b, y⁆ * a⁻¹) * ⁅a, y⁆ := by simp only [commutatorElement_def]; group
    rw [this, conj_eq_self_of_mem_centerOfSubgroup ha.1 (hb.2 y hy)]; exact mul_mem (hb.2 y hy) (ha.2 y hy)
  inv_mem' := by
    intro a ha
    refine ⟨A.inv_mem ha.1, fun y hy => ?_⟩
    have : ⁅a⁻¹, y⁆ = a⁻¹ * ⁅a, y⁆⁻¹ * a⁻¹⁻¹ := by simp only [commutatorElement_def]; group
    rw [this, conj_eq_self_of_mem_centerOfSubgroup (A.inv_mem ha.1) (inv_mem (ha.2 y hy))]; exact inv_mem (ha.2 y hy)

theorem centerOfSubgroup_le_secondCenterOfSubgroup (A : Subgroup G) : centerOfSubgroup A ≤ secondCenterOfSubgroup A := by
  intro g hg
  refine ⟨hg.1, fun y hy => ?_⟩
  rw [(commutatorElement_eq_one_iff_commute).2 (hg.2 y hy)]; exact one_mem _

theorem conj_mem_secondCenterOfSubgroup {A : Subgroup G} {g e : G} (hg : g ∈ A) (he : e ∈ secondCenterOfSubgroup A) : g * e * g⁻¹ ∈ secondCenterOfSubgroup A := by
  have : g * e * g⁻¹ = ⁅e, g⁆⁻¹ * e := by simp only [commutatorElement_def]; group
  rw [this]; exact mul_mem (inv_mem (centerOfSubgroup_le_secondCenterOfSubgroup A (he.2 g hg))) he

theorem mem_centerOfSubgroup_of_commute_generators {S : Set G} {A : Subgroup G} (hS : A ≤ closure S) {e : G} (he : e ∈ A)
    (h : ∀ y ∈ S, Commute e y) : e ∈ centerOfSubgroup A :=
  ⟨he, fun _ hy => (commute_of_mem_closure (hS hy) (fun z hz => (h z hz).symm)).symm⟩

theorem mem_secondCenterOfSubgroup_of_commutator_generators {S : Set G} {A : Subgroup G} (hS : A ≤ closure S) (hSA : closure S ≤ A) {e : G} (he : e ∈ A)
    (h : ∀ y ∈ S, ⁅e, y⁆ ∈ centerOfSubgroup A) : e ∈ secondCenterOfSubgroup A := by
  refine ⟨he, fun y hy => ?_⟩
  have hy' := hS hy
  clear hy
  induction hy' using closure_induction with
  | mem y hy => exact h y hy
  | one => simp
  | mul y z hy _ ihy ihz =>
    have : ⁅e, y * z⁆ = ⁅e, y⁆ * (y * ⁅e, z⁆ * y⁻¹) := by simp only [commutatorElement_def]; group
    rw [this, conj_eq_self_of_mem_centerOfSubgroup (hSA hy) ihz]; exact mul_mem ihy ihz
  | inv y hy ihy =>
    have : ⁅e, y⁻¹⁆ = y⁻¹ * ⁅e, y⁆⁻¹ * y⁻¹⁻¹ := by simp only [commutatorElement_def]; group
    rw [this, conj_eq_self_of_mem_centerOfSubgroup (A.inv_mem (hSA hy)) (inv_mem ihy)]; exact inv_mem ihy

theorem commutator_mem_zpowers_of_generators {S : Set G} {A : Subgroup G} (hS : A ≤ closure S) (hSA : closure S ≤ A) {n k : G} (hk : k ∈ centerOfSubgroup A)
    (h : ∀ y ∈ S, ⁅n, y⁆ ∈ zpowers k) : ∀ y ∈ A, ⁅n, y⁆ ∈ zpowers k := by
  have hz : zpowers k ≤ centerOfSubgroup A := by rw [zpowers_le]; exact hk
  intro y hy
  have hy' := hS hy
  clear hy
  induction hy' using closure_induction with
  | mem y hy => exact h y hy
  | one => simp
  | mul y z hy _ ihy ihz =>
    have : ⁅n, y * z⁆ = ⁅n, y⁆ * (y * ⁅n, z⁆ * y⁻¹) := by simp only [commutatorElement_def]; group
    rw [this, conj_eq_self_of_mem_centerOfSubgroup (hSA hy) (hz ihz)]; exact mul_mem ihy ihz
  | inv y hy ihy =>
    have : ⁅n, y⁻¹⁆ = y⁻¹ * ⁅n, y⁆⁻¹ * y⁻¹⁻¹ := by simp only [commutatorElement_def]; group
    rw [this, conj_eq_self_of_mem_centerOfSubgroup (A.inv_mem (hSA hy)) (inv_mem (hz ihy))]; exact inv_mem ihy

theorem mem_secondCenterOfSubgroup_of_le_closure_insert {A J : Subgroup G} {n e : G} (hJ : J ≤ A) (hn : n ∈ secondCenterOfSubgroup A)
    (hA : A ≤ closure ((J : Set G) ∪ {n})) (he : e ∈ A)
    (h : ∀ y ∈ J, ∀ y' ∈ J, Commute ⁅e, y⁆ y') : e ∈ secondCenterOfSubgroup A := by
  have hSA : closure ((J : Set G) ∪ {n}) ≤ A := by
    rw [closure_le]; rintro y (h | h)
    · exact hJ h
    · rw [Set.mem_singleton_iff.1 h]; exact hn.1
  have cn : ∀ y ∈ A, ∀ y' ∈ A, Commute ⁅y, y'⁆ n := by
    intro y hy y' hy'
    have e1 : n * y * n⁻¹ = ⁅n, y⁆ * y := by simp only [commutatorElement_def]; group
    have e2 : n * y' * n⁻¹ = ⁅n, y'⁆ * y' := by simp only [commutatorElement_def]; group
    obtain ⟨c1, hc1⟩ : ∃ c1, ⁅n, y⁆ = c1 := ⟨_, rfl⟩
    obtain ⟨c2, hc2⟩ : ∃ c2, ⁅n, y'⁆ = c2 := ⟨_, rfl⟩
    have z1 := hn.2 y hy
    have z2 := hn.2 y' hy'
    rw [hc1] at z1 e1; rw [hc2] at z2 e2
    have a1 := z1.2 y hy; have a2 := z1.2 y' hy'; have a3 := z2.2 y hy; have a4 := z2.2 y' hy'; have a5 := z1.2 c2 z2.1
    have e3 : n * ⁅y, y'⁆ * n⁻¹ = (n * y * n⁻¹) * (n * y' * n⁻¹) * (n * y * n⁻¹)⁻¹ * (n * y' * n⁻¹)⁻¹ := by
      simp only [commutatorElement_def]; group
    have e4 : n * ⁅y, y'⁆ * n⁻¹ = ⁅y, y'⁆ := by
      rw [e3, e1, e2, commutatorElement_def]
      apply mul_right_cancel (b := n)
      simp only [mul_assoc, mul_inv_rev, inv_inv, mul_inv_cancel_left, inv_mul_cancel_left,
        mul_left_comm_of_commute a1, mul_left_comm_of_commute a1.inv_left, mul_left_comm_of_commute a1.inv_right, mul_left_comm_of_commute a1.inv_inv, mul_left_comm_of_commute a2, mul_left_comm_of_commute a2.inv_left, mul_left_comm_of_commute a2.inv_right, mul_left_comm_of_commute a2.inv_inv,
        mul_left_comm_of_commute a3, mul_left_comm_of_commute a3.inv_left, mul_left_comm_of_commute a3.inv_right, mul_left_comm_of_commute a3.inv_inv, mul_left_comm_of_commute a4, mul_left_comm_of_commute a4.inv_left, mul_left_comm_of_commute a4.inv_right, mul_left_comm_of_commute a4.inv_inv,
        mul_left_comm_of_commute a5, mul_left_comm_of_commute a5.inv_left, mul_left_comm_of_commute a5.inv_right, mul_left_comm_of_commute a5.inv_inv]
    have : n * ⁅y, y'⁆ = ⁅y, y'⁆ * n := by
      calc n * ⁅y, y'⁆ = (n * ⁅y, y'⁆ * n⁻¹) * n := by group
        _ = _ := by rw [e4]
    exact this.symm
  refine mem_secondCenterOfSubgroup_of_commutator_generators hA hSA he ?_
  rintro y (hy | hy)
  · refine mem_centerOfSubgroup_of_commute_generators hA (commutator_le_self A (commutator_mem_commutator he (hJ hy))) ?_
    rintro y' (hy' | hy')
    · exact h y hy y' hy'
    · rw [Set.mem_singleton_iff.1 hy']; exact cn e he y (hJ hy)
  · rw [Set.mem_singleton_iff.1 hy, ← commutatorElement_inv]; exact inv_mem (hn.2 e he)

theorem mul_self_mem_secondCenterOfSubgroup_of_conj {A J : Subgroup G} {n j u F h : G} (hJ : J ≤ A) (hn : n ∈ secondCenterOfSubgroup A)
    (hA : A ≤ closure ((J : Set G) ∪ {n})) (hF : F ∈ A) (hj : ∀ y, y ∈ J ↔ j⁻¹ * y * j ∈ J)
    (hh : h ∈ J) (e : j⁻¹ * u * j = h⁻¹ * F * h) (hu : u * u ∈ secondCenterOfSubgroup A) : F * F ∈ secondCenterOfSubgroup A := by
  refine mem_secondCenterOfSubgroup_of_le_closure_insert hJ hn hA (A.mul_mem hF hF) ?_
  intro y hy y' hy'
  have back : ∀ y ∈ J, j * (h⁻¹ * y * h) * j⁻¹ ∈ A := by
    intro y hy
    apply hJ; apply (hj _).2
    have : j⁻¹ * (j * (h⁻¹ * y * h) * j⁻¹) * j = h⁻¹ * y * h := by group
    rw [this]; exact J.mul_mem (J.mul_mem (J.inv_mem hh) hy) hh
  have c0 := (hu.2 _ (back y hy)).2 _ (back y' hy')
  have c1 := commute_invConj (j * h⁻¹) c0
  have eF : F = h * (j⁻¹ * u * j) * h⁻¹ := by rw [e]; group
  have e1 : invConj (j * h⁻¹) ⁅u * u, j * (h⁻¹ * y * h) * j⁻¹⁆ = ⁅F * F, y⁆ := by
    rw [eF]; unfold invConj; simp only [commutatorElement_def]; group
  have e2 : invConj (j * h⁻¹) (j * (h⁻¹ * y' * h) * j⁻¹) = y' := by unfold invConj; group
  rwa [e1, e2] at c1

theorem exists_commuting_decomposition_of_relations (a b x1 x2 x3 : G)
    (r1 : a * x1 * a⁻¹ = x2⁻¹ * x1 * x2) (r3 : a * x3 * a⁻¹ = x3) (r4 : b * x1 * b⁻¹ = x1)
    (r5 : b * x2 * b⁻¹ = x3⁻¹ * x2 * x3) (r6 : b * x3 * b⁻¹ = x3⁻¹ * x2⁻¹ * x3 * x2 * x3)
    (fill : a * (x1 * x2 * a) = 1) :
    ∃ k g B : G, a * a = g ∧ x2 = x1⁻¹ * g⁻¹ ∧ b = B * x1 ∧ x3 * x1 = k * x1 * x3 ∧ B * g = k⁻¹ * g * B ∧
      Commute x1 a ∧ Commute x3 a ∧ Commute x1 B ∧ Commute x3 B ∧
      Commute k x1 ∧ Commute k x3 ∧ Commute k a ∧ Commute k B := by
  have hu : x1 * x2 * a = a⁻¹ := eq_inv_of_mul_eq_one_right fill
  have h12 : x2 = x1⁻¹ * (a * a)⁻¹ := by
    calc x2 = x1⁻¹ * (x1 * x2 * a) * a⁻¹ := by group
      _ = _ := by rw [hu]; group
  have c1a : Commute x1 a := by
    have : (x1 * x2 * a) * x1 = x1 * (x1 * x2 * a) := by
      calc (x1 * x2 * a) * x1 = x1 * x2 * (a * x1 * a⁻¹) * a := by group
        _ = _ := by rw [r1]; group
    rw [hu] at this
    have h : Commute a⁻¹ x1 := this
    simpa using h.inv_left.symm
  have c3a : Commute x3 a := by
    have : a * x3 = x3 * a := by
      calc a * x3 = (a * x3 * a⁻¹) * a := by group
        _ = _ := by rw [r3]
    exact this.symm
  have c1b : Commute x1 b := by
    have : b * x1 = x1 * b := by
      calc b * x1 = (b * x1 * b⁻¹) * b := by group
        _ = _ := by rw [r4]
    exact this.symm
  obtain ⟨g, hg⟩ : ∃ g, a * a = g := ⟨_, rfl⟩
  rw [hg] at h12
  have c1g : Commute x1 g := by rw [← hg]; exact c1a.mul_right c1a
  have c3g : Commute x3 g := by rw [← hg]; exact c3a.mul_right c3a
  have c2g : Commute x2 g := by rw [h12]; exact c1g.inv_left.mul_left (Commute.refl g).inv_left
  obtain ⟨k, hk⟩ : ∃ k, x1 * x3⁻¹ * x1⁻¹ * x3 = k := ⟨_, rfl⟩
  have hk2 : k = b * g⁻¹ * b⁻¹ * g := by
    have e : b * g⁻¹ * b⁻¹ = x1 * (b * x2 * b⁻¹) := by
      rw [h12]; apply mul_right_cancel (b := b)
      simp only [mul_assoc, mul_left_comm_of_commute c1b.inv_left, mul_inv_cancel_left]
    rw [e, r5, h12, ← hk]; apply mul_right_cancel (b := b)
    simp only [mul_assoc, mul_left_comm_of_commute c3g.inv_right, inv_mul_cancel_left]
  have ck1 : Commute k x1 := by
    rw [hk2]
    exact ((c1b.symm.mul_left c1g.symm.inv_left).mul_left c1b.symm.inv_left).mul_left c1g.symm
  have cb23 : b * (x2 * x3) * b⁻¹ = x2 * x3 := by
    calc b * (x2 * x3) * b⁻¹ = (b * x2 * b⁻¹) * (b * x3 * b⁻¹) := by group
      _ = _ := by rw [r5, r6]; group
  have hb3 : b⁻¹ * x3 * b = (x2 * x3) * x3 * (x2 * x3)⁻¹ := by
    have e : b * ((x2 * x3) * x3 * (x2 * x3)⁻¹) * b⁻¹ = x3 := by
      calc b * ((x2 * x3) * x3 * (x2 * x3)⁻¹) * b⁻¹
          = (b * (x2 * x3) * b⁻¹) * (b * x3 * b⁻¹) * (b * (x2 * x3) * b⁻¹)⁻¹ := by group
        _ = _ := by rw [cb23, r6]; group
    calc b⁻¹ * x3 * b = b⁻¹ * (b * ((x2 * x3) * x3 * (x2 * x3)⁻¹) * b⁻¹) * b := by rw [e]
      _ = _ := by group
  have ck3 : Commute k x3 := by
    have h0 : Commute g (b⁻¹ * x3 * b) := by
      rw [hb3]
      exact ((c2g.symm.mul_right c3g.symm).mul_right c3g.symm).mul_right (c2g.symm.mul_right c3g.symm).inv_right
    have h1 := commute_invConj b⁻¹ h0.inv_left
    have e1 : invConj b⁻¹ g⁻¹ = b * g⁻¹ * b⁻¹ := by unfold invConj; group
    have e2 : invConj b⁻¹ (b⁻¹ * x3 * b) = x3 := by unfold invConj; group
    rw [e1, e2] at h1
    rw [hk2]; exact h1.mul_left c3g.symm
  have hwx : x3 * x1 = k * x1 * x3 := by
    calc x3 * x1 = x3 * (x1 * x3⁻¹ * x1⁻¹ * x3) * x3⁻¹ * x1 * x3 := by group
      _ = k * x3 * x3⁻¹ * x1 * x3 := by rw [hk, ck3.eq]
      _ = _ := by group
  have cka : Commute k a := by
    rw [← hk]; exact ((c1a.mul_left c3a.inv_left).mul_left c1a.inv_left).mul_left c3a
  have hbw : b * x3 * b⁻¹ = k⁻¹ * x3 := by
    have e : x1 * x3 * x1⁻¹ = k⁻¹ * x3 := by
      calc x1 * x3 * x1⁻¹ = k⁻¹ * (k * x1 * x3) * x1⁻¹ := by group
        _ = _ := by rw [← hwx]; group
    calc b * x3 * b⁻¹ = x3⁻¹ * (g * (x1 * x3 * x1⁻¹) * g⁻¹) * x3 := by rw [r6, h12]; group
      _ = x3⁻¹ * (g * (k⁻¹ * x3) * g⁻¹) * x3 := by rw [e]
      _ = _ := by
        have ckg : Commute k g := by rw [← hg]; exact cka.mul_right cka
        apply mul_right_cancel (b := b)
        simp only [mul_assoc, mul_left_comm_of_commute ckg.inv_left, mul_left_comm_of_commute c3g, mul_left_comm_of_commute ck3.inv_inv, mul_inv_cancel_left, inv_mul_cancel_left]
  have ckb : Commute k b := by
    have e : b * k * b⁻¹ = k := by
      calc b * k * b⁻¹ = (b * x1 * b⁻¹) * (b * x3 * b⁻¹)⁻¹ * (b * x1 * b⁻¹)⁻¹ * (b * x3 * b⁻¹) := by rw [← hk]; group
        _ = x1 * x3⁻¹ * (k * x1⁻¹ * k⁻¹) * x3 := by rw [r4, hbw]; group
        _ = x1 * x3⁻¹ * x1⁻¹ * x3 := by rw [ck1.inv_right.eq]; group
        _ = k := hk
    have : b * k = k * b := by
      calc b * k = (b * k * b⁻¹) * b := by group
        _ = _ := by rw [e]
    exact this.symm
  refine ⟨k, g, b * x1⁻¹, hg, h12, by group, hwx, ?_, c1a, c3a, c1b.mul_right (Commute.refl x1).inv_right, ?_, ck1, ck3, cka,
    ckb.mul_right ck1.inv_right⟩
  · have ckg : Commute k g := by rw [← hg]; exact cka.mul_right cka
    have e : b * g * b⁻¹ = k⁻¹ * g := by
      rw [ckg.inv_left.eq, hk2]; group
    calc b * x1⁻¹ * g = (b * g * b⁻¹) * (b * x1⁻¹) := by rw [mul_assoc, c1g.inv_left.eq]; group
      _ = _ := by rw [e]
  · have e : x1⁻¹ * x3 * x1 = k * x3 := by
      rw [mul_assoc, hwx, ck1.eq]; group
    have : (b * x1⁻¹) * x3 = x3 * (b * x1⁻¹) := by
      calc (b * x1⁻¹) * x3 = b * (x1⁻¹ * x3 * x1) * x1⁻¹ := by group
        _ = (b * k * b⁻¹) * (b * x3 * b⁻¹) * (b * x1⁻¹) := by rw [e]; group
        _ = _ := by rw [← ckb.eq, hbw]; group
    exact this.symm

end FaceGroupPresentation
