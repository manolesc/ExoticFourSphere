import FourManifoldQuotient.CellHolonomy.RelativeCenterCommutator

open Subgroup
open scoped commutatorElement

set_option maxHeartbeats 4000000

namespace FaceGroupPresentation
variable {G : Type*} [Group G]

theorem commutation_rules_of_central_commutator {u v k : G} (h : v * u = k * u * v) (hu : Commute k u) (hv : Commute k v) :
    (∀ z, v * (u * z) = k * (u * (v * z))) ∧ (∀ z, v * (u⁻¹ * z) = k⁻¹ * (u⁻¹ * (v * z))) ∧
    (∀ z, v⁻¹ * (u * z) = k⁻¹ * (u * (v⁻¹ * z))) ∧ (∀ z, v⁻¹ * (u⁻¹ * z) = k * (u⁻¹ * (v⁻¹ * z))) := by
  have h' : u * v = k⁻¹ * (v * u) := by rw [h]; group
  refine ⟨fun z => ?_, fun z => ?_, fun z => ?_, fun z => ?_⟩
  · rw [← mul_assoc, h]; group
  · calc v * (u⁻¹ * z) = u⁻¹ * (u * v) * u⁻¹ * z := by group
      _ = u⁻¹ * (k⁻¹ * (v * z)) := by rw [h']; group
      _ = _ := mul_left_comm_of_commute hu.inv_inv _
  · calc v⁻¹ * (u * z) = k⁻¹ * (k * (v⁻¹ * (u * z))) := by group
      _ = k⁻¹ * (v⁻¹ * (k * u * v) * v⁻¹ * z) := by rw [← mul_left_comm_of_commute hv.inv_right]; group
      _ = _ := by rw [← h]; group
  · calc v⁻¹ * (u⁻¹ * z) = (u * v)⁻¹ * z := by group
      _ = u⁻¹ * (v⁻¹ * (k * z)) := by rw [h']; group
      _ = _ := by rw [mul_left_comm_of_commute hv.inv_right, mul_left_comm_of_commute hu.inv_right]

theorem le_closure_union_singleton_of_generators_mem {A J : Subgroup G} {n x w a B : G} (hS : A ≤ closure {x, w, a, B})
    (h : ∀ C : Subgroup G, J ≤ C → n ∈ C → x ∈ C ∧ w ∈ C ∧ a ∈ C ∧ B ∈ C) : A ≤ closure ((J : Set G) ∪ {n}) := by
  refine hS.trans ?_
  obtain ⟨h1, h2, h3, h4⟩ := h (closure ((J : Set G) ∪ {n})) (fun y hy => subset_closure (Or.inl hy)) (subset_closure (Or.inr rfl))
  rw [closure_le]
  intro y hy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
  rcases hy with h | h | h | h <;> rw [h] <;> assumption

theorem closure_triple_le {A : Subgroup G} {x y z : G} (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A) : closure {x, y, z} ≤ A := by
  rw [closure_le]
  intro y hy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
  rcases hy with h | h | h <;> rw [h] <;> assumption

theorem mem_closure_triple (x y z : G) : x ∈ closure ({x, y, z} : Set G) ∧ y ∈ closure ({x, y, z} : Set G) ∧ z ∈ closure ({x, y, z} : Set G) :=
  ⟨subset_closure (by simp), subset_closure (by simp), subset_closure (by simp)⟩

theorem forall_mem_quadruple {x w a B : G} {P : G → Prop} (h1 : P x) (h2 : P w) (h3 : P a) (h4 : P B) : ∀ y ∈ ({x, w, a, B} : Set G), P y := by
  intro y hy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
  rcases hy with h | h | h | h <;> rw [h] <;> assumption

def IsConjBy (A : Subgroup G) (x y : G) : Prop := ∃ g ∈ A, x = g⁻¹ * y * g

theorem forall_mem_zpowers_of_conj_relations (a b x1 x2 x3 s t j j' z g1 g2 g₄ g5 g6 g7 g8 g9 g11 g12 g13 g14 g15 g16 q u m v y45 y25 : G) (A : Subgroup G)
    (r1 : a * x1 * a⁻¹ = x2⁻¹ * x1 * x2) (r3 : a * x3 * a⁻¹ = x3) (r4 : b * x1 * b⁻¹ = x1)
    (r5 : b * x2 * b⁻¹ = x3⁻¹ * x2 * x3) (r6 : b * x3 * b⁻¹ = x3⁻¹ * x2⁻¹ * x3 * x2 * x3)
    (dq : q = (x1 * x2 * x3)⁻¹) (du : u = x1 * x2 * a) (dm : m = x2 * x3 * b) (dv : v = b⁻¹ * x1 * u⁻¹)
    (dy45 : y45 = a⁻¹ * q * b⁻¹) (dy25 : y25 = x2 * m⁻¹ * u⁻¹) (dA : A = closure {a, b, x1, x2, x3})
    (fill : a * u = 1)
    (hg1 : g1 ∈ A) (hg2 : g2 ∈ A) (hg₄ : g₄ ∈ A) (hg5 : g5 ∈ A) (hg6 : g6 ∈ A) (hg7 : g7 ∈ A) (hg8 : g8 ∈ A) (hg9 : g9 ∈ A)
    (hg11 : g11 ∈ A) (hg12 : g12 ∈ A) (hg13 : g13 ∈ A) (hg14 : g14 ∈ A) (hg15 : g15 ∈ A) (hg16 : g16 ∈ A)
    (hs1 : IsConjBy A (s⁻¹ * m * s) v) (hs2 : IsConjBy A (s⁻¹ * x2 * s) x3⁻¹) (hs3 : IsConjBy A (s⁻¹ * (x3 * m⁻¹ * m⁻¹) * s) x1⁻¹)
    (ht0 : ∀ y, y ∈ closure ({x1, b, u} : Set G) ↔ t⁻¹ * y * t ∈ closure ({q, a, b} : Set G))
    (ht1 : IsConjBy A (t⁻¹ * x1 * t) q⁻¹) (ht2 : IsConjBy A (t⁻¹ * b * t) b) (ht3 : IsConjBy A (t⁻¹ * (u * x1⁻¹) * t) y45)
    (hj0 : ∀ y, y ∈ closure ({x2, u, m} : Set G) ↔ j⁻¹ * y * j ∈ closure ({x2, u, m} : Set G))
    (hjj : j * j = x2 ∨ j * j = x2⁻¹)
    (hj2 : IsConjBy (closure {x2, u, m}) (j⁻¹ * u * j) (y25⁻¹ * x2)) (hj3 : IsConjBy A (j⁻¹ * y25 * j) (u⁻¹ * x2))
    (hk0 : ∀ y, y ∈ closure ({x3, a, m} : Set G) ↔ j'⁻¹ * y * j' ∈ closure ({x3, a, m} : Set G))
    (hk1 : IsConjBy A (j'⁻¹ * x3 * j') x3)
    (hk2 : IsConjBy (closure {x3, a, m}) (j'⁻¹ * a⁻¹ * j') (m * x3⁻¹)) (hk3 : IsConjBy A (j'⁻¹ * m⁻¹ * j') (a * x3⁻¹))
    (hJ0 : j' = g1 * s⁻¹ * g2 * j * g2⁻¹ * s * g1⁻¹)
    (hK1 : t = g₄ * s⁻¹ * g5 * j' * g6 ∨ t = g₄ * s⁻¹ * g5 * j'⁻¹ * g6)
    (hK2 : z = g7 * j * g8 * t * g9 ∨ z = g7 * j⁻¹ * g8 * t * g9)
    (hZ1 : z * (g16 * s⁻¹ * g15 * s * g16⁻¹) * z = g11 * s⁻¹ * g12 * t * g13 * s * g14)
    (hgen : closure ({a, b, x1, x2, x3, s, t, j, z} : Set G) = ⊤) :
    (∀ y : G, y ∈ zpowers j) ∧ a = u⁻¹ ∧ b = 1 ∧ x1 = u ∧ x2 = u ∧ x3 = u⁻¹ := by
  obtain ⟨k, g, B, hg, h2, hb, hwx, hBg, cxa, cwa, cxB, cwB, ckx, ckw, cka, ckB⟩ :=
    exists_commuting_decomposition_of_relations a b x1 x2 x3 r1 r3 r4 r5 r6 (by rw [← du]; exact fill)
  clear r1 r3 r4 r5 r6 fill
  obtain ⟨x, rfl⟩ : ∃ x, x = x1 := ⟨_, rfl⟩
  obtain ⟨w, rfl⟩ : ∃ w, w = x3 := ⟨_, rfl⟩
  have cxg : Commute x g := by rw [← hg]; exact cxa.mul_right cxa
  have cwg : Commute w g := by rw [← hg]; exact cwa.mul_right cwa
  have ckg : Commute k g := by rw [← hg]; exact cka.mul_right cka
  have cga : Commute g a := by rw [← hg]; exact (Commute.refl a).mul_left (Commute.refl a)
  have wx := commutation_rules_of_central_commutator hwx ckx ckw
  have Bg := commutation_rules_of_central_commutator hBg ckg.inv_left ckB.inv_left
  have aa : ∀ y, a * (a * y) = g * y := by intro y; rw [← mul_assoc, hg]
  have ai : ∀ y, a⁻¹ * y = g⁻¹ * (a * y) := by intro y; rw [← hg]; group
  have eu : u = a⁻¹ := by rw [du, h2]; (apply mul_right_cancel (b := s); simp only [commutatorElement_def, mul_assoc, mul_inv_rev, inv_inv, one_mul, mul_one, inv_one, mul_inv_cancel_left, inv_mul_cancel_left, mul_left_comm_of_commute ckx, mul_left_comm_of_commute ckx.inv_left, mul_left_comm_of_commute ckx.inv_right, mul_left_comm_of_commute ckx.inv_inv, mul_left_comm_of_commute ckw, mul_left_comm_of_commute ckw.inv_left, mul_left_comm_of_commute ckw.inv_right, mul_left_comm_of_commute ckw.inv_inv, mul_left_comm_of_commute cka, mul_left_comm_of_commute cka.inv_left, mul_left_comm_of_commute cka.inv_right, mul_left_comm_of_commute cka.inv_inv, mul_left_comm_of_commute ckB, mul_left_comm_of_commute ckB.inv_left, mul_left_comm_of_commute ckB.inv_right, mul_left_comm_of_commute ckB.inv_inv, mul_left_comm_of_commute ckg, mul_left_comm_of_commute ckg.inv_left, mul_left_comm_of_commute ckg.inv_right, mul_left_comm_of_commute ckg.inv_inv, mul_left_comm_of_commute cxa, mul_left_comm_of_commute cxa.inv_left, mul_left_comm_of_commute cxa.inv_right, mul_left_comm_of_commute cxa.inv_inv, mul_left_comm_of_commute cxB, mul_left_comm_of_commute cxB.inv_left, mul_left_comm_of_commute cxB.inv_right, mul_left_comm_of_commute cxB.inv_inv, mul_left_comm_of_commute cxg, mul_left_comm_of_commute cxg.inv_left, mul_left_comm_of_commute cxg.inv_right, mul_left_comm_of_commute cxg.inv_inv, mul_left_comm_of_commute cwa, mul_left_comm_of_commute cwa.inv_left, mul_left_comm_of_commute cwa.inv_right, mul_left_comm_of_commute cwa.inv_inv, mul_left_comm_of_commute cwB, mul_left_comm_of_commute cwB.inv_left, mul_left_comm_of_commute cwB.inv_right, mul_left_comm_of_commute cwB.inv_inv, mul_left_comm_of_commute cwg, mul_left_comm_of_commute cwg.inv_left, mul_left_comm_of_commute cwg.inv_right, mul_left_comm_of_commute cwg.inv_inv, mul_left_comm_of_commute cga, mul_left_comm_of_commute cga.inv_left, mul_left_comm_of_commute cga.inv_right, mul_left_comm_of_commute cga.inv_inv, wx.1, wx.2.1, wx.2.2.1, wx.2.2.2, Bg.1, Bg.2.1, Bg.2.2.1, Bg.2.2.2, aa, ai])
  have eq : q = w⁻¹ * g := by rw [dq, h2]; (apply mul_right_cancel (b := s); simp only [commutatorElement_def, mul_assoc, mul_inv_rev, inv_inv, one_mul, mul_one, inv_one, mul_inv_cancel_left, inv_mul_cancel_left, mul_left_comm_of_commute ckx, mul_left_comm_of_commute ckx.inv_left, mul_left_comm_of_commute ckx.inv_right, mul_left_comm_of_commute ckx.inv_inv, mul_left_comm_of_commute ckw, mul_left_comm_of_commute ckw.inv_left, mul_left_comm_of_commute ckw.inv_right, mul_left_comm_of_commute ckw.inv_inv, mul_left_comm_of_commute cka, mul_left_comm_of_commute cka.inv_left, mul_left_comm_of_commute cka.inv_right, mul_left_comm_of_commute cka.inv_inv, mul_left_comm_of_commute ckB, mul_left_comm_of_commute ckB.inv_left, mul_left_comm_of_commute ckB.inv_right, mul_left_comm_of_commute ckB.inv_inv, mul_left_comm_of_commute ckg, mul_left_comm_of_commute ckg.inv_left, mul_left_comm_of_commute ckg.inv_right, mul_left_comm_of_commute ckg.inv_inv, mul_left_comm_of_commute cxa, mul_left_comm_of_commute cxa.inv_left, mul_left_comm_of_commute cxa.inv_right, mul_left_comm_of_commute cxa.inv_inv, mul_left_comm_of_commute cxB, mul_left_comm_of_commute cxB.inv_left, mul_left_comm_of_commute cxB.inv_right, mul_left_comm_of_commute cxB.inv_inv, mul_left_comm_of_commute cxg, mul_left_comm_of_commute cxg.inv_left, mul_left_comm_of_commute cxg.inv_right, mul_left_comm_of_commute cxg.inv_inv, mul_left_comm_of_commute cwa, mul_left_comm_of_commute cwa.inv_left, mul_left_comm_of_commute cwa.inv_right, mul_left_comm_of_commute cwa.inv_inv, mul_left_comm_of_commute cwB, mul_left_comm_of_commute cwB.inv_left, mul_left_comm_of_commute cwB.inv_right, mul_left_comm_of_commute cwB.inv_inv, mul_left_comm_of_commute cwg, mul_left_comm_of_commute cwg.inv_left, mul_left_comm_of_commute cwg.inv_right, mul_left_comm_of_commute cwg.inv_inv, mul_left_comm_of_commute cga, mul_left_comm_of_commute cga.inv_left, mul_left_comm_of_commute cga.inv_right, mul_left_comm_of_commute cga.inv_inv, wx.1, wx.2.1, wx.2.2.1, wx.2.2.2, Bg.1, Bg.2.1, Bg.2.2.1, Bg.2.2.2, aa, ai])
  have em : m = k * w * g⁻¹ * B := by rw [dm, h2, hb]; (apply mul_right_cancel (b := s); simp only [commutatorElement_def, mul_assoc, mul_inv_rev, inv_inv, one_mul, mul_one, inv_one, mul_inv_cancel_left, inv_mul_cancel_left, mul_left_comm_of_commute ckx, mul_left_comm_of_commute ckx.inv_left, mul_left_comm_of_commute ckx.inv_right, mul_left_comm_of_commute ckx.inv_inv, mul_left_comm_of_commute ckw, mul_left_comm_of_commute ckw.inv_left, mul_left_comm_of_commute ckw.inv_right, mul_left_comm_of_commute ckw.inv_inv, mul_left_comm_of_commute cka, mul_left_comm_of_commute cka.inv_left, mul_left_comm_of_commute cka.inv_right, mul_left_comm_of_commute cka.inv_inv, mul_left_comm_of_commute ckB, mul_left_comm_of_commute ckB.inv_left, mul_left_comm_of_commute ckB.inv_right, mul_left_comm_of_commute ckB.inv_inv, mul_left_comm_of_commute ckg, mul_left_comm_of_commute ckg.inv_left, mul_left_comm_of_commute ckg.inv_right, mul_left_comm_of_commute ckg.inv_inv, mul_left_comm_of_commute cxa, mul_left_comm_of_commute cxa.inv_left, mul_left_comm_of_commute cxa.inv_right, mul_left_comm_of_commute cxa.inv_inv, mul_left_comm_of_commute cxB, mul_left_comm_of_commute cxB.inv_left, mul_left_comm_of_commute cxB.inv_right, mul_left_comm_of_commute cxB.inv_inv, mul_left_comm_of_commute cxg, mul_left_comm_of_commute cxg.inv_left, mul_left_comm_of_commute cxg.inv_right, mul_left_comm_of_commute cxg.inv_inv, mul_left_comm_of_commute cwa, mul_left_comm_of_commute cwa.inv_left, mul_left_comm_of_commute cwa.inv_right, mul_left_comm_of_commute cwa.inv_inv, mul_left_comm_of_commute cwB, mul_left_comm_of_commute cwB.inv_left, mul_left_comm_of_commute cwB.inv_right, mul_left_comm_of_commute cwB.inv_inv, mul_left_comm_of_commute cwg, mul_left_comm_of_commute cwg.inv_left, mul_left_comm_of_commute cwg.inv_right, mul_left_comm_of_commute cwg.inv_inv, mul_left_comm_of_commute cga, mul_left_comm_of_commute cga.inv_left, mul_left_comm_of_commute cga.inv_right, mul_left_comm_of_commute cga.inv_inv, wx.1, wx.2.1, wx.2.2.1, wx.2.2.2, Bg.1, Bg.2.1, Bg.2.2.1, Bg.2.2.2, aa, ai])
  have ev : v = B⁻¹ * a := by rw [dv, eu, hb]; (apply mul_right_cancel (b := s); simp only [commutatorElement_def, mul_assoc, mul_inv_rev, inv_inv, one_mul, mul_one, inv_one, mul_inv_cancel_left, inv_mul_cancel_left, mul_left_comm_of_commute ckx, mul_left_comm_of_commute ckx.inv_left, mul_left_comm_of_commute ckx.inv_right, mul_left_comm_of_commute ckx.inv_inv, mul_left_comm_of_commute ckw, mul_left_comm_of_commute ckw.inv_left, mul_left_comm_of_commute ckw.inv_right, mul_left_comm_of_commute ckw.inv_inv, mul_left_comm_of_commute cka, mul_left_comm_of_commute cka.inv_left, mul_left_comm_of_commute cka.inv_right, mul_left_comm_of_commute cka.inv_inv, mul_left_comm_of_commute ckB, mul_left_comm_of_commute ckB.inv_left, mul_left_comm_of_commute ckB.inv_right, mul_left_comm_of_commute ckB.inv_inv, mul_left_comm_of_commute ckg, mul_left_comm_of_commute ckg.inv_left, mul_left_comm_of_commute ckg.inv_right, mul_left_comm_of_commute ckg.inv_inv, mul_left_comm_of_commute cxa, mul_left_comm_of_commute cxa.inv_left, mul_left_comm_of_commute cxa.inv_right, mul_left_comm_of_commute cxa.inv_inv, mul_left_comm_of_commute cxB, mul_left_comm_of_commute cxB.inv_left, mul_left_comm_of_commute cxB.inv_right, mul_left_comm_of_commute cxB.inv_inv, mul_left_comm_of_commute cxg, mul_left_comm_of_commute cxg.inv_left, mul_left_comm_of_commute cxg.inv_right, mul_left_comm_of_commute cxg.inv_inv, mul_left_comm_of_commute cwa, mul_left_comm_of_commute cwa.inv_left, mul_left_comm_of_commute cwa.inv_right, mul_left_comm_of_commute cwa.inv_inv, mul_left_comm_of_commute cwB, mul_left_comm_of_commute cwB.inv_left, mul_left_comm_of_commute cwB.inv_right, mul_left_comm_of_commute cwB.inv_inv, mul_left_comm_of_commute cwg, mul_left_comm_of_commute cwg.inv_left, mul_left_comm_of_commute cwg.inv_right, mul_left_comm_of_commute cwg.inv_inv, mul_left_comm_of_commute cga, mul_left_comm_of_commute cga.inv_left, mul_left_comm_of_commute cga.inv_right, mul_left_comm_of_commute cga.inv_inv, wx.1, wx.2.1, wx.2.2.1, wx.2.2.2, Bg.1, Bg.2.1, Bg.2.2.1, Bg.2.2.2, aa, ai])
  have ey45 : y45 = k * x⁻¹ * w⁻¹ * a * B⁻¹ := by rw [dy45, eq, hb]; (apply mul_right_cancel (b := s); simp only [commutatorElement_def, mul_assoc, mul_inv_rev, inv_inv, one_mul, mul_one, inv_one, mul_inv_cancel_left, inv_mul_cancel_left, mul_left_comm_of_commute ckx, mul_left_comm_of_commute ckx.inv_left, mul_left_comm_of_commute ckx.inv_right, mul_left_comm_of_commute ckx.inv_inv, mul_left_comm_of_commute ckw, mul_left_comm_of_commute ckw.inv_left, mul_left_comm_of_commute ckw.inv_right, mul_left_comm_of_commute ckw.inv_inv, mul_left_comm_of_commute cka, mul_left_comm_of_commute cka.inv_left, mul_left_comm_of_commute cka.inv_right, mul_left_comm_of_commute cka.inv_inv, mul_left_comm_of_commute ckB, mul_left_comm_of_commute ckB.inv_left, mul_left_comm_of_commute ckB.inv_right, mul_left_comm_of_commute ckB.inv_inv, mul_left_comm_of_commute ckg, mul_left_comm_of_commute ckg.inv_left, mul_left_comm_of_commute ckg.inv_right, mul_left_comm_of_commute ckg.inv_inv, mul_left_comm_of_commute cxa, mul_left_comm_of_commute cxa.inv_left, mul_left_comm_of_commute cxa.inv_right, mul_left_comm_of_commute cxa.inv_inv, mul_left_comm_of_commute cxB, mul_left_comm_of_commute cxB.inv_left, mul_left_comm_of_commute cxB.inv_right, mul_left_comm_of_commute cxB.inv_inv, mul_left_comm_of_commute cxg, mul_left_comm_of_commute cxg.inv_left, mul_left_comm_of_commute cxg.inv_right, mul_left_comm_of_commute cxg.inv_inv, mul_left_comm_of_commute cwa, mul_left_comm_of_commute cwa.inv_left, mul_left_comm_of_commute cwa.inv_right, mul_left_comm_of_commute cwa.inv_inv, mul_left_comm_of_commute cwB, mul_left_comm_of_commute cwB.inv_left, mul_left_comm_of_commute cwB.inv_right, mul_left_comm_of_commute cwB.inv_inv, mul_left_comm_of_commute cwg, mul_left_comm_of_commute cwg.inv_left, mul_left_comm_of_commute cwg.inv_right, mul_left_comm_of_commute cwg.inv_inv, mul_left_comm_of_commute cga, mul_left_comm_of_commute cga.inv_left, mul_left_comm_of_commute cga.inv_right, mul_left_comm_of_commute cga.inv_inv, wx.1, wx.2.1, wx.2.2.1, wx.2.2.2, Bg.1, Bg.2.1, Bg.2.2.1, Bg.2.2.2, aa, ai])
  have ey25 : y25 = x⁻¹ * w⁻¹ * B⁻¹ * a := by rw [dy25, em, eu, h2]; (apply mul_right_cancel (b := s); simp only [commutatorElement_def, mul_assoc, mul_inv_rev, inv_inv, one_mul, mul_one, inv_one, mul_inv_cancel_left, inv_mul_cancel_left, mul_left_comm_of_commute ckx, mul_left_comm_of_commute ckx.inv_left, mul_left_comm_of_commute ckx.inv_right, mul_left_comm_of_commute ckx.inv_inv, mul_left_comm_of_commute ckw, mul_left_comm_of_commute ckw.inv_left, mul_left_comm_of_commute ckw.inv_right, mul_left_comm_of_commute ckw.inv_inv, mul_left_comm_of_commute cka, mul_left_comm_of_commute cka.inv_left, mul_left_comm_of_commute cka.inv_right, mul_left_comm_of_commute cka.inv_inv, mul_left_comm_of_commute ckB, mul_left_comm_of_commute ckB.inv_left, mul_left_comm_of_commute ckB.inv_right, mul_left_comm_of_commute ckB.inv_inv, mul_left_comm_of_commute ckg, mul_left_comm_of_commute ckg.inv_left, mul_left_comm_of_commute ckg.inv_right, mul_left_comm_of_commute ckg.inv_inv, mul_left_comm_of_commute cxa, mul_left_comm_of_commute cxa.inv_left, mul_left_comm_of_commute cxa.inv_right, mul_left_comm_of_commute cxa.inv_inv, mul_left_comm_of_commute cxB, mul_left_comm_of_commute cxB.inv_left, mul_left_comm_of_commute cxB.inv_right, mul_left_comm_of_commute cxB.inv_inv, mul_left_comm_of_commute cxg, mul_left_comm_of_commute cxg.inv_left, mul_left_comm_of_commute cxg.inv_right, mul_left_comm_of_commute cxg.inv_inv, mul_left_comm_of_commute cwa, mul_left_comm_of_commute cwa.inv_left, mul_left_comm_of_commute cwa.inv_right, mul_left_comm_of_commute cwa.inv_inv, mul_left_comm_of_commute cwB, mul_left_comm_of_commute cwB.inv_left, mul_left_comm_of_commute cwB.inv_right, mul_left_comm_of_commute cwB.inv_inv, mul_left_comm_of_commute cwg, mul_left_comm_of_commute cwg.inv_left, mul_left_comm_of_commute cwg.inv_right, mul_left_comm_of_commute cwg.inv_inv, mul_left_comm_of_commute cga, mul_left_comm_of_commute cga.inv_left, mul_left_comm_of_commute cga.inv_right, mul_left_comm_of_commute cga.inv_inv, wx.1, wx.2.1, wx.2.2.1, wx.2.2.2, Bg.1, Bg.2.1, Bg.2.2.1, Bg.2.2.2, aa, ai])
  clear du dq dm dv dy45 dy25
  have ha : a ∈ A := by rw [dA]; exact subset_closure (by simp)
  have hbA : b ∈ A := by rw [dA]; exact subset_closure (by simp)
  have hx : x ∈ A := by rw [dA]; exact subset_closure (by simp)
  have hx2 : x2 ∈ A := by rw [dA]; exact subset_closure (by simp)
  have hw : w ∈ A := by rw [dA]; exact subset_closure (by simp)
  have hB : B ∈ A := by
    have : B = b * x⁻¹ := by rw [hb]; group
    rw [this]; exact mul_mem hbA (inv_mem hx)
  have hgA : g ∈ A := by rw [← hg]; exact mul_mem ha ha
  have kwx : ⁅w, x⁆ = k := by (apply mul_right_cancel (b := s); simp only [commutatorElement_def, mul_assoc, mul_inv_rev, inv_inv, one_mul, mul_one, inv_one, mul_inv_cancel_left, inv_mul_cancel_left, mul_left_comm_of_commute ckx, mul_left_comm_of_commute ckx.inv_left, mul_left_comm_of_commute ckx.inv_right, mul_left_comm_of_commute ckx.inv_inv, mul_left_comm_of_commute ckw, mul_left_comm_of_commute ckw.inv_left, mul_left_comm_of_commute ckw.inv_right, mul_left_comm_of_commute ckw.inv_inv, mul_left_comm_of_commute cka, mul_left_comm_of_commute cka.inv_left, mul_left_comm_of_commute cka.inv_right, mul_left_comm_of_commute cka.inv_inv, mul_left_comm_of_commute ckB, mul_left_comm_of_commute ckB.inv_left, mul_left_comm_of_commute ckB.inv_right, mul_left_comm_of_commute ckB.inv_inv, mul_left_comm_of_commute ckg, mul_left_comm_of_commute ckg.inv_left, mul_left_comm_of_commute ckg.inv_right, mul_left_comm_of_commute ckg.inv_inv, mul_left_comm_of_commute cxa, mul_left_comm_of_commute cxa.inv_left, mul_left_comm_of_commute cxa.inv_right, mul_left_comm_of_commute cxa.inv_inv, mul_left_comm_of_commute cxB, mul_left_comm_of_commute cxB.inv_left, mul_left_comm_of_commute cxB.inv_right, mul_left_comm_of_commute cxB.inv_inv, mul_left_comm_of_commute cxg, mul_left_comm_of_commute cxg.inv_left, mul_left_comm_of_commute cxg.inv_right, mul_left_comm_of_commute cxg.inv_inv, mul_left_comm_of_commute cwa, mul_left_comm_of_commute cwa.inv_left, mul_left_comm_of_commute cwa.inv_right, mul_left_comm_of_commute cwa.inv_inv, mul_left_comm_of_commute cwB, mul_left_comm_of_commute cwB.inv_left, mul_left_comm_of_commute cwB.inv_right, mul_left_comm_of_commute cwB.inv_inv, mul_left_comm_of_commute cwg, mul_left_comm_of_commute cwg.inv_left, mul_left_comm_of_commute cwg.inv_right, mul_left_comm_of_commute cwg.inv_inv, mul_left_comm_of_commute cga, mul_left_comm_of_commute cga.inv_left, mul_left_comm_of_commute cga.inv_right, mul_left_comm_of_commute cga.inv_inv, wx.1, wx.2.1, wx.2.2.1, wx.2.2.2, Bg.1, Bg.2.1, Bg.2.2.1, Bg.2.2.2, aa, ai])
  have kxw : ⁅x, w⁆ = k⁻¹ := by (apply mul_right_cancel (b := s); simp only [commutatorElement_def, mul_assoc, mul_inv_rev, inv_inv, one_mul, mul_one, inv_one, mul_inv_cancel_left, inv_mul_cancel_left, mul_left_comm_of_commute ckx, mul_left_comm_of_commute ckx.inv_left, mul_left_comm_of_commute ckx.inv_right, mul_left_comm_of_commute ckx.inv_inv, mul_left_comm_of_commute ckw, mul_left_comm_of_commute ckw.inv_left, mul_left_comm_of_commute ckw.inv_right, mul_left_comm_of_commute ckw.inv_inv, mul_left_comm_of_commute cka, mul_left_comm_of_commute cka.inv_left, mul_left_comm_of_commute cka.inv_right, mul_left_comm_of_commute cka.inv_inv, mul_left_comm_of_commute ckB, mul_left_comm_of_commute ckB.inv_left, mul_left_comm_of_commute ckB.inv_right, mul_left_comm_of_commute ckB.inv_inv, mul_left_comm_of_commute ckg, mul_left_comm_of_commute ckg.inv_left, mul_left_comm_of_commute ckg.inv_right, mul_left_comm_of_commute ckg.inv_inv, mul_left_comm_of_commute cxa, mul_left_comm_of_commute cxa.inv_left, mul_left_comm_of_commute cxa.inv_right, mul_left_comm_of_commute cxa.inv_inv, mul_left_comm_of_commute cxB, mul_left_comm_of_commute cxB.inv_left, mul_left_comm_of_commute cxB.inv_right, mul_left_comm_of_commute cxB.inv_inv, mul_left_comm_of_commute cxg, mul_left_comm_of_commute cxg.inv_left, mul_left_comm_of_commute cxg.inv_right, mul_left_comm_of_commute cxg.inv_inv, mul_left_comm_of_commute cwa, mul_left_comm_of_commute cwa.inv_left, mul_left_comm_of_commute cwa.inv_right, mul_left_comm_of_commute cwa.inv_inv, mul_left_comm_of_commute cwB, mul_left_comm_of_commute cwB.inv_left, mul_left_comm_of_commute cwB.inv_right, mul_left_comm_of_commute cwB.inv_inv, mul_left_comm_of_commute cwg, mul_left_comm_of_commute cwg.inv_left, mul_left_comm_of_commute cwg.inv_right, mul_left_comm_of_commute cwg.inv_inv, mul_left_comm_of_commute cga, mul_left_comm_of_commute cga.inv_left, mul_left_comm_of_commute cga.inv_right, mul_left_comm_of_commute cga.inv_inv, wx.1, wx.2.1, wx.2.2.1, wx.2.2.2, Bg.1, Bg.2.1, Bg.2.2.1, Bg.2.2.2, aa, ai])
  have kgB : ⁅g, B⁆ = k := by (apply mul_right_cancel (b := s); simp only [commutatorElement_def, mul_assoc, mul_inv_rev, inv_inv, one_mul, mul_one, inv_one, mul_inv_cancel_left, inv_mul_cancel_left, mul_left_comm_of_commute ckx, mul_left_comm_of_commute ckx.inv_left, mul_left_comm_of_commute ckx.inv_right, mul_left_comm_of_commute ckx.inv_inv, mul_left_comm_of_commute ckw, mul_left_comm_of_commute ckw.inv_left, mul_left_comm_of_commute ckw.inv_right, mul_left_comm_of_commute ckw.inv_inv, mul_left_comm_of_commute cka, mul_left_comm_of_commute cka.inv_left, mul_left_comm_of_commute cka.inv_right, mul_left_comm_of_commute cka.inv_inv, mul_left_comm_of_commute ckB, mul_left_comm_of_commute ckB.inv_left, mul_left_comm_of_commute ckB.inv_right, mul_left_comm_of_commute ckB.inv_inv, mul_left_comm_of_commute ckg, mul_left_comm_of_commute ckg.inv_left, mul_left_comm_of_commute ckg.inv_right, mul_left_comm_of_commute ckg.inv_inv, mul_left_comm_of_commute cxa, mul_left_comm_of_commute cxa.inv_left, mul_left_comm_of_commute cxa.inv_right, mul_left_comm_of_commute cxa.inv_inv, mul_left_comm_of_commute cxB, mul_left_comm_of_commute cxB.inv_left, mul_left_comm_of_commute cxB.inv_right, mul_left_comm_of_commute cxB.inv_inv, mul_left_comm_of_commute cxg, mul_left_comm_of_commute cxg.inv_left, mul_left_comm_of_commute cxg.inv_right, mul_left_comm_of_commute cxg.inv_inv, mul_left_comm_of_commute cwa, mul_left_comm_of_commute cwa.inv_left, mul_left_comm_of_commute cwa.inv_right, mul_left_comm_of_commute cwa.inv_inv, mul_left_comm_of_commute cwB, mul_left_comm_of_commute cwB.inv_left, mul_left_comm_of_commute cwB.inv_right, mul_left_comm_of_commute cwB.inv_inv, mul_left_comm_of_commute cwg, mul_left_comm_of_commute cwg.inv_left, mul_left_comm_of_commute cwg.inv_right, mul_left_comm_of_commute cwg.inv_inv, mul_left_comm_of_commute cga, mul_left_comm_of_commute cga.inv_left, mul_left_comm_of_commute cga.inv_right, mul_left_comm_of_commute cga.inv_inv, wx.1, wx.2.1, wx.2.2.1, wx.2.2.2, Bg.1, Bg.2.1, Bg.2.2.1, Bg.2.2.2, aa, ai])
  have kgb : ⁅g, b⁆ = k := by rw [hb]; (apply mul_right_cancel (b := s); simp only [commutatorElement_def, mul_assoc, mul_inv_rev, inv_inv, one_mul, mul_one, inv_one, mul_inv_cancel_left, inv_mul_cancel_left, mul_left_comm_of_commute ckx, mul_left_comm_of_commute ckx.inv_left, mul_left_comm_of_commute ckx.inv_right, mul_left_comm_of_commute ckx.inv_inv, mul_left_comm_of_commute ckw, mul_left_comm_of_commute ckw.inv_left, mul_left_comm_of_commute ckw.inv_right, mul_left_comm_of_commute ckw.inv_inv, mul_left_comm_of_commute cka, mul_left_comm_of_commute cka.inv_left, mul_left_comm_of_commute cka.inv_right, mul_left_comm_of_commute cka.inv_inv, mul_left_comm_of_commute ckB, mul_left_comm_of_commute ckB.inv_left, mul_left_comm_of_commute ckB.inv_right, mul_left_comm_of_commute ckB.inv_inv, mul_left_comm_of_commute ckg, mul_left_comm_of_commute ckg.inv_left, mul_left_comm_of_commute ckg.inv_right, mul_left_comm_of_commute ckg.inv_inv, mul_left_comm_of_commute cxa, mul_left_comm_of_commute cxa.inv_left, mul_left_comm_of_commute cxa.inv_right, mul_left_comm_of_commute cxa.inv_inv, mul_left_comm_of_commute cxB, mul_left_comm_of_commute cxB.inv_left, mul_left_comm_of_commute cxB.inv_right, mul_left_comm_of_commute cxB.inv_inv, mul_left_comm_of_commute cxg, mul_left_comm_of_commute cxg.inv_left, mul_left_comm_of_commute cxg.inv_right, mul_left_comm_of_commute cxg.inv_inv, mul_left_comm_of_commute cwa, mul_left_comm_of_commute cwa.inv_left, mul_left_comm_of_commute cwa.inv_right, mul_left_comm_of_commute cwa.inv_inv, mul_left_comm_of_commute cwB, mul_left_comm_of_commute cwB.inv_left, mul_left_comm_of_commute cwB.inv_right, mul_left_comm_of_commute cwB.inv_inv, mul_left_comm_of_commute cwg, mul_left_comm_of_commute cwg.inv_left, mul_left_comm_of_commute cwg.inv_right, mul_left_comm_of_commute cwg.inv_inv, mul_left_comm_of_commute cga, mul_left_comm_of_commute cga.inv_left, mul_left_comm_of_commute cga.inv_right, mul_left_comm_of_commute cga.inv_inv, wx.1, wx.2.1, wx.2.2.1, wx.2.2.2, Bg.1, Bg.2.1, Bg.2.2.1, Bg.2.2.2, aa, ai])
  have kgm : ⁅g, m⁆ = k := by rw [em]; (apply mul_right_cancel (b := s); simp only [commutatorElement_def, mul_assoc, mul_inv_rev, inv_inv, one_mul, mul_one, inv_one, mul_inv_cancel_left, inv_mul_cancel_left, mul_left_comm_of_commute ckx, mul_left_comm_of_commute ckx.inv_left, mul_left_comm_of_commute ckx.inv_right, mul_left_comm_of_commute ckx.inv_inv, mul_left_comm_of_commute ckw, mul_left_comm_of_commute ckw.inv_left, mul_left_comm_of_commute ckw.inv_right, mul_left_comm_of_commute ckw.inv_inv, mul_left_comm_of_commute cka, mul_left_comm_of_commute cka.inv_left, mul_left_comm_of_commute cka.inv_right, mul_left_comm_of_commute cka.inv_inv, mul_left_comm_of_commute ckB, mul_left_comm_of_commute ckB.inv_left, mul_left_comm_of_commute ckB.inv_right, mul_left_comm_of_commute ckB.inv_inv, mul_left_comm_of_commute ckg, mul_left_comm_of_commute ckg.inv_left, mul_left_comm_of_commute ckg.inv_right, mul_left_comm_of_commute ckg.inv_inv, mul_left_comm_of_commute cxa, mul_left_comm_of_commute cxa.inv_left, mul_left_comm_of_commute cxa.inv_right, mul_left_comm_of_commute cxa.inv_inv, mul_left_comm_of_commute cxB, mul_left_comm_of_commute cxB.inv_left, mul_left_comm_of_commute cxB.inv_right, mul_left_comm_of_commute cxB.inv_inv, mul_left_comm_of_commute cxg, mul_left_comm_of_commute cxg.inv_left, mul_left_comm_of_commute cxg.inv_right, mul_left_comm_of_commute cxg.inv_inv, mul_left_comm_of_commute cwa, mul_left_comm_of_commute cwa.inv_left, mul_left_comm_of_commute cwa.inv_right, mul_left_comm_of_commute cwa.inv_inv, mul_left_comm_of_commute cwB, mul_left_comm_of_commute cwB.inv_left, mul_left_comm_of_commute cwB.inv_right, mul_left_comm_of_commute cwB.inv_inv, mul_left_comm_of_commute cwg, mul_left_comm_of_commute cwg.inv_left, mul_left_comm_of_commute cwg.inv_right, mul_left_comm_of_commute cwg.inv_inv, mul_left_comm_of_commute cga, mul_left_comm_of_commute cga.inv_left, mul_left_comm_of_commute cga.inv_right, mul_left_comm_of_commute cga.inv_inv, wx.1, wx.2.1, wx.2.2.1, wx.2.2.2, Bg.1, Bg.2.1, Bg.2.2.1, Bg.2.2.2, aa, ai])
  have hk : k ∈ A := by rw [← kwx]; exact commutator_le_self A (commutator_mem_commutator hw hx)
  have hu : u ∈ A := by rw [eu]; exact inv_mem ha
  have hq : q ∈ A := by rw [eq]; exact mul_mem (inv_mem hw) hgA
  have hm : m ∈ A := by rw [em]; exact mul_mem (mul_mem (mul_mem hk hw) (inv_mem hgA)) hB
  have hv : v ∈ A := by rw [ev]; exact mul_mem (inv_mem hB) ha
  have hy45 : y45 ∈ A := by rw [ey45]; exact mul_mem (mul_mem (mul_mem (mul_mem hk (inv_mem hx)) (inv_mem hw)) ha) (inv_mem hB)
  have hy25 : y25 ∈ A := by rw [ey25]; exact mul_mem (mul_mem (mul_mem (inv_mem hx) (inv_mem hw)) (inv_mem hB)) ha
  have hSA : closure {x, w, a, B} ≤ A := by rw [closure_le]; exact forall_mem_quadruple (P := fun y => y ∈ A) hx hw ha hB
  have hS : A ≤ closure {x, w, a, B} := by
    have m1 : x ∈ closure ({x, w, a, B} : Set G) := subset_closure (by simp)
    have m2 : w ∈ closure ({x, w, a, B} : Set G) := subset_closure (by simp)
    have m3 : a ∈ closure ({x, w, a, B} : Set G) := subset_closure (by simp)
    have m4 : B ∈ closure ({x, w, a, B} : Set G) := subset_closure (by simp)
    rw [dA, closure_le]
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with h | h | h | h | h <;> rw [h]
    · exact m3
    · rw [hb]; exact mul_mem m4 m1
    · exact m1
    · rw [h2, ← hg]; exact mul_mem (inv_mem m1) (inv_mem (mul_mem m3 m3))
    · exact m2
  have one_of : ∀ {E : Subgroup G} {y y' : G}, Commute y y' → ⁅y, y'⁆ ∈ E := by
    intro E y y' h; rw [commutatorElement_eq_one_iff_commute.2 h]; exact one_mem _
  have kZ : k ∈ centerOfSubgroup A := mem_centerOfSubgroup_of_commute_generators hS hk (forall_mem_quadruple ckx ckw cka ckB)
  have zle : zpowers k ≤ centerOfSubgroup A := by rw [zpowers_le]; exact kZ
  have xk : ∀ y ∈ A, ⁅x, y⁆ ∈ zpowers k := commutator_mem_zpowers_of_generators hS hSA kZ
    (forall_mem_quadruple (P := fun y => ⁅x, y⁆ ∈ zpowers k) (one_of (Commute.refl x)) (by rw [kxw]; exact inv_mem (mem_zpowers k)) (one_of cxa) (one_of cxB))
  have wk : ∀ y ∈ A, ⁅w, y⁆ ∈ zpowers k := commutator_mem_zpowers_of_generators hS hSA kZ
    (forall_mem_quadruple (P := fun y => ⁅w, y⁆ ∈ zpowers k) (by rw [kwx]; exact mem_zpowers k) (one_of (Commute.refl w)) (one_of cwa) (one_of cwB))
  have xZ : x ∈ secondCenterOfSubgroup A := ⟨hx, fun y hy => zle (xk y hy)⟩
  have wZ : w ∈ secondCenterOfSubgroup A := ⟨hw, fun y hy => zle (wk y hy)⟩
  have kZt : k ∈ secondCenterOfSubgroup A := centerOfSubgroup_le_secondCenterOfSubgroup A kZ
  have gZ : g ∈ secondCenterOfSubgroup A := mem_secondCenterOfSubgroup_of_commutator_generators hS hSA hgA
    (forall_mem_quadruple (P := fun y => ⁅g, y⁆ ∈ centerOfSubgroup A) (one_of cxg.symm) (one_of cwg.symm) (one_of cga) (by rw [kgB]; exact kZ))
  have D15 : ⁅A, A⁆ = ⁅closure ({x, b, u} : Set G), closure ({x, b, u} : Set G)⁆ := by
    obtain ⟨m1, m2, m3⟩ := mem_closure_triple x b u
    have ma : a ∈ closure ({x, b, u} : Set G) := by have := inv_mem m3; rwa [eu, inv_inv, ← eu] at this
    refine commutator_eq_of_le_closure_union_singleton (closure_triple_le hx hbA hu) hw (le_closure_union_singleton_of_generators_mem hS fun C hC hn => ⟨hC m1, hn, hC ma, ?_⟩) ?_ wk
    · have : B = b * x⁻¹ := by rw [hb]; group
      rw [this]; exact hC (mul_mem m2 (inv_mem m1))
    · rw [← kgb, ← hg]; exact commutator_mem_commutator (mul_mem ma ma) m2
  have D45 : ⁅A, A⁆ = ⁅closure ({q, a, b} : Set G), closure ({q, a, b} : Set G)⁆ := by
    obtain ⟨m1, m2, m3⟩ := mem_closure_triple q a b
    refine commutator_eq_of_le_closure_union_singleton (closure_triple_le hq ha hbA) hx (le_closure_union_singleton_of_generators_mem hS fun C hC hn => ⟨hn, ?_, hC m2, ?_⟩) ?_ xk
    · have : w = a * a * q⁻¹ := by rw [eq, hg]; group
      rw [this]; exact hC (mul_mem (mul_mem m2 m2) (inv_mem m1))
    · have : B = b * x⁻¹ := by rw [hb]; group
      rw [this]; exact mul_mem (hC m3) (inv_mem hn)
    · rw [← kgb, ← hg]; exact commutator_mem_commutator (mul_mem m2 m2) m3
  have eB : B = a * a * w⁻¹ * k⁻¹ * m := by rw [em, hg]; group
  have J25A : closure ({x2, u, m} : Set G) ≤ A := closure_triple_le hx2 hu hm
  have J35A : closure ({w, a, m} : Set G) ≤ A := closure_triple_le hw ha hm
  have k25 : k ∈ ⁅closure ({x2, u, m} : Set G), closure ({x2, u, m} : Set G)⁆ := by
    obtain ⟨m1, m2, m3⟩ := mem_closure_triple x2 u m
    have ma : a ∈ closure ({x2, u, m} : Set G) := by have := inv_mem m2; rwa [eu, inv_inv, ← eu] at this
    rw [← kgm, ← hg]; exact commutator_mem_commutator (mul_mem ma ma) m3
  have A25 : A ≤ closure (((closure ({x2, u, m} : Set G) : Subgroup G) : Set G) ∪ {w}) := by
    obtain ⟨m1, m2, m3⟩ := mem_closure_triple x2 u m
    have ma : a ∈ closure ({x2, u, m} : Set G) := by have := inv_mem m2; rwa [eu, inv_inv, ← eu] at this
    refine le_closure_union_singleton_of_generators_mem hS fun C hC hn => ⟨?_, hn, hC ma, ?_⟩
    · have : x = (a * a)⁻¹ * x2⁻¹ := by rw [h2, hg]; group
      rw [this]; exact hC (mul_mem (inv_mem (mul_mem ma ma)) (inv_mem m1))
    · rw [eB]; exact mul_mem (mul_mem (mul_mem (hC (mul_mem ma ma)) (inv_mem hn)) (inv_mem (hC (commutator_le_self _ k25)))) (hC m3)
  have k35 : k ∈ ⁅closure ({w, a, m} : Set G), closure ({w, a, m} : Set G)⁆ := by
    obtain ⟨m1, m2, m3⟩ := mem_closure_triple w a m
    rw [← kgm, ← hg]; exact commutator_mem_commutator (mul_mem m2 m2) m3
  have A35 : A ≤ closure (((closure ({w, a, m} : Set G) : Subgroup G) : Set G) ∪ {x}) := by
    obtain ⟨m1, m2, m3⟩ := mem_closure_triple w a m
    refine le_closure_union_singleton_of_generators_mem hS fun C hC hn => ⟨hn, hC m1, hC m2, ?_⟩
    rw [eB]; exact hC (mul_mem (mul_mem (mul_mem (mul_mem m2 m2) (inv_mem m1)) (inv_mem (commutator_le_self _ k35))) m3)
  have D25 := commutator_eq_of_le_closure_union_singleton J25A hw A25 k25 wk
  have D35 := commutator_eq_of_le_closure_union_singleton J35A hx A35 k35 xk
  have nA : ∀ y ∈ A, y ∈ normalizer ((⁅A, A⁆ : Subgroup G) : Set G) := by
    intro y hy
    refine mem_normalizer_of_commutator_eq (J := A) (K := A) rfl rfl fun e => ⟨fun he => mul_mem (mul_mem (inv_mem hy) he) hy, fun he => ?_⟩
    have : e = y * (y⁻¹ * e * y) * y⁻¹ := by group
    rw [this]; exact mul_mem (mul_mem hy he) (inv_mem hy)
  have nt := mem_normalizer_of_commutator_eq D15 D45 ht0
  have nj := mem_normalizer_of_commutator_eq D25 D25 hj0
  have nj' := mem_normalizer_of_commutator_eq D35 D35 hk0
  have ns : s ∈ normalizer ((⁅A, A⁆ : Subgroup G) : Set G) := by
    rcases hK1 with h | h
    · have : s = g5 * j' * g6 * t⁻¹ * g₄ := by rw [h]; group
      rw [this]; exact mul_mem (mul_mem (mul_mem (mul_mem (nA _ hg5) nj') (nA _ hg6)) (inv_mem nt)) (nA _ hg₄)
    · have : s = g5 * j'⁻¹ * g6 * t⁻¹ * g₄ := by rw [h]; group
      rw [this]; exact mul_mem (mul_mem (mul_mem (mul_mem (nA _ hg5) (inv_mem nj')) (nA _ hg6)) (inv_mem nt)) (nA _ hg₄)
  have nz : z ∈ normalizer ((⁅A, A⁆ : Subgroup G) : Set G) := by
    rcases hK2 with h | h <;> rw [h]
    · exact mul_mem (mul_mem (mul_mem (mul_mem (nA _ hg7) nj) (nA _ hg8)) nt) (nA _ hg9)
    · exact mul_mem (mul_mem (mul_mem (mul_mem (nA _ hg7) (inv_mem nj)) (nA _ hg8)) nt) (nA _ hg9)
  haveI hN : (⁅A, A⁆ : Subgroup G).Normal := by
    rw [← normalizer_eq_top_iff, eq_top_iff, ← hgen, closure_le]
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with h | h | h | h | h | h | h | h | h <;> rw [h] <;>
      first | exact nA _ ha | exact nA _ hbA | exact nA _ hx | exact nA _ hx2 | exact nA _ hw | assumption
  obtain ⟨π, hπ⟩ : ∃ π : G →* G ⧸ (⁅A, A⁆ : Subgroup G), π = QuotientGroup.mk' _ := ⟨_, rfl⟩
  have πone : ∀ y, π y = 1 ↔ y ∈ (⁅A, A⁆ : Subgroup G) := by intro y; rw [hπ]; exact QuotientGroup.eq_one_iff y
  have πsurj : ∀ Y, ∃ y, π y = Y := by rw [hπ]; exact QuotientGroup.mk'_surjective _
  have cπ : ∀ y ∈ A, ∀ y' ∈ A, Commute (π y) (π y') := by
    intro y hy y' hy'
    rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement, πone]
    exact commutator_mem_commutator hy hy'
  have simπ : ∀ {J : Subgroup G} {y y' : G}, J ≤ A → y' ∈ A → IsConjBy J y y' → π y = π y' := by
    rintro J y y' hJ hy' ⟨h, hh, rfl⟩
    rw [map_mul, map_mul, map_inv, mul_assoc, (cπ _ hy' _ (hJ hh)).eq]; group
  have πk : π k = 1 := by rw [πone, ← kwx]; exact commutator_mem_commutator hw hx
  have πg : π g = π a * π a := by rw [← hg, map_mul]
  have qXW := cπ _ hx _ hw
  have qXA := cπ _ hx _ ha
  have qXB := cπ _ hx _ hB
  have qwa := cπ _ hw _ ha
  have qWB := cπ _ hw _ hB
  have qAB := cπ _ ha _ hB
  obtain ⟨X, eX⟩ : ∃ X, π x = X := ⟨_, rfl⟩
  obtain ⟨W, eW⟩ : ∃ W, π w = W := ⟨_, rfl⟩
  obtain ⟨Aa, eA⟩ : ∃ W, π a = W := ⟨_, rfl⟩
  obtain ⟨Bb, eBb⟩ : ∃ W, π B = W := ⟨_, rfl⟩
  clear eB
  have eB := eBb
  rw [eX, eW] at qXW; rw [eX, eA] at qXA; rw [eX, eB] at qXB; rw [eW, eA] at qwa; rw [eW, eB] at qWB; rw [eA, eB] at qAB
  have p2 : π x2 = (π x)⁻¹ * π u * π u := by rw [h2, eu]; (apply mul_right_cancel (b := π s); simp only [map_mul, map_inv, πk, πg, eX, eW, eA, eB, mul_assoc, mul_inv_rev, inv_inv, one_mul, mul_one, inv_one, mul_inv_cancel_left, inv_mul_cancel_left, mul_left_comm_of_commute qXW, mul_left_comm_of_commute qXW.inv_left, mul_left_comm_of_commute qXW.inv_right, mul_left_comm_of_commute qXW.inv_inv, mul_left_comm_of_commute qXA, mul_left_comm_of_commute qXA.inv_left, mul_left_comm_of_commute qXA.inv_right, mul_left_comm_of_commute qXA.inv_inv, mul_left_comm_of_commute qXB, mul_left_comm_of_commute qXB.inv_left, mul_left_comm_of_commute qXB.inv_right, mul_left_comm_of_commute qXB.inv_inv, mul_left_comm_of_commute qwa, mul_left_comm_of_commute qwa.inv_left, mul_left_comm_of_commute qwa.inv_right, mul_left_comm_of_commute qwa.inv_inv, mul_left_comm_of_commute qWB, mul_left_comm_of_commute qWB.inv_left, mul_left_comm_of_commute qWB.inv_right, mul_left_comm_of_commute qWB.inv_inv, mul_left_comm_of_commute qAB, mul_left_comm_of_commute qAB.inv_left, mul_left_comm_of_commute qAB.inv_right, mul_left_comm_of_commute qAB.inv_inv])
  have p3 : π w = (π q)⁻¹ * (π u)⁻¹ * (π u)⁻¹ := by rw [eq, eu]; (apply mul_right_cancel (b := π s); simp only [map_mul, map_inv, πk, πg, eX, eW, eA, eB, mul_assoc, mul_inv_rev, inv_inv, one_mul, mul_one, inv_one, mul_inv_cancel_left, inv_mul_cancel_left, mul_left_comm_of_commute qXW, mul_left_comm_of_commute qXW.inv_left, mul_left_comm_of_commute qXW.inv_right, mul_left_comm_of_commute qXW.inv_inv, mul_left_comm_of_commute qXA, mul_left_comm_of_commute qXA.inv_left, mul_left_comm_of_commute qXA.inv_right, mul_left_comm_of_commute qXA.inv_inv, mul_left_comm_of_commute qXB, mul_left_comm_of_commute qXB.inv_left, mul_left_comm_of_commute qXB.inv_right, mul_left_comm_of_commute qXB.inv_inv, mul_left_comm_of_commute qwa, mul_left_comm_of_commute qwa.inv_left, mul_left_comm_of_commute qwa.inv_right, mul_left_comm_of_commute qwa.inv_inv, mul_left_comm_of_commute qWB, mul_left_comm_of_commute qWB.inv_left, mul_left_comm_of_commute qWB.inv_right, mul_left_comm_of_commute qWB.inv_inv, mul_left_comm_of_commute qAB, mul_left_comm_of_commute qAB.inv_left, mul_left_comm_of_commute qAB.inv_right, mul_left_comm_of_commute qAB.inv_inv])
  have pb : π b = π x * π q * π m := by rw [hb, eq, em]; (apply mul_right_cancel (b := π s); simp only [map_mul, map_inv, πk, πg, eX, eW, eA, eB, mul_assoc, mul_inv_rev, inv_inv, one_mul, mul_one, inv_one, mul_inv_cancel_left, inv_mul_cancel_left, mul_left_comm_of_commute qXW, mul_left_comm_of_commute qXW.inv_left, mul_left_comm_of_commute qXW.inv_right, mul_left_comm_of_commute qXW.inv_inv, mul_left_comm_of_commute qXA, mul_left_comm_of_commute qXA.inv_left, mul_left_comm_of_commute qXA.inv_right, mul_left_comm_of_commute qXA.inv_inv, mul_left_comm_of_commute qXB, mul_left_comm_of_commute qXB.inv_left, mul_left_comm_of_commute qXB.inv_right, mul_left_comm_of_commute qXB.inv_inv, mul_left_comm_of_commute qwa, mul_left_comm_of_commute qwa.inv_left, mul_left_comm_of_commute qwa.inv_right, mul_left_comm_of_commute qwa.inv_inv, mul_left_comm_of_commute qWB, mul_left_comm_of_commute qWB.inv_left, mul_left_comm_of_commute qWB.inv_right, mul_left_comm_of_commute qWB.inv_inv, mul_left_comm_of_commute qAB, mul_left_comm_of_commute qAB.inv_left, mul_left_comm_of_commute qAB.inv_right, mul_left_comm_of_commute qAB.inv_inv])
  have pv : π v = (π q)⁻¹ * (π m)⁻¹ * (π u)⁻¹ := by rw [ev, eq, em, eu]; (apply mul_right_cancel (b := π s); simp only [map_mul, map_inv, πk, πg, eX, eW, eA, eB, mul_assoc, mul_inv_rev, inv_inv, one_mul, mul_one, inv_one, mul_inv_cancel_left, inv_mul_cancel_left, mul_left_comm_of_commute qXW, mul_left_comm_of_commute qXW.inv_left, mul_left_comm_of_commute qXW.inv_right, mul_left_comm_of_commute qXW.inv_inv, mul_left_comm_of_commute qXA, mul_left_comm_of_commute qXA.inv_left, mul_left_comm_of_commute qXA.inv_right, mul_left_comm_of_commute qXA.inv_inv, mul_left_comm_of_commute qXB, mul_left_comm_of_commute qXB.inv_left, mul_left_comm_of_commute qXB.inv_right, mul_left_comm_of_commute qXB.inv_inv, mul_left_comm_of_commute qwa, mul_left_comm_of_commute qwa.inv_left, mul_left_comm_of_commute qwa.inv_right, mul_left_comm_of_commute qwa.inv_inv, mul_left_comm_of_commute qWB, mul_left_comm_of_commute qWB.inv_left, mul_left_comm_of_commute qWB.inv_right, mul_left_comm_of_commute qWB.inv_inv, mul_left_comm_of_commute qAB, mul_left_comm_of_commute qAB.inv_left, mul_left_comm_of_commute qAB.inv_right, mul_left_comm_of_commute qAB.inv_inv])
  have pa : π a = (π u)⁻¹ := by rw [eu]; simp
  have pB : π B = π q * π m := by rw [eq, em]; (apply mul_right_cancel (b := π s); simp only [map_mul, map_inv, πk, πg, eX, eW, eA, eB, mul_assoc, mul_inv_rev, inv_inv, one_mul, mul_one, inv_one, mul_inv_cancel_left, inv_mul_cancel_left, mul_left_comm_of_commute qXW, mul_left_comm_of_commute qXW.inv_left, mul_left_comm_of_commute qXW.inv_right, mul_left_comm_of_commute qXW.inv_inv, mul_left_comm_of_commute qXA, mul_left_comm_of_commute qXA.inv_left, mul_left_comm_of_commute qXA.inv_right, mul_left_comm_of_commute qXA.inv_inv, mul_left_comm_of_commute qXB, mul_left_comm_of_commute qXB.inv_left, mul_left_comm_of_commute qXB.inv_right, mul_left_comm_of_commute qXB.inv_inv, mul_left_comm_of_commute qwa, mul_left_comm_of_commute qwa.inv_left, mul_left_comm_of_commute qwa.inv_right, mul_left_comm_of_commute qwa.inv_inv, mul_left_comm_of_commute qWB, mul_left_comm_of_commute qWB.inv_left, mul_left_comm_of_commute qWB.inv_right, mul_left_comm_of_commute qWB.inv_inv, mul_left_comm_of_commute qAB, mul_left_comm_of_commute qAB.inv_left, mul_left_comm_of_commute qAB.inv_right, mul_left_comm_of_commute qAB.inv_inv])
  have memC : ∀ y ∈ A, π y ∈ closure ({π x, π q, π u, π m} : Set (G ⧸ (⁅A, A⁆ : Subgroup G))) := by
    have m1 : π x ∈ closure ({π x, π q, π u, π m} : Set (G ⧸ (⁅A, A⁆ : Subgroup G))) := subset_closure (by simp)
    have m2 : π q ∈ closure ({π x, π q, π u, π m} : Set (G ⧸ (⁅A, A⁆ : Subgroup G))) := subset_closure (by simp)
    have m3 : π u ∈ closure ({π x, π q, π u, π m} : Set (G ⧸ (⁅A, A⁆ : Subgroup G))) := subset_closure (by simp)
    have m4 : π m ∈ closure ({π x, π q, π u, π m} : Set (G ⧸ (⁅A, A⁆ : Subgroup G))) := subset_closure (by simp)
    intro y hy
    have : closure {x, w, a, B} ≤ comap π (closure ({π x, π q, π u, π m} : Set (G ⧸ (⁅A, A⁆ : Subgroup G)))) := by
      rw [closure_le]
      refine forall_mem_quadruple (P := fun y => y ∈ comap π (closure ({π x, π q, π u, π m} : Set (G ⧸ (⁅A, A⁆ : Subgroup G))))) ?_ ?_ ?_ ?_ <;> rw [mem_comap]
      · exact m1
      · rw [p3]; exact mul_mem (mul_mem (inv_mem m2) (inv_mem m3)) (inv_mem m3)
      · rw [pa]; exact inv_mem m3
      · rw [pB]; exact mul_mem m2 m4
    exact this (hS hy)
  have qs1 : (π s)⁻¹ * π m * π s = (π q)⁻¹ * (π m)⁻¹ * (π u)⁻¹ := by
    have := simπ le_rfl hv hs1; rw [map_mul, map_mul, map_inv] at this; rw [this, pv]
  have qs2 : (π s)⁻¹ * ((π x)⁻¹ * π u * π u) * π s = ((π q)⁻¹ * (π u)⁻¹ * (π u)⁻¹)⁻¹ := by
    have := simπ le_rfl (inv_mem hw) hs2; rw [map_mul, map_mul, map_inv, map_inv, p2, p3] at this; exact this
  have qs3 : (π s)⁻¹ * ((π q)⁻¹ * (π u)⁻¹ * (π u)⁻¹) * π s =
      (π x)⁻¹ * ((π q)⁻¹ * (π m)⁻¹ * (π u)⁻¹) * ((π q)⁻¹ * (π m)⁻¹ * (π u)⁻¹) := by
    have := simπ le_rfl (inv_mem hx) hs3
    simp only [map_mul, map_inv] at this
    rw [← this, ← qs1, p3]; group
  have qt1 : (π t)⁻¹ * π x * π t = (π q)⁻¹ := by
    have := simπ le_rfl (inv_mem hq) ht1; simpa only [map_mul, map_inv] using this
  have qt2 : (π t)⁻¹ * (π x * π q * π m) * π t = π x * π q * π m := by
    have := simπ le_rfl hbA ht2; rw [map_mul, map_mul, map_inv, pb] at this; exact this
  have qt3 : (π t)⁻¹ * π u * π t = π u * (π x * π q * π m)⁻¹ := by
    have h1 := simπ le_rfl hy45 ht3
    simp only [map_mul, map_inv] at h1
    have : (π t)⁻¹ * π u * π t = ((π t)⁻¹ * (π u * (π x)⁻¹) * π t) * ((π t)⁻¹ * π x * π t) := by group
    rw [this, h1, qt1, ey45, eq, eu, em]; (apply mul_right_cancel (b := π s); simp only [map_mul, map_inv, πk, πg, eX, eW, eA, eB, mul_assoc, mul_inv_rev, inv_inv, one_mul, mul_one, inv_one, mul_inv_cancel_left, inv_mul_cancel_left, mul_left_comm_of_commute qXW, mul_left_comm_of_commute qXW.inv_left, mul_left_comm_of_commute qXW.inv_right, mul_left_comm_of_commute qXW.inv_inv, mul_left_comm_of_commute qXA, mul_left_comm_of_commute qXA.inv_left, mul_left_comm_of_commute qXA.inv_right, mul_left_comm_of_commute qXA.inv_inv, mul_left_comm_of_commute qXB, mul_left_comm_of_commute qXB.inv_left, mul_left_comm_of_commute qXB.inv_right, mul_left_comm_of_commute qXB.inv_inv, mul_left_comm_of_commute qwa, mul_left_comm_of_commute qwa.inv_left, mul_left_comm_of_commute qwa.inv_right, mul_left_comm_of_commute qwa.inv_inv, mul_left_comm_of_commute qWB, mul_left_comm_of_commute qWB.inv_left, mul_left_comm_of_commute qWB.inv_right, mul_left_comm_of_commute qWB.inv_inv, mul_left_comm_of_commute qAB, mul_left_comm_of_commute qAB.inv_left, mul_left_comm_of_commute qAB.inv_right, mul_left_comm_of_commute qAB.inv_inv])
  have qjj : π j * π j = (π x)⁻¹ * π u * π u ∨ π j * π j = ((π x)⁻¹ * π u * π u)⁻¹ := by
    rcases hjj with h | h
    · left; rw [← map_mul, h, p2]
    · right; rw [← map_mul, h, map_inv, p2]
  have qj1 : (π j)⁻¹ * ((π x)⁻¹ * π u * π u) * π j = (π x)⁻¹ * π u * π u := by
    rcases qjj with h | h
    · rw [← h]; group
    · rw [← inv_inv ((π x)⁻¹ * π u * π u), ← h]; group
  have qj2 : (π j)⁻¹ * π u * π j = π u * π m := by
    have h1 := simπ J25A (mul_mem (inv_mem hy25) hx2) hj2
    simp only [map_mul, map_inv] at h1
    rw [h1, ey25, h2, eu, em]; (apply mul_right_cancel (b := π s); simp only [map_mul, map_inv, πk, πg, eX, eW, eA, eB, mul_assoc, mul_inv_rev, inv_inv, one_mul, mul_one, inv_one, mul_inv_cancel_left, inv_mul_cancel_left, mul_left_comm_of_commute qXW, mul_left_comm_of_commute qXW.inv_left, mul_left_comm_of_commute qXW.inv_right, mul_left_comm_of_commute qXW.inv_inv, mul_left_comm_of_commute qXA, mul_left_comm_of_commute qXA.inv_left, mul_left_comm_of_commute qXA.inv_right, mul_left_comm_of_commute qXA.inv_inv, mul_left_comm_of_commute qXB, mul_left_comm_of_commute qXB.inv_left, mul_left_comm_of_commute qXB.inv_right, mul_left_comm_of_commute qXB.inv_inv, mul_left_comm_of_commute qwa, mul_left_comm_of_commute qwa.inv_left, mul_left_comm_of_commute qwa.inv_right, mul_left_comm_of_commute qwa.inv_inv, mul_left_comm_of_commute qWB, mul_left_comm_of_commute qWB.inv_left, mul_left_comm_of_commute qWB.inv_right, mul_left_comm_of_commute qWB.inv_inv, mul_left_comm_of_commute qAB, mul_left_comm_of_commute qAB.inv_left, mul_left_comm_of_commute qAB.inv_right, mul_left_comm_of_commute qAB.inv_inv])
  have qj3 : (π j)⁻¹ * π m * π j = (π m)⁻¹ := by
    have h1 := simπ le_rfl (mul_mem (inv_mem hu) hx2) hj3
    simp only [map_mul, map_inv] at h1
    have e0 : π m = (π u)⁻¹ * (π y25)⁻¹ * ((π x)⁻¹ * π u * π u) := by rw [ey25, eu, em]; (apply mul_right_cancel (b := π s); simp only [map_mul, map_inv, πk, πg, eX, eW, eA, eB, mul_assoc, mul_inv_rev, inv_inv, one_mul, mul_one, inv_one, mul_inv_cancel_left, inv_mul_cancel_left, mul_left_comm_of_commute qXW, mul_left_comm_of_commute qXW.inv_left, mul_left_comm_of_commute qXW.inv_right, mul_left_comm_of_commute qXW.inv_inv, mul_left_comm_of_commute qXA, mul_left_comm_of_commute qXA.inv_left, mul_left_comm_of_commute qXA.inv_right, mul_left_comm_of_commute qXA.inv_inv, mul_left_comm_of_commute qXB, mul_left_comm_of_commute qXB.inv_left, mul_left_comm_of_commute qXB.inv_right, mul_left_comm_of_commute qXB.inv_inv, mul_left_comm_of_commute qwa, mul_left_comm_of_commute qwa.inv_left, mul_left_comm_of_commute qwa.inv_right, mul_left_comm_of_commute qwa.inv_inv, mul_left_comm_of_commute qWB, mul_left_comm_of_commute qWB.inv_left, mul_left_comm_of_commute qWB.inv_right, mul_left_comm_of_commute qWB.inv_inv, mul_left_comm_of_commute qAB, mul_left_comm_of_commute qAB.inv_left, mul_left_comm_of_commute qAB.inv_right, mul_left_comm_of_commute qAB.inv_inv])
    have : (π j)⁻¹ * π m * π j = ((π j)⁻¹ * π u * π j)⁻¹ * ((π j)⁻¹ * π y25 * π j)⁻¹ * ((π j)⁻¹ * ((π x)⁻¹ * π u * π u) * π j) := by
      rw [e0]; group
    rw [this, h1, qj1, qj2, h2, eu, em]; (apply mul_right_cancel (b := π s); simp only [map_mul, map_inv, πk, πg, eX, eW, eA, eB, mul_assoc, mul_inv_rev, inv_inv, one_mul, mul_one, inv_one, mul_inv_cancel_left, inv_mul_cancel_left, mul_left_comm_of_commute qXW, mul_left_comm_of_commute qXW.inv_left, mul_left_comm_of_commute qXW.inv_right, mul_left_comm_of_commute qXW.inv_inv, mul_left_comm_of_commute qXA, mul_left_comm_of_commute qXA.inv_left, mul_left_comm_of_commute qXA.inv_right, mul_left_comm_of_commute qXA.inv_inv, mul_left_comm_of_commute qXB, mul_left_comm_of_commute qXB.inv_left, mul_left_comm_of_commute qXB.inv_right, mul_left_comm_of_commute qXB.inv_inv, mul_left_comm_of_commute qwa, mul_left_comm_of_commute qwa.inv_left, mul_left_comm_of_commute qwa.inv_right, mul_left_comm_of_commute qwa.inv_inv, mul_left_comm_of_commute qWB, mul_left_comm_of_commute qWB.inv_left, mul_left_comm_of_commute qWB.inv_right, mul_left_comm_of_commute qWB.inv_inv, mul_left_comm_of_commute qAB, mul_left_comm_of_commute qAB.inv_left, mul_left_comm_of_commute qAB.inv_right, mul_left_comm_of_commute qAB.inv_inv])
  have qk1 : (π j')⁻¹ * ((π q)⁻¹ * (π u)⁻¹ * (π u)⁻¹) * π j' = (π q)⁻¹ * (π u)⁻¹ * (π u)⁻¹ := by
    have := simπ le_rfl hw hk1; rw [map_mul, map_mul, map_inv, p3] at this; exact this
  have qk2 : (π j')⁻¹ * π u * π j' = π m * ((π q)⁻¹ * (π u)⁻¹ * (π u)⁻¹)⁻¹ := by
    have h1 := simπ J35A (mul_mem hm (inv_mem hw)) hk2
    rw [← eu] at h1
    simp only [map_mul, map_inv] at h1
    rw [h1, p3]
  have qk3 : (π j')⁻¹ * π m * π j' = π u * ((π q)⁻¹ * (π u)⁻¹ * (π u)⁻¹) := by
    have h1 := simπ le_rfl (mul_mem ha (inv_mem hw)) hk3
    simp only [map_mul, map_inv] at h1
    have : (π j')⁻¹ * π m * π j' = ((π j')⁻¹ * (π m)⁻¹ * π j')⁻¹ := by group
    rw [this, h1, eq, eu]; (apply mul_right_cancel (b := π s); simp only [map_mul, map_inv, πk, πg, eX, eW, eA, eB, mul_assoc, mul_inv_rev, inv_inv, one_mul, mul_one, inv_one, mul_inv_cancel_left, inv_mul_cancel_left, mul_left_comm_of_commute qXW, mul_left_comm_of_commute qXW.inv_left, mul_left_comm_of_commute qXW.inv_right, mul_left_comm_of_commute qXW.inv_inv, mul_left_comm_of_commute qXA, mul_left_comm_of_commute qXA.inv_left, mul_left_comm_of_commute qXA.inv_right, mul_left_comm_of_commute qXA.inv_inv, mul_left_comm_of_commute qXB, mul_left_comm_of_commute qXB.inv_left, mul_left_comm_of_commute qXB.inv_right, mul_left_comm_of_commute qXB.inv_inv, mul_left_comm_of_commute qwa, mul_left_comm_of_commute qwa.inv_left, mul_left_comm_of_commute qwa.inv_right, mul_left_comm_of_commute qwa.inv_inv, mul_left_comm_of_commute qWB, mul_left_comm_of_commute qWB.inv_left, mul_left_comm_of_commute qWB.inv_right, mul_left_comm_of_commute qWB.inv_inv, mul_left_comm_of_commute qAB, mul_left_comm_of_commute qAB.inv_left, mul_left_comm_of_commute qAB.inv_right, mul_left_comm_of_commute qAB.inv_inv])
  have qJ0 : π j' = π g1 * (π s)⁻¹ * π g2 * π j * (π g2)⁻¹ * π s * (π g1)⁻¹ := by
    rw [hJ0]; simp only [map_mul, map_inv]
  have jjC : π j * π j ∈ closure ({π x, π q, π u, π m} : Set (G ⧸ (⁅A, A⁆ : Subgroup G))) := by
    rcases hjj with h | h <;> rw [← map_mul, h]
    · exact memC _ hx2
    · exact memC _ (inv_mem hx2)
  have kkC : π j' * π j' ∈ closure ({π x, π q, π u, π m} : Set (G ⧸ (⁅A, A⁆ : Subgroup G))) := by
    have e : π j' * π j' = π g1 * ((π s)⁻¹ * (π g2 * (π j * π j) * (π g2)⁻¹) * π s) * (π g1)⁻¹ := by rw [qJ0]; group
    have c2 := cπ _ hg2 _ hx2
    have hs' : (π s)⁻¹ * π x2 * π s = (π w)⁻¹ := by rw [p2, p3]; exact qs2
    rw [e]
    refine mul_mem (mul_mem (memC _ hg1) ?_) (inv_mem (memC _ hg1))
    rcases hjj with h | h <;> rw [← map_mul, h]
    · rw [c2.eq, mul_inv_cancel_right, hs']; exact inv_mem (memC _ hw)
    · rw [map_inv, c2.inv_right.eq, mul_inv_cancel_right]
      have : (π s)⁻¹ * (π x2)⁻¹ * π s = ((π s)⁻¹ * π x2 * π s)⁻¹ := by group
      rw [this, hs', inv_inv]; exact memC _ hw
  obtain ⟨G5, hG5, qK1⟩ : ∃ G5 ∈ closure ({π x, π q, π u, π m} : Set (G ⧸ (⁅A, A⁆ : Subgroup G))),
      π t = π g₄ * (π s)⁻¹ * G5 * π j' * π g6 := by
    rcases hK1 with h | h
    · exact ⟨π g5, memC _ hg5, by rw [h]; simp only [map_mul, map_inv]⟩
    · refine ⟨π g5 * (π j' * π j')⁻¹, mul_mem (memC _ hg5) (inv_mem kkC), ?_⟩
      rw [h]; simp only [map_mul, map_inv]; group
  obtain ⟨G7, hG7, qK2⟩ : ∃ G7 ∈ closure ({π x, π q, π u, π m} : Set (G ⧸ (⁅A, A⁆ : Subgroup G))),
      π z = G7 * π j * π g8 * π t * π g9 := by
    rcases hK2 with h | h
    · exact ⟨π g7, memC _ hg7, by rw [h]; simp only [map_mul, map_inv]⟩
    · refine ⟨π g7 * (π j * π j)⁻¹, mul_mem (memC _ hg7) (inv_mem jjC), ?_⟩
      rw [h]; simp only [map_mul, map_inv]; group
  have qZ1 : π z * (π g16 * (π s)⁻¹ * π g15 * π s * (π g16)⁻¹) * π z =
      π g11 * (π s)⁻¹ * π g12 * π t * π g13 * π s * π g14 := by
    have := congrArg π hZ1; simpa only [map_mul, map_inv] using this
  have qgen : closure ({π x, π q, π u, π m, π s, π t, π j, π z} : Set (G ⧸ (⁅A, A⁆ : Subgroup G))) = ⊤ := by
    rw [eq_top_iff]
    intro Y _
    obtain ⟨y, rfl⟩ := πsurj Y
    have sub : closure ({π x, π q, π u, π m} : Set (G ⧸ (⁅A, A⁆ : Subgroup G))) ≤ closure {π x, π q, π u, π m, π s, π t, π j, π z} := by
      apply closure_mono; intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy ⊢
      tauto
    have : (⊤ : Subgroup G) ≤ comap π (closure {π x, π q, π u, π m, π s, π t, π j, π z}) := by
      rw [← hgen, closure_le]
      intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rw [SetLike.mem_coe, mem_comap]
      rcases hy with h | h | h | h | h | h | h | h | h <;> rw [h] <;>
        first | exact sub (memC _ ha) | exact sub (memC _ hbA) | exact sub (memC _ hx) | exact sub (memC _ hx2) | exact sub (memC _ hw) | exact subset_closure (by simp)
    exact this (mem_top y)
  obtain ⟨cyc, fm, fp, fq, -⟩ := forall_mem_zpowers_of_commuting_relations (π x) (π q) (π u) (π m) (π s) (π t) (π j) (π j') (π z) (π g1) (π g2) (π g₄) G5 (π g6) G7 (π g8) (π g9)
    (π g11) (π g12) (π g13) (π g14) (π g15) (π g16) (cπ _ hx _ hq) (cπ _ hx _ hm) (cπ _ hx _ hu) (cπ _ hq _ hm) (cπ _ hq _ hu) (cπ _ hm _ hu)
    (memC _ hg1) (memC _ hg2) (memC _ hg₄) hG5 (memC _ hg6) hG7 (memC _ hg8) (memC _ hg9) (memC _ hg11) (memC _ hg12) (memC _ hg13)
    (memC _ hg14) (memC _ hg15) (memC _ hg16) qs1 qs2 qs3 qt1 qt2 qt3 qj1 qj2 qj3 qjj qk1 qk2 qk3 qJ0 qK1 qK2 qZ1 qgen
  have uuZ : u * u ∈ secondCenterOfSubgroup A := by
    have : u * u = g⁻¹ := by rw [eu, ← hg]; group
    rw [this]; exact inv_mem gZ
  obtain ⟨h25, hh25, e25⟩ := hj2
  have F25 := mul_self_mem_secondCenterOfSubgroup_of_conj J25A wZ A25 (mul_mem (inv_mem hy25) hx2) hj0 hh25 e25 uuZ
  obtain ⟨h35, hh35, e35⟩ := hk2
  have F35 := mul_self_mem_secondCenterOfSubgroup_of_conj J35A xZ A35 (mul_mem hm (inv_mem hw)) hk0 hh35 e35 (eu ▸ uuZ)
  have BBZ : B * B ∈ secondCenterOfSubgroup A := by
    have : B * B = g * g * k⁻¹ * k⁻¹ * k⁻¹ * (m * w⁻¹ * (m * w⁻¹)) := by rw [em]; (apply mul_right_cancel (b := s); simp only [commutatorElement_def, mul_assoc, mul_inv_rev, inv_inv, one_mul, mul_one, inv_one, mul_inv_cancel_left, inv_mul_cancel_left, mul_left_comm_of_commute ckx, mul_left_comm_of_commute ckx.inv_left, mul_left_comm_of_commute ckx.inv_right, mul_left_comm_of_commute ckx.inv_inv, mul_left_comm_of_commute ckw, mul_left_comm_of_commute ckw.inv_left, mul_left_comm_of_commute ckw.inv_right, mul_left_comm_of_commute ckw.inv_inv, mul_left_comm_of_commute cka, mul_left_comm_of_commute cka.inv_left, mul_left_comm_of_commute cka.inv_right, mul_left_comm_of_commute cka.inv_inv, mul_left_comm_of_commute ckB, mul_left_comm_of_commute ckB.inv_left, mul_left_comm_of_commute ckB.inv_right, mul_left_comm_of_commute ckB.inv_inv, mul_left_comm_of_commute ckg, mul_left_comm_of_commute ckg.inv_left, mul_left_comm_of_commute ckg.inv_right, mul_left_comm_of_commute ckg.inv_inv, mul_left_comm_of_commute cxa, mul_left_comm_of_commute cxa.inv_left, mul_left_comm_of_commute cxa.inv_right, mul_left_comm_of_commute cxa.inv_inv, mul_left_comm_of_commute cxB, mul_left_comm_of_commute cxB.inv_left, mul_left_comm_of_commute cxB.inv_right, mul_left_comm_of_commute cxB.inv_inv, mul_left_comm_of_commute cxg, mul_left_comm_of_commute cxg.inv_left, mul_left_comm_of_commute cxg.inv_right, mul_left_comm_of_commute cxg.inv_inv, mul_left_comm_of_commute cwa, mul_left_comm_of_commute cwa.inv_left, mul_left_comm_of_commute cwa.inv_right, mul_left_comm_of_commute cwa.inv_inv, mul_left_comm_of_commute cwB, mul_left_comm_of_commute cwB.inv_left, mul_left_comm_of_commute cwB.inv_right, mul_left_comm_of_commute cwB.inv_inv, mul_left_comm_of_commute cwg, mul_left_comm_of_commute cwg.inv_left, mul_left_comm_of_commute cwg.inv_right, mul_left_comm_of_commute cwg.inv_inv, mul_left_comm_of_commute cga, mul_left_comm_of_commute cga.inv_left, mul_left_comm_of_commute cga.inv_right, mul_left_comm_of_commute cga.inv_inv, wx.1, wx.2.1, wx.2.2.1, wx.2.2.2, Bg.1, Bg.2.1, Bg.2.2.1, Bg.2.2.2, aa, ai])
    rw [this]; exact mul_mem (mul_mem (mul_mem (mul_mem (mul_mem gZ gZ) (inv_mem kZt)) (inv_mem kZt)) (inv_mem kZt)) F35
  have aBZ : a⁻¹ * B * (a⁻¹ * B) ∈ secondCenterOfSubgroup A := by
    have : a⁻¹ * B * (a⁻¹ * B) = g * g * k⁻¹ * k⁻¹ * k⁻¹ * w⁻¹ * w⁻¹ * (y25⁻¹ * x2 * (y25⁻¹ * x2)) := by rw [ey25, h2]; (apply mul_right_cancel (b := s); simp only [commutatorElement_def, mul_assoc, mul_inv_rev, inv_inv, one_mul, mul_one, inv_one, mul_inv_cancel_left, inv_mul_cancel_left, mul_left_comm_of_commute ckx, mul_left_comm_of_commute ckx.inv_left, mul_left_comm_of_commute ckx.inv_right, mul_left_comm_of_commute ckx.inv_inv, mul_left_comm_of_commute ckw, mul_left_comm_of_commute ckw.inv_left, mul_left_comm_of_commute ckw.inv_right, mul_left_comm_of_commute ckw.inv_inv, mul_left_comm_of_commute cka, mul_left_comm_of_commute cka.inv_left, mul_left_comm_of_commute cka.inv_right, mul_left_comm_of_commute cka.inv_inv, mul_left_comm_of_commute ckB, mul_left_comm_of_commute ckB.inv_left, mul_left_comm_of_commute ckB.inv_right, mul_left_comm_of_commute ckB.inv_inv, mul_left_comm_of_commute ckg, mul_left_comm_of_commute ckg.inv_left, mul_left_comm_of_commute ckg.inv_right, mul_left_comm_of_commute ckg.inv_inv, mul_left_comm_of_commute cxa, mul_left_comm_of_commute cxa.inv_left, mul_left_comm_of_commute cxa.inv_right, mul_left_comm_of_commute cxa.inv_inv, mul_left_comm_of_commute cxB, mul_left_comm_of_commute cxB.inv_left, mul_left_comm_of_commute cxB.inv_right, mul_left_comm_of_commute cxB.inv_inv, mul_left_comm_of_commute cxg, mul_left_comm_of_commute cxg.inv_left, mul_left_comm_of_commute cxg.inv_right, mul_left_comm_of_commute cxg.inv_inv, mul_left_comm_of_commute cwa, mul_left_comm_of_commute cwa.inv_left, mul_left_comm_of_commute cwa.inv_right, mul_left_comm_of_commute cwa.inv_inv, mul_left_comm_of_commute cwB, mul_left_comm_of_commute cwB.inv_left, mul_left_comm_of_commute cwB.inv_right, mul_left_comm_of_commute cwB.inv_inv, mul_left_comm_of_commute cwg, mul_left_comm_of_commute cwg.inv_left, mul_left_comm_of_commute cwg.inv_right, mul_left_comm_of_commute cwg.inv_inv, mul_left_comm_of_commute cga, mul_left_comm_of_commute cga.inv_left, mul_left_comm_of_commute cga.inv_right, mul_left_comm_of_commute cga.inv_inv, wx.1, wx.2.1, wx.2.2.1, wx.2.2.2, Bg.1, Bg.2.1, Bg.2.2.1, Bg.2.2.2, aa, ai])
    rw [this]
    exact mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (mul_mem gZ gZ) (inv_mem kZt)) (inv_mem kZt)) (inv_mem kZt)) (inv_mem wZ)) (inv_mem wZ)) F25
  have cZ : ⁅a, B⁆ ∈ secondCenterOfSubgroup A := by
    have : ⁅a, B⁆ = g * (a⁻¹ * B * (a⁻¹ * B)) * (B * B)⁻¹ := by rw [← hg, commutatorElement_def]; group
    rw [this]; exact mul_mem (mul_mem gZ aBZ) (inv_mem BBZ)
  have gens : ∀ E : Subgroup G, (∀ g ∈ A, ∀ e ∈ E, g * e * g⁻¹ ∈ E) → k ∈ E → ⁅a, B⁆ ∈ E → ⁅A, A⁆ ≤ E := by
    intro E hn hkE hcE
    refine commutator_le_of_commutator_mem_of_closure hS hSA hn (forall_mem_quadruple (P := fun y => ∀ y' ∈ ({x, w, a, B} : Set G), ⁅y, y'⁆ ∈ E) ?_ ?_ ?_ ?_)
    · exact forall_mem_quadruple (P := fun y => ⁅x, y⁆ ∈ E) (one_of (Commute.refl x)) (by rw [kxw]; exact inv_mem hkE) (one_of cxa) (one_of cxB)
    · exact forall_mem_quadruple (P := fun y => ⁅w, y⁆ ∈ E) (by rw [kwx]; exact hkE) (one_of (Commute.refl w)) (one_of cwa) (one_of cwB)
    · exact forall_mem_quadruple (P := fun y => ⁅a, y⁆ ∈ E) (one_of cxa.symm) (one_of cwa.symm) (one_of (Commute.refl a)) hcE
    · exact forall_mem_quadruple (P := fun y => ⁅B, y⁆ ∈ E) (one_of cxB.symm) (one_of cwB.symm) (by rw [← commutatorElement_inv]; exact inv_mem hcE) (one_of (Commute.refl B))
  have hD : a⁻¹ * B ∈ (⁅A, A⁆ : Subgroup G) := by
    rw [← πone, map_mul, map_inv, pa, pB, fm, fq]; group
  have DZt := gens (secondCenterOfSubgroup A) (fun g hg e he => conj_mem_secondCenterOfSubgroup hg he) kZt cZ
  have cZo : ⁅a, B⁆ ∈ centerOfSubgroup A := by
    have h1 := (DZt hD).2 a ha
    have : ⁅a, B⁆ = a * ⁅a⁻¹ * B, a⁆⁻¹ * a⁻¹ := by simp only [commutatorElement_def]; group
    rw [this, conj_eq_self_of_mem_centerOfSubgroup ha (inv_mem h1)]; exact inv_mem h1
  have DZo := gens (centerOfSubgroup A) (fun g hg e he => by rw [conj_eq_self_of_mem_centerOfSubgroup hg he]; exact he) kZ cZo
  have caB : Commute a B := by
    have h1 := ((DZo hD).2 a ha).symm
    have : B = a * (a⁻¹ * B) := by group
    rw [this]; exact (Commute.refl a).mul_right h1
  have k1 : k = 1 := by
    rw [← kgB, commutatorElement_eq_one_iff_commute, ← hg]; exact caB.mul_left caB
  have Dbot := gens ⊥ (fun g hg e he => by rw [mem_bot.1 he]; simp) (by rw [k1]; exact one_mem _) (one_of caB)
  have inj : ∀ y y', π y = π y' → y = y' := by
    intro y y' h
    have : y * y'⁻¹ ∈ (⁅A, A⁆ : Subgroup G) := by rw [← πone, map_mul, map_inv, h]; group
    exact mul_inv_eq_one.1 (mem_bot.1 (Dbot this))
  refine ⟨fun y => ?_, by rw [eu, inv_inv], inj _ _ ?_, inj _ _ fp, inj _ _ ?_, inj _ _ ?_⟩
  · obtain ⟨n, hn⟩ := mem_zpowers_iff.1 (cyc (π y))
    exact mem_zpowers_iff.2 ⟨n, inj _ _ (by rw [map_zpow, hn])⟩
  · rw [pb, fm, fp, fq, map_one]; group
  · rw [p2, fp]; group
  · rw [p3, fq, map_inv]; group

end FaceGroupPresentation
