import Mathlib
noncomputable section
namespace MonopoleEquations
namespace IsometryCovariantPullback
open Finset

theorem prod_update_right {k : ℕ} (o : Fin 4 → Fin 4 → ℝ) (J I : Fin k → Fin 4) (a : Fin k) (p : Fin 4) :
    ∏ b, o (J b) (Function.update I a p b) = o (J a) p * ∏ b ∈ univ.erase a, o (J b) (I b) := by
  rw [← Finset.mul_prod_erase univ _ (mem_univ a)]
  simp only [Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun b hb => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hb)]

theorem prod_update_left {k : ℕ} (o : Fin 4 → Fin 4 → ℝ) (J I : Fin k → Fin 4) (a : Fin k) (n : Fin 4) :
    ∏ b, o (Function.update J a n b) (I b) = o n (I a) * ∏ b ∈ univ.erase a, o (J b) (I b) := by
  rw [← Finset.mul_prod_erase univ _ (mem_univ a)]
  simp only [Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun b hb => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hb)]

theorem sum_sum_update_eq {V : Type} [AddCommMonoid V] {k : ℕ} (a : Fin k)
    (F : (Fin k → Fin 4) → Fin 4 → V) :
    ∑ J, ∑ n, F J n = ∑ J, ∑ n, F (Function.update J a n) (J a) := by
  let σ : (Fin k → Fin 4) × Fin 4 ≃ (Fin k → Fin 4) × Fin 4 :=
    Function.Involutive.toPerm (fun p => (Function.update p.1 a p.2, p.1 a)) (fun p => by simp)
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact (Equiv.sum_comp σ (fun p => F p.1 p.2)).symm

theorem sum_smul_sum_smul_comm {V : Type} [AddCommGroup V] [Module ℝ V] {κ : Type} [Fintype κ]
    (c : Fin 4 → ℝ) (P : κ → ℝ) (f : Fin 4 → κ → V) :
    ∑ l, c l • ∑ J, P J • f l J = ∑ J, P J • ∑ l, c l • f l J := by
  simp only [Finset.smul_sum, smul_smul, mul_comm]
  exact Finset.sum_comm

theorem sum_prod_update_smul_eq_neg_sum {V : Type} [AddCommGroup V] [Module ℝ V] (k : ℕ) (o : Fin 4 → Fin 4 → ℝ)
    (L : Fin 4 → Fin 4 → ℝ) (L' : Fin 4 → Fin 4 → Fin 4 → ℝ) (q : Fin 4 → ℝ)
    (w : (Fin k → Fin 4) → V) (I : Fin k → Fin 4) :
    ∑ J, (∑ a, (∏ b ∈ univ.erase a, o (J b) (I b)) *
        (∑ p, L (I a) p * o (J a) p - ∑ l, ∑ j, q l * L' l j (J a) * o j (I a))) • w J -
      ∑ a, ∑ p, L (I a) p • ∑ J, (∏ b, o (J b) (Function.update I a p b)) • w J =
    -∑ J, (∏ b, o (J b) (I b)) • ∑ l, q l • ∑ a, ∑ n, L' l (J a) n • w (Function.update J a n) := by
  set E : Fin k → (Fin k → Fin 4) → ℝ := fun a J => ∏ b ∈ univ.erase a, o (J b) (I b) with hE
  have h1 : ∑ J, (∑ a, E a J * ∑ p, L (I a) p * o (J a) p) • w J =
      ∑ a, ∑ p, L (I a) p • ∑ J, (∏ b, o (J b) (Function.update I a p b)) • w J := by
    simp only [prod_update_right, Finset.smul_sum, smul_smul, Finset.mul_sum, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun J _ => ?_
    simp only [hE]; ring_nf
  have h2 : ∑ J, (∑ a, E a J * ∑ l, ∑ j, q l * L' l j (J a) * o j (I a)) • w J =
      ∑ J, (∏ b, o (J b) (I b)) • ∑ l, q l • ∑ a, ∑ n, L' l (J a) n • w (Function.update J a n) := by
    have r1 : ∑ J, (∏ b, o (J b) (I b)) • ∑ l, q l • ∑ a, ∑ n, L' l (J a) n • w (Function.update J a n) =
        ∑ a, ∑ l, ∑ J, ∑ n, ((∏ b, o (J b) (I b)) * (q l * L' l (J a) n)) • w (Function.update J a n) := by
      simp only [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      exact (Finset.sum_congr rfl fun l _ => Finset.sum_comm).trans Finset.sum_comm
    rw [r1]
    have r2 : ∀ a l, ∑ J, ∑ n, ((∏ b, o (J b) (I b)) * (q l * L' l (J a) n)) • w (Function.update J a n) =
        ∑ J, ∑ n, (E a J * (q l * L' l n (J a) * o n (I a))) • w J := by
      intro a l
      rw [sum_sum_update_eq a]
      refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun n _ => ?_
      simp only [prod_update_left, Function.update_self, Function.update_idem, Function.update_eq_self, hE]
      ring_nf
    simp only [r2]
    simp only [Finset.mul_sum, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
  simp only [mul_sub, Finset.sum_sub_distrib, sub_smul]
  rw [h1, h2]
  abel

end IsometryCovariantPullback
end MonopoleEquations
