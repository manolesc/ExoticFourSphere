import Mathlib

noncomputable section
namespace MonopoleEquations
namespace FieldStrengthJetIdentity

section
variable {L : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]

def fieldStrengthOfJet (B : L →L[ℝ] L →L[ℝ] L) (a : Fin 4 → L) (d : Fin 4 → Fin 4 → L)
    (c : Fin 4 → Fin 4 → Fin 4 → ℝ) (p q : Fin 4) : L :=
  d p q - d q p + B (a p) (a q) - ∑ m, c p q m • a m

def derivFieldStrengthOfJet (B : L →L[ℝ] L →L[ℝ] L) (a : Fin 4 → L) (d : Fin 4 → Fin 4 → L)
    (dd : Fin 4 → Fin 4 → Fin 4 → L) (c : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (dc : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (p q r : Fin 4) : L :=
  dd p q r - dd p r q + B (d p q) (a r) + B (a q) (d p r) - ∑ m, dc p q r m • a m -
    ∑ m, c q r m • d p m

theorem cyclic_derivFieldStrengthOfJet_eq_sum_of_bracket (B : L →L[ℝ] L →L[ℝ] L) (hanti : ∀ u v, B u v = -B v u)
    (hjac : ∀ u v w, B u (B v w) + B v (B w u) + B w (B u v) = 0)
    (a : Fin 4 → L) (d : Fin 4 → Fin 4 → L) (dd : Fin 4 → Fin 4 → Fin 4 → L)
    (c : Fin 4 → Fin 4 → Fin 4 → ℝ) (dc : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (i j k : Fin 4)
    (hdd : ∀ p q r, dd p q r - dd q p r = ∑ m, c p q m • d m r)
    (hJ : ∀ l, dc k i j l + dc i j k l + dc j k i l =
      ∑ m, (c i j m * c m k l + c j k m * c m i l + c k i m * c m j l)) :
    (derivFieldStrengthOfJet B a d dd c dc i j k + B (a i) (fieldStrengthOfJet B a d c j k)) +
      (derivFieldStrengthOfJet B a d dd c dc j k i + B (a j) (fieldStrengthOfJet B a d c k i)) +
      (derivFieldStrengthOfJet B a d dd c dc k i j + B (a k) (fieldStrengthOfJet B a d c i j)) =
    ∑ m, (c i j m • fieldStrengthOfJet B a d c m k + c j k m • fieldStrengthOfJet B a d c m i + c k i m • fieldStrengthOfJet B a d c m j) := by
  have e1 : ∀ p q r, ∑ m, ∑ l, (c p q m * c m r l) • a l = ∑ l, (∑ m, c p q m * c m r l) • a l := by
    intro p q r; rw [Finset.sum_comm]; simp [Finset.sum_smul]
  have hJv : ∑ m, dc k i j m • a m + ∑ m, dc i j k m • a m + ∑ m, dc j k i m • a m =
      ∑ m, ∑ l, (c i j m * c m k l) • a l + ∑ m, ∑ l, (c j k m * c m i l) • a l +
        ∑ m, ∑ l, (c k i m * c m j l) • a l := by
    calc _ = ∑ l, (dc k i j l + dc i j k l + dc j k i l) • a l := by
          simp [add_smul, Finset.sum_add_distrib]
      _ = ∑ l, (∑ m, (c i j m * c m k l + c j k m * c m i l + c k i m * c m j l)) • a l := by
          simp_rw [hJ]
      _ = _ := by rw [e1, e1, e1]; simp [Finset.sum_add_distrib, add_smul]
  have hJv' : ∑ m, dc k i j m • a m = (∑ m, ∑ l, (c i j m * c m k l) • a l +
      ∑ m, ∑ l, (c j k m * c m i l) • a l + ∑ m, ∑ l, (c k i m * c m j l) • a l) -
      ∑ m, dc i j k m • a m - ∑ m, dc j k i m • a m := by rw [← hJv]; abel
  have hAd : ∀ p q r, B (a r) (d p q) = -B (d p q) (a r) := fun _ _ _ => hanti _ _
  have hAA : ∀ p q r, ∑ m, c p q m • B (a r) (a m) = -∑ m, c p q m • B (a m) (a r) := by
    intro p q r; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun m _ => by rw [hanti (a r), smul_neg]
  have hJa : B (a i) (B (a j) (a k)) = -(B (a j) (B (a k) (a i)) + B (a k) (B (a i) (a j))) :=
    eq_neg_of_add_eq_zero_left (by rw [← add_assoc]; exact hjac _ _ _)
  have d1 := sub_eq_iff_eq_add.mp (hdd i j k)
  have d2 := sub_eq_iff_eq_add.mp (hdd j k i)
  have d3 := sub_eq_iff_eq_add.mp (hdd k i j)
  simp only [fieldStrengthOfJet, derivFieldStrengthOfJet, map_sub, map_add, map_sum, map_smul, smul_sub, smul_add, Finset.smul_sum, smul_smul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [d1, d2, d3, hJv', hAA j k i, hAA k i j, hAA i j k, hJa]
  simp only [hAd]
  abel
end

end FieldStrengthJetIdentity
end MonopoleEquations
