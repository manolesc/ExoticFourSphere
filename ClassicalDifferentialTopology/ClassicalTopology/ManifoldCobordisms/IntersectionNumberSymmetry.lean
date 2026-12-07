import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.IntersectionNumber
import Mathlib.GroupTheory.Perm.Fin

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Fin

lemma val_finRotate_succ_apply (m : ℕ) (x : Fin (m + 1)) :
    ((finRotate (m + 1) x : Fin (m + 1)) : ℕ) = ((x : ℕ) + 1) % (m + 1) := by
  rw [coe_finRotate]
  split_ifs with h
  · rw [h, Fin.val_last, Nat.mod_self]
  · rw [Nat.mod_eq_of_lt (Nat.succ_lt_succ (Fin.val_lt_last h))]

lemma val_finRotate_pow_apply {n : ℕ} [NeZero n] (k : ℕ) (i : Fin n) :
    (((finRotate n) ^ k) i : ℕ) = ((i : ℕ) + k) % n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_ne_zero (NeZero.ne n)).symm⟩
  induction k with
  | zero => simp [Nat.mod_eq_of_lt i.2]
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, val_finRotate_succ_apply, ih, Nat.mod_add_mod, Nat.add_assoc]

theorem append_swap_eq_append_finRotate_pow {α : Type*} {r s : ℕ} (u : Fin r → α) (w : Fin s → α) (hn' : s + r = r + s)
    (j : Fin (r + s)) : Fin.append w u (Fin.cast hn'.symm j) = Fin.append u w (((finRotate (r + s)) ^ r) j) := by
  have : NeZero (r + s) := ⟨fun h => by have := j.2; omega⟩
  have hval := val_finRotate_pow_apply r j
  have hj := j.2
  by_cases h : (j : ℕ) < s
  · have h1 : Fin.cast hn'.symm j = Fin.castAdd r ⟨j, h⟩ := Fin.ext rfl
    have h2 : ((finRotate (r + s)) ^ r) j = Fin.natAdd r ⟨j, h⟩ := Fin.ext (by
      rw [hval, Nat.mod_eq_of_lt (by omega)]; simp only [Fin.val_natAdd]; omega)
    rw [h1, Fin.append_left, h2, Fin.append_right]
  · push Not at h
    have h1 : Fin.cast hn'.symm j = Fin.natAdd s ⟨j - s, by omega⟩ := Fin.ext (by simp; omega)
    have h2 : ((finRotate (r + s)) ^ r) j = Fin.castAdd s ⟨j - s, by omega⟩ := Fin.ext (by
      rw [hval, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      simp only [Fin.val_castAdd]; omega)
    rw [h1, Fin.append_right, h2, Fin.append_left]

theorem sign_finRotate_pow_eq_neg_one_pow (r s : ℕ) : Equiv.Perm.sign ((finRotate (r + s)) ^ r) = (-1) ^ (r * s) := by
  rw [map_pow, sign_finRotate, ← pow_mul]
  cases r with
  | zero => simp
  | succ k =>
    have h1 : (k + 1 + s - 1) * (k + 1) = k * (k + 1) + (k + 1) * s := by
      have : k + 1 + s - 1 = k + s := by omega
      rw [this]; ring
    rw [h1, pow_add, Even.neg_one_pow (Nat.even_mul_succ_self k), one_mul]

end Fin

namespace ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology

section

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

instance instNegManifoldOrientation : Neg (ContinuousTangentOrientation n M) where
  neg o :=
    { toFun := fun x => -o.toFun x
      eventually_eq := fun x => by
        filter_upwards [o.eventually_eq x] with y hy
        obtain ⟨hy, h⟩ := hy
        exact ⟨hy, by rw [Orientation.map_neg, Orientation.map_neg, h]⟩ }

@[simp] lemma ContinuousTangentOrientation.neg_orientation_apply (o : ContinuousTangentOrientation n M) (x : M) :
    (-o).toFun x = -o.toFun x := rfl

lemma ContinuousTangentOrientation.ext_of_apply_eq {o o' : ContinuousTangentOrientation n M} (h : ∀ x, o.toFun x = o'.toFun x) :
    o = o' := by
  cases o; cases o'; congr; exact funext h

end

lemma basisSign_neg {ι W : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup W] [Module ℝ W]
    (b : Module.Basis ι ℝ W) (o : Orientation ℝ W ι) : basisSign b (-o) = -basisSign b o := by
  unfold basisSign
  rcases b.orientation_eq_or_eq_neg o with h | h
  · have h1 : b.orientation ≠ -o := by rw [← h]; exact Module.Ray.ne_neg_self _
    rw [if_neg h1, if_pos h.symm]
  · have h1 : b.orientation = -o := by rw [h]; exact (neg_neg b.orientation).symm
    have h2 : b.orientation ≠ o := fun h' => Module.Ray.ne_neg_self o (by rw [h'] at h; exact h)
    rw [if_pos h1, if_neg h2]; norm_num

lemma realSign_neg (d : ℝ) : realSign (-d) = -realSign d := by
  unfold realSign
  rcases lt_trichotomy d 0 with h | rfl | h
  · rw [if_pos (neg_pos.2 h), if_neg (not_lt.2 h.le), if_pos h]; norm_num
  · simp
  · rw [if_neg (not_lt.2 (neg_nonpos.2 h.le)), if_pos (neg_lt_zero.2 h), if_pos h]

lemma realSign_units_smul (u : ℤˣ) (d : ℝ) : realSign (u • d) = (u : ℤ) * realSign d := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · rw [Units.smul_def, Units.val_neg, Units.val_one, neg_one_zsmul, realSign_neg, neg_one_mul]

section

variable {r s n : ℕ} {P Q V : Type*} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin r)) P]
  [IsManifold (𝓡 r) ∞ P] [TopologicalSpace Q] [ChartedSpace (EuclideanSpace ℝ (Fin s)) Q]
  [IsManifold (𝓡 s) ∞ Q] [TopologicalSpace V] [ChartedSpace (EuclideanSpace ℝ (Fin n)) V]
  [IsManifold (𝓡 n) ∞ V]
  (oP : ContinuousTangentOrientation r P) (oQ : ContinuousTangentOrientation s Q) (oV : ContinuousTangentOrientation n V)
  (φ : P → V) (ψ : Q → V) (hn : r + s = n)

theorem intersectionSign_neg_ambient (p : P) (q : Q) :
    intersectionSign oP oQ (-oV) φ ψ hn p q = -intersectionSign oP oQ oV φ ψ hn p q := by
  unfold intersectionSign; rw [ContinuousTangentOrientation.neg_orientation_apply, basisSign_neg]; ring

theorem intersectionNumber_neg_ambient :
    intersectionNumber oP oQ (-oV) φ ψ hn = -intersectionNumber oP oQ oV φ ψ hn := by
  unfold intersectionNumber
  rw [← neg_one_mul (finsum _), mul_finsum]
  exact finsum_congr fun c => by rw [intersectionSign_neg_ambient, neg_one_mul]

theorem intersectionSign_swap (hn' : s + r = n) (p : P) (q : Q) (hpq : φ p = ψ q) :
    intersectionSign oQ oP oV ψ φ hn' q p = (-1) ^ (r * s) * intersectionSign oP oQ oV φ ψ hn p q := by
  subst hn
  unfold intersectionSign
  set U : Fin r → TangentSpace (𝓡 (r + s)) (φ p) := fun i => mfderiv (𝓡 r) (𝓡 (r + s)) φ p (tangentBasis p i)
  set W : Fin s → TangentSpace (𝓡 (r + s)) (ψ q) := fun j => mfderiv (𝓡 s) (𝓡 (r + s)) ψ q (tangentBasis q j)
  rw [hpq]
  have hfam : (fun i => Fin.append (α := TangentSpace (𝓡 (r + s)) (ψ q)) W U (Fin.cast hn'.symm i)) =
      (fun i => Fin.append (α := TangentSpace (𝓡 (r + s)) (ψ q)) U W i) ∘ ((finRotate (r + s)) ^ r) :=
    funext fun i => Fin.append_swap_eq_append_finRotate_pow (α := TangentSpace (𝓡 (r + s)) (ψ q)) U W hn' i
  have hcast : (fun i => Fin.append (α := TangentSpace (𝓡 (r + s)) (ψ q)) U W (Fin.cast (rfl : r + s = r + s).symm i)) =
      fun i => Fin.append (α := TangentSpace (𝓡 (r + s)) (ψ q)) U W i :=
    funext fun i => rfl
  rw [hfam, AlternatingMap.map_perm, Fin.sign_finRotate_pow_eq_neg_one_pow, hcast, realSign_units_smul]
  push_cast
  ring

theorem intersectionNumber_swap (hn' : s + r = n) :
    intersectionNumber oQ oP oV ψ φ hn' = (-1) ^ (r * s) * intersectionNumber oP oQ oV φ ψ hn := by
  unfold intersectionNumber
  rw [mul_finsum]
  let e : {c : P × Q // φ c.1 = ψ c.2} ≃ {c : Q × P // ψ c.1 = φ c.2} :=
    { toFun := fun c => ⟨(c.1.2, c.1.1), c.2.symm⟩
      invFun := fun c => ⟨(c.1.2, c.1.1), c.2.symm⟩
      left_inv := fun c => rfl
      right_inv := fun c => rfl }
  rw [← finsum_comp_equiv e]
  exact finsum_congr fun c => intersectionSign_swap oP oQ oV φ ψ hn hn' c.1.1 c.1.2 c.2

end

end ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology
