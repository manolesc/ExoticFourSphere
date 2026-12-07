import MonopoleEquations.ConnectionsAndCurvature.CotangentTensorCurvature
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace TensorConnectionCurvature

theorem sum_eq_apply_add_sum_ite {ι M : Type} [Fintype ι] [DecidableEq ι] [AddCommMonoid M] (a : ι) (f : ι → M) :
    ∑ b, f b = f a + ∑ b, if b = a then 0 else f b := by
  have h : ∀ b, f b = (if b = a then f b else 0) + (if b = a then 0 else f b) := fun b => by
    split_ifs <;> simp
  conv_lhs => rw [Finset.sum_congr rfl fun b _ => h b]
  rw [Finset.sum_add_distrib]
  simp

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {e : Frame} {U : Set RealFourSpace}
  {x : RealFourSpace} {Γ : Connection W} {k : ℕ}

theorem differentiableAt_cotangentTensorPow (he : e.IsSmoothOn U) (hΓ : ContDiffOn ℝ ∞ Γ U) (hx : x ∈ U) (k : ℕ) (j : Fin 4) :
    DifferentiableAt ℝ (fun y => Γ.cotangentTensorPow e k y j) x :=
  he.differentiableAt (contDiffOn_coeff (contDiffOn_cotangentTensorPow he hΓ k) j) hx

theorem directionalDeriv_cotangentTensorPow_apply (he : e.IsSmoothOn U) (hΓ : ContDiffOn ℝ ∞ Γ U) (hx : x ∈ U) (i j : Fin 4)
    (w : CotangentTensorPow k W) (I : Fin k → Fin 4) : e.directionalDeriv i (fun y => Γ.cotangentTensorPow e k y j) x w I =
      e.directionalDeriv i (fun y => Γ y j) x (w I) -
        ∑ a, ∑ m, e.directionalDeriv i (e.connectionCoeff j (I a) m) x • w (Function.update I a m) := by
  rw [directionalDeriv_apply (differentiableAt_cotangentTensorPow he hΓ hx k j),
    Frame.directionalDeriv_piLp_apply ((differentiableAt_cotangentTensorPow he hΓ hx k j).clm_apply (differentiableAt_const w))]
  simp only [Connection.cotangentTensorPow_apply]
  rw [Frame.directionalDeriv_sub ((differentiableAt_connection_apply he hΓ hx j).clm_apply (differentiableAt_const _))
    (DifferentiableAt.fun_sum fun a _ => DifferentiableAt.fun_sum fun m _ =>
      (differentiableAt_connectionCoeff he hx j (I a) m).smul_const _),
    Frame.directionalDeriv_sum _ (fun a _ => DifferentiableAt.fun_sum fun m _ =>
      (differentiableAt_connectionCoeff he hx j (I a) m).smul_const _), ← directionalDeriv_apply (differentiableAt_connection_apply he hΓ hx j)]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Frame.directionalDeriv_sum _ (fun m _ => (differentiableAt_connectionCoeff he hx j (I a) m).smul_const _)]
  exact Finset.sum_congr rfl fun m _ => directionalDeriv_smul_const (differentiableAt_connectionCoeff he hx j (I a) m) i _

def secondOrderConnectionTerm (e : Frame) (x : RealFourSpace) (w : CotangentTensorPow k W) (I : Fin k → Fin 4) (p q : Fin 4) : W :=
  ∑ a, ∑ m, e.connectionCoeff p (I a) m x • ∑ b, ∑ n, e.connectionCoeff q (Function.update I a m b) n x •
    w (Function.update (Function.update I a m) b n)

def secondOrderConnectionTermOffDiag (e : Frame) (x : RealFourSpace) (w : CotangentTensorPow k W) (I : Fin k → Fin 4) (p q : Fin 4) : W :=
  ∑ a, ∑ b, if b = a then 0 else ∑ m, ∑ n, (e.connectionCoeff p (I a) m x * e.connectionCoeff q (I b) n x) •
    w (Function.update (Function.update I a m) b n)

theorem cotangentTensorPow_comp_cotangentTensorPow_apply (p q : Fin 4) (w : CotangentTensorPow k W) (I : Fin k → Fin 4) :
    Γ.cotangentTensorPow e k x p (Γ.cotangentTensorPow e k x q w) I = Γ x p (Γ x q (w I)) -
      ∑ b, ∑ n, e.connectionCoeff q (I b) n x • Γ x p (w (Function.update I b n)) -
      ∑ a, ∑ m, e.connectionCoeff p (I a) m x • Γ x q (w (Function.update I a m)) + secondOrderConnectionTerm e x w I p q := by
  simp only [Connection.cotangentTensorPow_apply, map_sub, map_sum, map_smul, smul_sub, Finset.sum_sub_distrib, secondOrderConnectionTerm]
  abel

theorem secondOrderConnectionTerm_eq_diag_add_offDiag (p q : Fin 4) (w : CotangentTensorPow k W) (I : Fin k → Fin 4) :
    secondOrderConnectionTerm e x w I p q = ∑ a, ∑ n, (∑ m, e.connectionCoeff p (I a) m x * e.connectionCoeff q m n x) •
      w (Function.update I a n) + secondOrderConnectionTermOffDiag e x w I p q := by
  unfold secondOrderConnectionTerm secondOrderConnectionTermOffDiag
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hs : ∀ m, ∑ b, ∑ n, e.connectionCoeff q (Function.update I a m b) n x •
      w (Function.update (Function.update I a m) b n) =
      ∑ n, e.connectionCoeff q m n x • w (Function.update I a n) + ∑ b, if b = a then 0 else
        ∑ n, e.connectionCoeff q (I b) n x • w (Function.update (Function.update I a m) b n) := by
    intro m
    rw [sum_eq_apply_add_sum_ite a]
    simp only [Function.update_self, Function.update_idem]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs with h
    · rfl
    · rw [Function.update_of_ne h]
  simp_rw [hs, smul_add, Finset.sum_add_distrib]
  congr 1
  · simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm
  · simp only [Finset.smul_sum, smul_ite, smul_zero, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> simp

theorem secondOrderConnectionTermOffDiag_comm (p q : Fin 4) (w : CotangentTensorPow k W) (I : Fin k → Fin 4) :
    secondOrderConnectionTermOffDiag e x w I p q = secondOrderConnectionTermOffDiag e x w I q p := by
  unfold secondOrderConnectionTermOffDiag
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  by_cases h : a = b
  · simp [h]
  · rw [if_neg h, if_neg (Ne.symm h), Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
    rw [mul_comm, Function.update_comm (Ne.symm h)]

theorem sum_structureCoeff_smul_cotangentTensorPow_apply (i j : Fin 4) (w : CotangentTensorPow k W) (I : Fin k → Fin 4) :
    ∑ n, e.structureCoeff i j n x • Γ.cotangentTensorPow e k x n w I = ∑ n, e.structureCoeff i j n x • Γ x n (w I) -
      ∑ a, ∑ m, (∑ n, e.structureCoeff i j n x * e.connectionCoeff n (I a) m x) • w (Function.update I a m) := by
  simp only [Connection.cotangentTensorPow_apply, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul,
    Finset.sum_smul]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

theorem curvature_cotangentTensorPow_apply (he : e.IsSmoothOn U) (hΓ : ContDiffOn ℝ ∞ Γ U) (hx : x ∈ U) (i j : Fin 4)
    (w : CotangentTensorPow k W) (I : Fin k → Fin 4) :
    curvature e (Γ.cotangentTensorPow e k) x i j w I = curvature e Γ x i j (w I) -
      ∑ a, ∑ m, curvatureOfConnectionCoeff e x i j (I a) m • w (Function.update I a m) := by
  rw [curvature_apply, curvature_apply]
  simp only [PiLp.sub_apply, PiLp.add_apply, piLp_sum_apply, PiLp.smul_apply]
  rw [directionalDeriv_cotangentTensorPow_apply he hΓ hx, directionalDeriv_cotangentTensorPow_apply he hΓ hx, cotangentTensorPow_comp_cotangentTensorPow_apply, cotangentTensorPow_comp_cotangentTensorPow_apply, secondOrderConnectionTerm_eq_diag_add_offDiag, secondOrderConnectionTerm_eq_diag_add_offDiag,
    secondOrderConnectionTermOffDiag_comm j i, sum_structureCoeff_smul_cotangentTensorPow_apply]
  simp only [curvatureOfConnectionCoeff, sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  abel

end TensorConnectionCurvature
end MonopoleEquations
