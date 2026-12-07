import MonopoleEquations.BubblingCompactness.FrameDerivLinearityInequalities
open scoped ContDiff Topology RealInnerProductSpace
open Set
noncomputable section
namespace MonopoleEquations
namespace PointwiseCovariantJetEstimates

theorem le_of_nonneg_of_sq_le_sq {a b : ℝ} (_ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra hc
  push Not at hc
  nlinarith [mul_lt_mul'' hc hc hb hb]

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem iteratedCovariantDerivNormSq_nonneg (e : Frame) (Γ : Connection W) (m : ℕ) (u : RealFourSpace → W) (x : RealFourSpace) :
    0 ≤ iteratedCovariantDerivNormSq e Γ m u x := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem sq_norm_iteratedCovariantDerivAlong_le (e : Frame) (Γ : Connection W) (u : RealFourSpace → W) (x : RealFourSpace) (I : List (Fin 4)) :
    ‖iteratedCovariantDerivAlong e Γ I u x‖ ^ 2 ≤ iteratedCovariantDerivNormSq e Γ I.length u x := by
  have h := Finset.single_le_sum (f := fun J : Fin I.length → Fin 4 =>
    ‖iteratedCovariantDerivAlong e Γ (List.ofFn J) u x‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ I.get)
  simp only [List.ofFn_get] at h
  exact h

theorem sum_sq_norm_covariantDerivAlong_eq_normSq_succ (e : Frame) (Γ : Connection W) (m : ℕ) (u : RealFourSpace → W) (x : RealFourSpace) :
    ∑ i : Fin 4, ∑ I : Fin m → Fin 4, ‖covariantDerivAlong e Γ i (iteratedCovariantDerivAlong e Γ (List.ofFn I) u) x‖ ^ 2 =
      iteratedCovariantDerivNormSq e Γ (m + 1) u x :=
  sum_sum_ofFn_cons (fun L => ‖iteratedCovariantDerivAlong e Γ L u x‖ ^ 2)

variable (hcomm : CovariantDerivCommutatorIdentities) {e : Frame} {U : Set RealFourSpace} {Γ : Connection W} {u : RealFourSpace → W}
  (he : e.IsSmoothOn U) (hΓ : ContDiffOn ℝ ∞ Γ U) (hu : ContDiffOn ℝ ∞ u U)
include hcomm he hΓ hu

theorem contDiffOn_iteratedCovariantDerivAlong (I : List (Fin 4)) : ContDiffOn ℝ ∞ (iteratedCovariantDerivAlong e Γ I u) U :=
  (hcomm W e U Γ u he hΓ hu).1 I

theorem contDiffOn_iteratedCovariantDerivNormSq (m : ℕ) : ContDiffOn ℝ ∞ (iteratedCovariantDerivNormSq e Γ m u) U := by
  have : iteratedCovariantDerivNormSq e Γ m u = fun x => ∑ I : Fin m → Fin 4, ‖iteratedCovariantDerivAlong e Γ (List.ofFn I) u x‖ ^ 2 := rfl
  rw [this]
  exact ContDiffOn.sum fun I _ => (contDiffOn_iteratedCovariantDerivAlong hcomm he hΓ hu _).norm_sq ℝ

theorem directionalDeriv_iteratedCovariantDerivNormSq (hm : Γ.IsMetricOn U) (m : ℕ) {x : RealFourSpace} (hx : x ∈ U) (i : Fin 4) :
    e.directionalDeriv i (iteratedCovariantDerivNormSq e Γ m u) x = ∑ I : Fin m → Fin 4,
      2 * ⟪iteratedCovariantDerivAlong e Γ (List.ofFn I) u x, covariantDerivAlong e Γ i (iteratedCovariantDerivAlong e Γ (List.ofFn I) u) x⟫ := by
  have : iteratedCovariantDerivNormSq e Γ m u = fun x => ∑ I ∈ Finset.univ, ‖iteratedCovariantDerivAlong e Γ (List.ofFn I) u x‖ ^ 2 := rfl
  rw [this, directionalDeriv_finset_sum he.isOpen _ _ (fun I _ => (contDiffOn_iteratedCovariantDerivAlong hcomm he hΓ hu _).norm_sq ℝ) hx]
  refine Finset.sum_congr rfl fun I _ => ?_
  exact ((hcomm W e U Γ _ he hΓ (contDiffOn_iteratedCovariantDerivAlong hcomm he hΓ hu (List.ofFn I))).2.2 hm x hx).1 i

theorem sq_directionalDeriv_iteratedCovariantDerivNormSq_le (hm : Γ.IsMetricOn U) (m : ℕ) {x : RealFourSpace} (hx : x ∈ U) (i : Fin 4) :
    (e.directionalDeriv i (iteratedCovariantDerivNormSq e Γ m u) x) ^ 2 ≤ 4 * iteratedCovariantDerivNormSq e Γ m u x *
      ∑ I : Fin m → Fin 4, ‖covariantDerivAlong e Γ i (iteratedCovariantDerivAlong e Γ (List.ofFn I) u) x‖ ^ 2 := by
  rw [directionalDeriv_iteratedCovariantDerivNormSq hcomm he hΓ hu hm m hx i]
  refine sq_sum_le_four_mul_sum_mul_sum Finset.univ _ (fun I => ‖iteratedCovariantDerivAlong e Γ (List.ofFn I) u x‖ ^ 2) _
    (fun _ _ => sq_nonneg _) (fun _ _ => sq_nonneg _) fun I _ => ?_
  generalize iteratedCovariantDerivAlong e Γ (List.ofFn I) u x = v
  generalize covariantDerivAlong e Γ i (iteratedCovariantDerivAlong e Γ (List.ofFn I) u) x = w
  have h := abs_real_inner_le_norm v w
  have h2 := sq_le_sq' (by linarith [neg_abs_le (⟪v, w⟫)]) (le_trans (le_abs_self _) h)
  nlinarith [h2]

theorem frameSumSecondDeriv_iteratedCovariantDerivNormSq (hLB : FrameSumSecondDerivRules) (hm : Γ.IsMetricOn U) (m : ℕ) {x : RealFourSpace} (hx : x ∈ U) :
    frameSumSecondDeriv e (iteratedCovariantDerivNormSq e Γ m u) x = 2 * iteratedCovariantDerivNormSq e Γ (m + 1) u x + 2 * ∑ I : Fin m → Fin 4,
      ⟪iteratedCovariantDerivAlong e Γ (List.ofFn I) u x, sumCovariantDerivSq e Γ (iteratedCovariantDerivAlong e Γ (List.ofFn I) u) x⟫ := by
  have : iteratedCovariantDerivNormSq e Γ m u = fun x => ∑ I ∈ Finset.univ, ‖iteratedCovariantDerivAlong e Γ (List.ofFn I) u x‖ ^ 2 := rfl
  rw [this, frameSumSecondDeriv_finset_sum hLB he _ _ (fun I _ => (contDiffOn_iteratedCovariantDerivAlong hcomm he hΓ hu _).norm_sq ℝ) hx,
    ← sum_sq_norm_covariantDerivAlong_eq_normSq_succ]
  rw [Finset.sum_congr rfl fun I _ =>
    ((hcomm W e U Γ _ he hΓ (contDiffOn_iteratedCovariantDerivAlong hcomm he hΓ hu (List.ofFn I))).2.2 hm x hx).2]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
end

end PointwiseCovariantJetEstimates
end MonopoleEquations
