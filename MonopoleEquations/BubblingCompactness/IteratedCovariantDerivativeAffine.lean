import MonopoleEquations.BubblingCompactness.AffineCovariantDerivativeChainRule
open scoped ContDiff Topology RealInnerProductSpace
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace AffineRescalingCovariantDeriv

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {e : Frame} {Γ : Connection W} {z : RealFourSpace} {lam : ℝ} {L O : RealFourSpace →L[ℝ] RealFourSpace} {U : Set RealFourSpace} {u : RealFourSpace → W}

theorem differentiableAt_iteratedCovariantDerivAlong (hU : IsOpen U) (hcc : ∀ I, ContDiffOn ℝ ∞ (iteratedCovariantDerivAlong e Γ I u) U) (I : List (Fin 4))
    {x : RealFourSpace} (hx : x ∈ U) : DifferentiableAt ℝ (iteratedCovariantDerivAlong e Γ I u) x :=
  ((hcc I).differentiableOn (by simp) x hx).differentiableAt (hU.mem_nhds hx)

theorem iteratedCovariantDerivAlong_comp_affine (hU : IsOpen U) (hcc : ∀ I, ContDiffOn ℝ ∞ (iteratedCovariantDerivAlong e Γ I u) U)
    (hL : L.IsInvertible) : ∀ (k : ℕ) (I : Fin k → Fin 4) (y : RealFourSpace), z + lam • L y ∈ U →
    iteratedCovariantDerivAlong (fun y => L.inverse ∘L e (z + lam • L y) ∘L O)
      (fun y i => lam • Γ.pullback (fun y => z + lam • L y) (fun _ => O) y i) (List.ofFn I)
      (u ∘ fun y => z + lam • L y) y = lam ^ k •
      ∑ J : Fin k → Fin 4, (∏ a, matrixEntry O (J a) (I a)) • iteratedCovariantDerivAlong e Γ (List.ofFn J) u (z + lam • L y) := by
  intro k
  induction k with
  | zero => intro I y hy; simp [iteratedCovariantDerivAlong]
  | succ k ih =>
    intro I y hy
    have hS : IsOpen ((fun y => z + lam • L y) ⁻¹' U) := hU.preimage (continuous_add_smul_apply z lam L)
    have heq : iteratedCovariantDerivAlong (fun y => L.inverse ∘L e (z + lam • L y) ∘L O)
        (fun y i => lam • Γ.pullback (fun y => z + lam • L y) (fun _ => O) y i)
        (List.ofFn fun a => I a.succ) (u ∘ fun y => z + lam • L y) =ᶠ[𝓝 y]
        (fun x => lam ^ k • ∑ J : Fin k → Fin 4,
          (∏ a, matrixEntry O (J a) (I a.succ)) • iteratedCovariantDerivAlong e Γ (List.ofFn J) u x) ∘ fun y => z + lam • L y :=
      Filter.eventually_of_mem (hS.mem_nhds hy) fun y' (hy' : z + lam • L y' ∈ U) =>
        ih (fun a => I a.succ) y' hy'
    rw [List.ofFn_succ]
    simp only [iteratedCovariantDerivAlong]
    rw [covariantDerivAlong_congr_of_eventuallyEq (I 0) heq]
    have hd : DifferentiableAt ℝ (fun x => lam ^ k • ∑ J : Fin k → Fin 4,
        (∏ a, matrixEntry O (J a) (I a.succ)) • iteratedCovariantDerivAlong e Γ (List.ofFn J) u x) (z + lam • L y) :=
      (DifferentiableAt.fun_sum fun J _ => (differentiableAt_iteratedCovariantDerivAlong hU hcc _ hy).const_smul _).const_smul _
    rw [covariantDerivAlong_comp_affine hL (I 0) y hd]
    have h2 : ∀ j, covariantDerivAlong e Γ j (fun x => lam ^ k • ∑ J : Fin k → Fin 4,
        (∏ a, matrixEntry O (J a) (I a.succ)) • iteratedCovariantDerivAlong e Γ (List.ofFn J) u x) (z + lam • L y) =
        lam ^ k • ∑ J : Fin k → Fin 4, (∏ a, matrixEntry O (J a) (I a.succ)) •
          iteratedCovariantDerivAlong e Γ (j :: List.ofFn J) u (z + lam • L y) := fun j =>
      covariantDerivAlong_smul_sum j _ _ _ _ fun J => differentiableAt_iteratedCovariantDerivAlong hU hcc _ hy
    simp only [h2]
    rw [← (Fin.consEquiv fun _ => Fin 4).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      List.ofFn_succ, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun J _ => ?_
    congr 1
    ring

theorem sum_norm_sq_sum_prod_matrixEntry_smul_of_norm_map (hO : ∀ v, ‖O v‖ = ‖v‖) {k : ℕ} (x : (Fin k → Fin 4) → W) :
    ∑ I : Fin k → Fin 4, ‖∑ J : Fin k → Fin 4, (∏ a, matrixEntry O (J a) (I a)) • x J‖ ^ 2 =
      ∑ J, ‖x J‖ ^ 2 := by
  have key : ∀ J J' : Fin k → Fin 4,
      ∑ I : Fin k → Fin 4, (∏ a, matrixEntry O (J a) (I a)) * (∏ a, matrixEntry O (J' a) (I a)) =
        if J = J' then 1 else 0 := by
    intro J J'
    simp_rw [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun a i => matrixEntry O (J a) i * matrixEntry O (J' a) i)]
    simp_rw [sum_matrixEntry_mul_row_eq_ite_of_norm_map hO]
    rw [Fintype.prod_boole]
    simp only [← funext_iff]
  simp_rw [← real_inner_self_eq_norm_sq, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [Finset.sum_comm]
  have : ∀ J', ∑ I : Fin k → Fin 4, (∏ a, matrixEntry O (J a) (I a)) * ((∏ a, matrixEntry O (J' a) (I a)) *
      ⟪x J, x J'⟫) = (if J = J' then 1 else 0) * ⟪x J, x J'⟫ := fun J' => by
    rw [← key, Finset.sum_mul]
    exact Finset.sum_congr rfl fun I _ => by ring
  simp_rw [this, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem iteratedCovariantDerivNormSq_comp_affine (hU : IsOpen U) (hcc : ∀ I, ContDiffOn ℝ ∞ (iteratedCovariantDerivAlong e Γ I u) U)
    (hL : L.IsInvertible) (hlam : 0 < lam) (hO : ∀ v, ‖O v‖ = ‖v‖) (k : ℕ) (y : RealFourSpace)
    (hy : z + lam • L y ∈ U) :
    iteratedCovariantDerivNormSq (fun y => L.inverse ∘L e (z + lam • L y) ∘L O)
      (fun y i => lam • Γ.pullback (fun y => z + lam • L y) (fun _ => O) y i) k
      (u ∘ fun y => z + lam • L y) y = lam ^ (2 * k) * iteratedCovariantDerivNormSq e Γ k u (z + lam • L y) := by
  unfold iteratedCovariantDerivNormSq
  rw [Finset.sum_congr rfl fun I _ => by rw [iteratedCovariantDerivAlong_comp_affine hU hcc hL k I y hy]]
  simp_rw [norm_smul, mul_pow]
  rw [← Finset.mul_sum, sum_norm_sq_sum_prod_matrixEntry_smul_of_norm_map hO]
  rw [Real.norm_eq_abs, abs_pow, abs_of_pos hlam, ← pow_mul, mul_comm k 2]

theorem sumCovariantDerivSq_comp_affine (hU : IsOpen U) (hcc : ∀ I, ContDiffOn ℝ ∞ (iteratedCovariantDerivAlong e Γ I u) U)
    (hL : L.IsInvertible) (hO : ∀ v, ‖O v‖ = ‖v‖) (y : RealFourSpace) (hy : z + lam • L y ∈ U) :
    sumCovariantDerivSq (fun y => L.inverse ∘L e (z + lam • L y) ∘L O)
      (fun y i => lam • Γ.pullback (fun y => z + lam • L y) (fun _ => O) y i)
      (u ∘ fun y => z + lam • L y) y = lam ^ 2 • sumCovariantDerivSq e Γ u (z + lam • L y) := by
  have hS : IsOpen ((fun y => z + lam • L y) ⁻¹' U) := hU.preimage (continuous_add_smul_apply z lam L)
  have h1 : ∀ i, covariantDerivAlong (fun y => L.inverse ∘L e (z + lam • L y) ∘L O)
      (fun y i => lam • Γ.pullback (fun y => z + lam • L y) (fun _ => O) y i) i
      (u ∘ fun y => z + lam • L y) =ᶠ[𝓝 y]
      (fun x => lam • ∑ j, matrixEntry O j i • covariantDerivAlong e Γ j u x) ∘ fun y => z + lam • L y := fun i =>
    Filter.eventually_of_mem (hS.mem_nhds hy) fun y' (hy' : z + lam • L y' ∈ U) =>
      covariantDerivAlong_comp_affine hL i y' (differentiableAt_iteratedCovariantDerivAlong hU hcc [] hy')
  unfold sumCovariantDerivSq
  have h2 : ∀ i, covariantDerivAlong (fun y => L.inverse ∘L e (z + lam • L y) ∘L O)
      (fun y i => lam • Γ.pullback (fun y => z + lam • L y) (fun _ => O) y i) i
      (covariantDerivAlong (fun y => L.inverse ∘L e (z + lam • L y) ∘L O)
      (fun y i => lam • Γ.pullback (fun y => z + lam • L y) (fun _ => O) y i) i
      (u ∘ fun y => z + lam • L y)) y =
      lam • ∑ a, matrixEntry O a i • (lam • ∑ j, matrixEntry O j i •
        covariantDerivAlong e Γ a (covariantDerivAlong e Γ j u) (z + lam • L y)) := fun i => by
    have hd : DifferentiableAt ℝ (fun x => lam • ∑ j, matrixEntry O j i • covariantDerivAlong e Γ j u x) (z + lam • L y) :=
      (DifferentiableAt.fun_sum fun j _ => (differentiableAt_iteratedCovariantDerivAlong hU hcc [j] hy).const_smul _).const_smul _
    rw [covariantDerivAlong_congr_of_eventuallyEq i (h1 i), covariantDerivAlong_comp_affine hL i y hd]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [covariantDerivAlong_smul_sum (f := fun j => covariantDerivAlong e Γ j u) a _ lam _ fun j => differentiableAt_iteratedCovariantDerivAlong hU hcc [j] hy]
  simp_rw [h2, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  have : ∀ j, ∑ i, (lam * (matrixEntry O a i * (lam * matrixEntry O j i))) •
      covariantDerivAlong e Γ a (covariantDerivAlong e Γ j u) (z + lam • L y) =
      (if a = j then lam ^ 2 else 0) • covariantDerivAlong e Γ a (covariantDerivAlong e Γ j u) (z + lam • L y) := fun j => by
    rw [← Finset.sum_smul]
    congr 1
    have := sum_matrixEntry_mul_row_eq_ite_of_norm_map hO a j
    calc ∑ i, lam * (matrixEntry O a i * (lam * matrixEntry O j i)) = lam ^ 2 * ∑ i, matrixEntry O a i * matrixEntry O j i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by rw [this]; split_ifs <;> simp
  simp_rw [this, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

end AffineRescalingCovariantDeriv
end MonopoleEquations
