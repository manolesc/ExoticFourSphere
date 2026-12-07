import MonopoleEquations.ConnectionsAndCurvature.ParallelMapDerivatives
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace ParallelBundleMap
variable {W W' W'' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [NormedAddCommGroup W''] [InnerProductSpace ℝ W'']
  {e : Frame} {U : Set RealFourSpace} {Γ : Connection W} {Γ' : Connection W'} {Γ'' : Connection W''} {κ : RealFourSpace → (W →L[ℝ] W')}
  {x : RealFourSpace}

theorem iteratedCovariantDerivTensor_comp_eq_of_isParallel (he : e.IsSmoothOn U) (hΓ : ContDiffOn ℝ ∞ Γ U) (h : IsParallel e U Γ Γ' κ)
    {u : RealFourSpace → W} (hu : ContDiffOn ℝ ∞ u U) (k : ℕ) : ∀ x ∈ U,
    iteratedCovariantDerivTensor e Γ' k (fun y => κ y (u y)) x = iteratedTensorMap k 1 (κ x) (iteratedCovariantDerivTensor e Γ k u x) := by
  induction k with
  | zero => intro x hx; ext I; rw [iteratedTensorMap_one_apply]; rfl
  | succ k ih =>
    intro x hx
    have hev : iteratedCovariantDerivTensor e Γ' k (fun y => κ y (u y)) =ᶠ[𝓝 x]
        fun y => iteratedTensorMap k 1 (κ y) (iteratedCovariantDerivTensor e Γ k u y) :=
      Filter.eventuallyEq_of_mem (he.isOpen.mem_nhds hx) ih
    ext I
    rw [iteratedCovariantDeriv_succ_apply, iteratedTensorMap_one_apply, iteratedCovariantDeriv_succ_apply, covariantDerivAlong_congr_of_eventuallyEq hev]
    have h3 := covariantDerivAlong_comp_eq_of_isParallel he.isOpen (isParallel_cotangentTensorPow he.isOpen h k) hx
      (he.differentiableAt (contDiffOn_iteratedCovariantDeriv he hΓ hu k) hx) (I 0)
    try simp only at h3
    rw [h3, iteratedTensorMap_one_apply]

theorem norm_le_opNorm_mul_of_apply_eq {k : ℕ} (K : W →L[ℝ] W') (a : CotangentTensorPow k W') (b : CotangentTensorPow k W) (hab : ∀ I, a I = K (b I)) :
    ‖a‖ ≤ ‖K‖ * ‖b‖ := by
  have h2 : ‖a‖ ^ 2 ≤ (‖K‖ * ‖b‖) ^ 2 := by
    rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun I _ => ?_
    rw [hab, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (K.le_opNorm _) 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2

theorem secondCovariantDeriv_comp_eq_of_isParallel (he : e.IsSmoothOn U) (hΓ : ContDiffOn ℝ ∞ Γ U) (h : IsParallel e U Γ Γ' κ)
    {u : RealFourSpace → W} (hu : ContDiffOn ℝ ∞ u U) (hx : x ∈ U) (i j : Fin 4) :
    iteratedCovariantDerivTwo e Γ' (fun y => κ y (u y)) x i j = κ x (iteratedCovariantDerivTwo e Γ u x i j) := by
  have hev : covariantDeriv e Γ' (fun y => κ y (u y)) =ᶠ[𝓝 x] fun y => pullbackTensorMap 1 (κ y) (covariantDeriv e Γ u y) := by
    refine Filter.eventuallyEq_of_mem (he.isOpen.mem_nhds hx) fun y hy => ?_
    ext l
    rw [covariantDeriv_apply, cotangentTensorMap_one_apply, covariantDeriv_apply, covariantDerivAlong_comp_eq_of_isParallel he.isOpen h hy (he.differentiableAt hu hy) l]
  have h3 := covariantDerivAlong_comp_eq_of_isParallel he.isOpen (isParallel_cotangentTensor he.isOpen h) hx (he.differentiableAt (contDiffOn_covariantDeriv he hΓ hu) hx) i
  try simp only at h3
  unfold iteratedCovariantDerivTwo
  rw [covariantDeriv_apply, covariantDerivAlong_congr_of_eventuallyEq hev, h3, cotangentTensorMap_one_apply, covariantDeriv_apply]

theorem curvature_comp_eq_comp_curvature_of_isParallel (R : CurvatureIdentities) (he : e.IsSmoothOn U) (hΓ : ContDiffOn ℝ ∞ Γ U)
    (hΓ' : ContDiffOn ℝ ∞ Γ' U) (h : IsParallel e U Γ Γ' κ) (hx : x ∈ U) (i j : Fin 4) :
    curvature e Γ' x i j ∘L κ x = κ x ∘L curvature e Γ x i j := by
  ext v
  have hu : ContDiffOn ℝ ∞ (fun _ : RealFourSpace => v) U := contDiffOn_const
  have hκu : ContDiffOn ℝ ∞ (fun y => κ y v) U := h.contDiffOn.clm_apply contDiffOn_const
  have h1 := R.secondCovariantDeriv_sub_swap_eq_curvature he hΓ' hκu x hx i j
  have h2 := R.secondCovariantDeriv_sub_swap_eq_curvature he hΓ hu x hx i j
  have c1 := secondCovariantDeriv_comp_eq_of_isParallel he hΓ h hu hx i j
  have c2 := secondCovariantDeriv_comp_eq_of_isParallel he hΓ h hu hx j i
  try simp only at c1 c2
  simp only [ContinuousLinearMap.comp_apply]
  rw [← h1, ← h2, map_sub, c1, c2]

theorem isParallel_comp (hU : IsOpen U) {κ' : RealFourSpace → (W' →L[ℝ] W'')} (h : IsParallel e U Γ Γ' κ)
    (h' : IsParallel e U Γ' Γ'' κ') : IsParallel e U Γ Γ'' fun x => κ' x ∘L κ x := by
  refine ⟨h'.contDiffOn.clm_comp h.contDiffOn, fun x hx i => ?_⟩
  rw [Frame.directionalDeriv_clm_comp (differentiableAt_of_isParallel hU h' hx) (differentiableAt_of_isParallel hU h hx)]
  ext v
  have a1 := congrArg (fun L => L v) (h.frameDeriv_add_comp_eq_comp x hx i)
  have a2 := congrArg (fun L => L (κ x v)) (h'.frameDeriv_add_comp_eq_comp x hx i)
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply] at a1 a2 ⊢
  rw [← a1, map_add, ← a2]
  abel

theorem isParallel_adjoint (hU : IsOpen U) (hm : Γ.IsMetricOn U) (hm' : Γ'.IsMetricOn U)
    (h : IsParallel e U Γ Γ' κ) {κs : RealFourSpace → (W' →L[ℝ] W)} (hs : ContDiffOn ℝ ∞ κs U)
    (ha : ∀ x ∈ U, ∀ v w, ⟪κ x v, w⟫ = ⟪v, κs x w⟫) : IsParallel e U Γ' Γ κs := by
  refine ⟨hs, fun x hx i => ?_⟩
  have hk := differentiableAt_of_isParallel hU h hx
  have hks : DifferentiableAt ℝ κs x := (hs.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  ext w
  rw [← sub_eq_zero]
  have key : ∀ v, ⟪v, (e.directionalDeriv i κs x + Γ x i ∘L κs x) w - (κs x ∘L Γ' x i) w⟫ = 0 := by
    intro v
    have hd : e.directionalDeriv i (fun y => ⟪κ y v, w⟫) x = e.directionalDeriv i (fun y => ⟪v, κs y w⟫) x :=
      Frame.directionalDeriv_congr (Filter.eventuallyEq_of_mem (hU.mem_nhds hx) fun y hy => ha y hy v w) i
    rw [Frame.directionalDeriv_inner (hk.clm_apply (differentiableAt_const v)) (differentiableAt_const w),
      Frame.directionalDeriv_inner (differentiableAt_const v) (hks.clm_apply (differentiableAt_const w))] at hd
    simp only [Frame.directionalDeriv_const, inner_zero_left, inner_zero_right, add_zero, zero_add] at hd
    rw [← directionalDeriv_apply hk, ← directionalDeriv_apply hks] at hd
    have a1 := congrArg (fun L => L v) (h.frameDeriv_add_comp_eq_comp x hx i)
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply] at a1
    rw [eq_sub_of_add_eq a1, inner_sub_left] at hd
    have s1 := ha x hx (Γ x i v) w
    have s2 := hm.inner_apply_eq_neg x hx i v (κs x w)
    have s3 := hm'.inner_apply_eq_neg x hx i (κ x v) w
    have s4 := ha x hx v (Γ' x i w)
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, inner_sub_right,
      inner_add_right]
    linarith
  exact inner_self_eq_zero.mp (key _)

end ParallelBundleMap
end MonopoleEquations
