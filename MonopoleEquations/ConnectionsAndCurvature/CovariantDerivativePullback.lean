import MonopoleEquations.ConnectionsAndCurvature.ParallelTensorMaps
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace IsometryCovariantPullback
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

variable {e e' : Frame} {U U' : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace} {O : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)} {x : RealFourSpace}

theorem covariantDerivAlong_pullback [Fact LocalIsometryNaturality] [Fact ParallelMapProperties] {Γ : Connection W} {Γ' : Connection W'} {κ : RealFourSpace → (W' →L[ℝ] W)}
    {u : RealFourSpace → W} {u' : RealFourSpace → W'} (hI : e.IsLocalIsometry U e' U' ψ O) (hκ : IsParallel e U (Γ'.pullback ψ O) Γ κ)
    (hu' : ContDiffOn ℝ ∞ u' U') (hu : ∀ y ∈ U, u y = κ y (u' (ψ y))) (hx : x ∈ U) (i : Fin 4) :
    covariantDerivAlong e Γ i u x = κ x (∑ j, O x (EuclideanSpace.single i (1 : ℝ)) j • covariantDerivAlong e' Γ' j u' (ψ x)) := by
  have hU := hI.source_smoothOn.isOpen
  have hev : u =ᶠ[𝓝 x] fun y => κ y (u' (ψ y)) := Filter.eventuallyEq_of_mem (hU.mem_nhds hx) hu
  rw [(covariantDerivAlong_congr hev i).eq_of_nhds]
  have hψ : DifferentiableAt ℝ ψ x := hI.source_smoothOn.differentiableAt hI.contDiffOn hx
  have hu'd : DifferentiableAt ℝ u' (ψ x) := hI.target_smoothOn.differentiableAt hu' (hI.mapsTo hx)
  have hc : DifferentiableAt ℝ (fun y => u' (ψ y)) x := hu'd.comp x hψ
  rw [(Fact.out : ParallelMapProperties).covariantDerivAlong_map_eq hU hκ x hx hc i]
  congr 1
  unfold covariantDerivAlong
  rw [(Fact.out : LocalIsometryNaturality).directionalDeriv_comp hI x hx hu'd i]
  simp [Connection.pullback, Finset.sum_add_distrib, smul_add]

theorem covariantDeriv_pullback [Fact LocalIsometryNaturality] [Fact ParallelMapProperties] {Γ : Connection W} {Γ' : Connection W'} {κ : RealFourSpace → (W' →L[ℝ] W)}
    {u : RealFourSpace → W} {u' : RealFourSpace → W'} (hI : e.IsLocalIsometry U e' U' ψ O) (hκ : IsParallel e U (Γ'.pullback ψ O) Γ κ)
    (hu' : ContDiffOn ℝ ∞ u' U') (hu : ∀ y ∈ U, u y = κ y (u' (ψ y))) (hx : x ∈ U) :
    covariantDeriv e Γ u x = pullbackTensorMap (O x) (κ x) (covariantDeriv e' Γ' u' (ψ x)) := by
  ext i
  rw [covariantDeriv_apply, covariantDerivAlong_pullback hI hκ hu' hu hx, cotangentTensorMap_apply]
  simp [map_sum, map_smul]

theorem iteratedCovariantDerivTensor_pullback [Fact LocalIsometryNaturality] [Fact ParallelMapProperties] {Γ : Connection W} {Γ' : Connection W'} {κ : RealFourSpace → (W' →L[ℝ] W)}
    {u : RealFourSpace → W} {u' : RealFourSpace → W'} (hI : e.IsLocalIsometry U e' U' ψ O) (hκ : IsParallel e U (Γ'.pullback ψ O) Γ κ)
    (hΓ' : ContDiffOn ℝ ∞ Γ' U') (hu' : ContDiffOn ℝ ∞ u' U') (hu : ∀ y ∈ U, u y = κ y (u' (ψ y)))
    (k : ℕ) : ∀ x ∈ U, iteratedCovariantDerivTensor e Γ k u x = iteratedTensorMap k (O x) (κ x) (iteratedCovariantDerivTensor e' Γ' k u' (ψ x)) := by
  induction k with
  | zero =>
    intro x hx; ext I
    simp [iteratedTensorMap_apply, iteratedCovariantDerivTensor, hu x hx]
  | succ k ih =>
    intro x hx; ext I
    rw [iteratedCovariantDeriv_succ_apply, covariantDerivAlong_pullback hI ((isParallel_cotangentTensorMap_and_iteratedTensorMap hI hκ).2 k) (contDiffOn_iteratedCovariantDeriv hI.target_smoothOn hΓ' hu' k) ih hx]
    rw [iteratedTensorMap_apply, iteratedTensorMap_apply, ← (Fin.consEquiv fun _ => Fin 4).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      iteratedCovariantDeriv_succ_apply, Fin.tail_cons, Fin.tail]
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, map_sum, map_smul,
      Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun J _ => ?_
    rw [mul_comm]

theorem divergence_pullback [Fact LocalIsometryNaturality] [Fact ParallelMapProperties] {Γ : Connection W} {Γ' : Connection W'} {κ : RealFourSpace → (W' →L[ℝ] W)}
    {w : RealFourSpace → CotangentTensor W} {w' : RealFourSpace → CotangentTensor W'} (hI : e.IsLocalIsometry U e' U' ψ O)
    (hκ : IsParallel e U (Γ'.pullback ψ O) Γ κ) (hw' : ContDiffOn ℝ ∞ w' U')
    (hw : ∀ y ∈ U, w y = pullbackTensorMap (O y) (κ y) (w' (ψ y))) (hx : x ∈ U) :
    divergence e Γ w x = κ x (divergence e' Γ' w' (ψ x)) := by
  unfold divergence
  rw [covariantDeriv_pullback hI (isParallel_cotangentTensorMap_and_iteratedTensorMap hI hκ).1 hw' hw hx]
  simp only [cotangentTensorMap_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
    map_sum, map_smul, Finset.smul_sum, smul_smul]
  have ho := sum_apply_mul_apply_eq_ite_of_isometry_transpose (hI.norm_frameChange_apply x hx)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, ho, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem curvature_pullback [Fact LocalIsometryNaturality] [Fact ParallelMapProperties] [Fact CurvatureIdentities] {Γ' : Connection W'}
    (hI : e.IsLocalIsometry U e' U' ψ O) (hΓ' : ContDiffOn ℝ ∞ Γ' U') (hx : x ∈ U) (i j : Fin 4) :
    curvature e (Γ'.pullback ψ O) x i j = ∑ k, ∑ l, (O x (EuclideanSpace.single i (1 : ℝ)) k * O x (EuclideanSpace.single j (1 : ℝ)) l) • curvature e' Γ' (ψ x) k l := by
  refine ContinuousLinearMap.ext fun v => ?_
  have hP := ((Fact.out : LocalIsometryNaturality).isMetricOn_pullback hI).1 hΓ'
  have hpar : IsParallel e U (Γ'.pullback ψ O) (Γ'.pullback ψ O) (fun _ => (1 : W' →L[ℝ] W')) :=
    ⟨contDiffOn_const, fun y hy a => by
      rw [Frame.directionalDeriv_const, zero_add]; exact ContinuousLinearMap.ext fun _ => rfl⟩
  have h1 : ∀ y ∈ U, covariantDeriv e (Γ'.pullback ψ O) (fun _ => v) y =
      pullbackTensorMap (O y) 1 (covariantDeriv e' Γ' (fun _ => v) (ψ y)) :=
    fun y hy => covariantDeriv_pullback (κ := fun _ => (1 : W' →L[ℝ] W')) (u := fun _ => v) (u' := fun _ => v) hI hpar
      contDiffOn_const (fun _ _ => (ContinuousLinearMap.one_apply v).symm) hy
  have h2 := covariantDeriv_pullback (κ := fun y => pullbackTensorMap (O y) (1 : W' →L[ℝ] W'))
    (u := covariantDeriv e (Γ'.pullback ψ O) (fun _ => v)) (u' := covariantDeriv e' Γ' (fun _ => v))
    hI (isParallel_cotangentTensorMap_and_iteratedTensorMap hI hpar).1 (contDiffOn_covariantDeriv hI.target_smoothOn hΓ' contDiffOn_const) h1 hx
  have r := (Fact.out : CurvatureIdentities).secondCovariantDeriv_sub_swap_eq_curvature hI.source_smoothOn hP (u := fun _ => v) contDiffOn_const x hx i j
  have r' := (Fact.out : CurvatureIdentities).secondCovariantDeriv_sub_swap_eq_curvature hI.target_smoothOn hΓ' (u := fun _ => v) contDiffOn_const (ψ x) (hI.mapsTo hx)
  beta_reduce at r r'
  rw [← r]
  unfold iteratedCovariantDerivTwo at r' ⊢
  rw [h2]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, ← r']
  simp only [cotangentTensorMap_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
    ContinuousLinearMap.one_apply, Finset.smul_sum, smul_smul, smul_sub, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]

end IsometryCovariantPullback
end MonopoleEquations
