import MonopoleEquations.ConnectionsAndCurvature.ParallelAnticommutingSymbol
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace ParallelSymbolCovariantDeriv
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] {e : Frame} {U : Set RealFourSpace} {x : RealFourSpace}
  {Γ : Connection W} {Γ' : Connection W'} {γ : Fin 4 → (W →L[ℝ] W')} {γs : Fin 4 → (W' →L[ℝ] W)}

theorem covariantDerivAlong_firstOrderOperator [Fact ParallelMapProperties] {u : RealFourSpace → W} (he : e.IsSmoothOn U) (hΓ : ContDiffOn ℝ ∞ Γ U)
    (dt : HasParallelAnticommutingSymbol e U Γ Γ' γ γs) (hu : ContDiffOn ℝ ∞ u U) (hx : x ∈ U) (k : Fin 4) :
    covariantDerivAlong e Γ' k (covariantFirstOrderOperator e Γ γ u) x = ∑ j, γ j (iteratedCovariantDerivTwo e Γ u x k j) := by
  have hd : DifferentiableAt ℝ (covariantDeriv e Γ u) x := he.differentiableAt (contDiffOn_covariantDeriv he hΓ hu) hx
  have hf : covariantFirstOrderOperator e Γ γ u = fun y => (fun _ : RealFourSpace => principalSymbol γ) y (covariantDeriv e Γ u y) :=
    funext fun y => firstOrderOperator_eq_principalSymbol γ
  rw [hf, (Fact.out : ParallelMapProperties).covariantDerivAlong_map_eq he.isOpen dt.symbol_isParallel x hx hd k, principalSymbol_apply]
  rfl

theorem covariantDerivAlong_symbol_apply {u : RealFourSpace → W} (dt : HasParallelAnticommutingSymbol e U Γ Γ' γ γs) (hx : x ∈ U)
    (hu : DifferentiableAt ℝ u x) (i j : Fin 4) :
    covariantDerivAlong e Γ' i (fun y => γ j (u y)) x = γ j (covariantDerivAlong e Γ i u x) - ∑ k, e.connectionCoeff i k j x • γ k (u x) := by
  simp only [covariantDerivAlong]
  rw [Frame.directionalDeriv_continuousLinearMap (γ j) hu, connection_apply_symbol_of_isParallel dt.symbol_isParallel hx, map_add]
  abel

theorem sum_symbol_comp_eq_diag_add_skew (dt : HasParallelAnticommutingSymbol e U Γ Γ' γ γs) (B : Fin 4 → Fin 4 → W) :
    ∑ i, ∑ j, γs i (γ j (B i j)) =
      ∑ i, B i i + (1 / 2 : ℝ) • ∑ i, ∑ j, γs i (γ j (B i j - B j i)) := by
  set S := ∑ i, ∑ j, γs i (γ j (B i j))
  set S' := ∑ i, ∑ j, γs i (γ j (B j i))
  have h2 : S + S' = (2 : ℝ) • ∑ i, B i i := by
    have hs : S' = ∑ i, ∑ j, γs j (γ i (B i j)) := Finset.sum_comm
    rw [hs, ← Finset.sum_add_distrib]
    simp only [← Finset.sum_add_distrib, dt.adjoint_comp_add_adjoint_comp, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  have hsub : ∑ i, ∑ j, γs i (γ j (B i j - B j i)) = S - S' := by
    simp only [S, S', map_sub, Finset.sum_sub_distrib]
  rw [hsub]
  have hB : ∑ i, B i i = (1 / 2 : ℝ) • (S + S') := by rw [h2, smul_smul]; norm_num
  rw [hB]
  module
end ParallelSymbolCovariantDeriv
open ParallelSymbolCovariantDeriv
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] {e : Frame} {U : Set RealFourSpace}
  {Γ : Connection W} {Γ' : Connection W'} {γ : Fin 4 → (W →L[ℝ] W')} {γs : Fin 4 → (W' →L[ℝ] W)}

theorem firstOrderOperator_covariantDeriv_eq_add_curvature [Fact CurvatureIdentities] [Fact ParallelMapProperties] {u : RealFourSpace → W} (he : e.IsSmoothOn U)
    (hΓ : ContDiffOn ℝ ∞ Γ U) (dt : HasParallelAnticommutingSymbol e U Γ Γ' γ γs) (hu : ContDiffOn ℝ ∞ u U) (x : RealFourSpace)
    (hx : x ∈ U) (k : Fin 4) :
    covariantFirstOrderOperator e (Γ.cotangentTensor e) (fun i => pullbackTensorMap 1 (γ i)) (covariantDeriv e Γ u) x k =
      covariantDerivAlong e Γ' k (covariantFirstOrderOperator e Γ γ u) x + ∑ i, γ i (curvature e Γ x i k (u x)) := by
  rw [covariantDerivAlong_firstOrderOperator he hΓ dt hu hx k]
  have hr := (Fact.out : CurvatureIdentities).secondCovariantDeriv_sub_swap_eq_curvature he hΓ hu x hx
  have hl : covariantFirstOrderOperator e (Γ.cotangentTensor e) (fun i => pullbackTensorMap 1 (γ i)) (covariantDeriv e Γ u) x k =
      ∑ i, γ i (iteratedCovariantDerivTwo e Γ u x i k) := by
    simp only [covariantFirstOrderOperator, piLp_sum_apply, cotangentTensorMap_one_apply]; rfl
  rw [hl]
  simp only [← hr, map_sub, Finset.sum_sub_distrib]
  abel

theorem neg_firstOrderOperator_comp_eq_sub_curvature [Fact CurvatureIdentities] [Fact ParallelMapProperties] {u : RealFourSpace → W} (he : e.IsSmoothOn U)
    (hΓ : Γ.IsMetricOn U) (dt : HasParallelAnticommutingSymbol e U Γ Γ' γ γs) (hu : ContDiffOn ℝ ∞ u U) (x : RealFourSpace)
    (hx : x ∈ U) : -covariantFirstOrderOperator e Γ' γs (covariantFirstOrderOperator e Γ γ u) x =
      -divCovariantDeriv e Γ u x - (1 / 2 : ℝ) • ∑ i, ∑ j, γs i (γ j (curvature e Γ x i j (u x))) := by
  have hr := (Fact.out : CurvatureIdentities).secondCovariantDeriv_sub_swap_eq_curvature he hΓ.contDiffOn hu x hx
  have h1 : covariantFirstOrderOperator e Γ' γs (covariantFirstOrderOperator e Γ γ u) x = ∑ i, ∑ j, γs i (γ j (iteratedCovariantDerivTwo e Γ u x i j)) := by
    simp only [covariantFirstOrderOperator]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← map_sum]
    exact congrArg _ (covariantDerivAlong_firstOrderOperator he hΓ.contDiffOn dt hu hx i)
  rw [h1, sum_symbol_comp_eq_diag_add_skew dt, traceSecondCovariantDeriv_eq_sum]
  simp only [hr]
  abel

theorem divergence_inner_symbol_eq_inner_add_inner (hΓ' : Γ'.IsMetricOn U) (dt : HasParallelAnticommutingSymbol e U Γ Γ' γ γs) {u : RealFourSpace → W}
    {v : RealFourSpace → W'} (x : RealFourSpace) (hx : x ∈ U) (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) :
    divergence e (0 : Connection ℝ) (fun y => WithLp.toLp 2 fun i => ⟪γ i (u y), v y⟫) x =
      ⟪covariantFirstOrderOperator e Γ γ u x, v x⟫ + ⟪u x, covariantFirstOrderOperator e Γ' γs v x⟫ := by
  have hgu : ∀ j, DifferentiableAt ℝ (fun y => γ j (u y)) x := fun j =>
    (γ j).differentiableAt.comp x hu
  have hw : DifferentiableAt ℝ (fun y => (WithLp.toLp 2 fun i => ⟪γ i (u y), v y⟫ : CotangentTensor ℝ)) x := by
    rw [differentiableAt_piLp]
    intro i
    exact (hgu i).inner ℝ hv
  have hterm : ∀ i, covariantDeriv e ((0 : Connection ℝ).cotangentTensor e)
      (fun y => (WithLp.toLp 2 fun i => ⟪γ i (u y), v y⟫ : CotangentTensor ℝ)) x i i =
      ⟪γ i (covariantDerivAlong e Γ i u x), v x⟫ + ⟪γ i (u x), covariantDerivAlong e Γ' i v x⟫ := by
    intro i
    rw [covariantDeriv_apply, covariantDerivAlong_cotangentTensor_apply hw]
    have h0 : covariantDerivAlong e (0 : Connection ℝ) i
        (fun y => (WithLp.toLp 2 fun i => ⟪γ i (u y), v y⟫ : CotangentTensor ℝ) i) x =
        e.directionalDeriv i (fun y => ⟪γ i (u y), v y⟫) x := by
      simp [covariantDerivAlong]
    rw [h0, directionalDeriv_inner_of_isMetricOn hΓ' hx (hgu i) hv, covariantDerivAlong_symbol_apply dt hx hu]
    have hz : ∑ k, e.connectionCoeff i k i x * ⟪γ k (u x), v x⟫ + ∑ k, e.connectionCoeff i i k x * ⟪γ k (u x), v x⟫ = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [Frame.connectionCoeff_swap_right e i i k]; ring
    simp only [inner_sub_left, sum_inner, inner_smul_left, smul_eq_mul,
      RCLike.conj_to_real]
    linear_combination (-1 : ℝ) * hz
  simp only [divergence, hterm]
  simp only [Finset.sum_add_distrib, covariantFirstOrderOperator, sum_inner, inner_sum, dt.inner_apply_eq_inner_adjoint]

theorem firstOrderOperatorIdentities_holds [Fact CurvatureIdentities] [Fact ParallelMapProperties] : FirstOrderOperatorIdentities where
  neg_firstOrderOperator_comp_eq he hΓ _ dt hu x hx := neg_firstOrderOperator_comp_eq_sub_curvature he hΓ dt hu x hx
  hasParallelAnticommutingSymbol_symm hΓ hΓ' dt := hasParallelAnticommutingSymbol_symm hΓ hΓ' dt
  hasParallelAnticommutingSymbol_cotangentTensor dt := hasParallelAnticommutingSymbol_cotangentTensor dt
  hasParallelAnticommutingSymbol_orthogonalSum d1 d2 := hasParallelAnticommutingSymbol_orthogonalSum d1 d2
  covariantFirstOrderOperator_comm he hΓ dt hu x hx k := firstOrderOperator_covariantDeriv_eq_add_curvature he hΓ dt hu x hx k
  divergence_inner_eq _ hΓ' dt x hx hu hv := divergence_inner_symbol_eq_inner_add_inner hΓ' dt x hx hu hv

instance instFactFirstOrderOperatorIdentities [Fact CurvatureIdentities] [Fact ParallelMapProperties] :
    Fact FirstOrderOperatorIdentities := ⟨firstOrderOperatorIdentities_holds⟩

end MonopoleEquations
