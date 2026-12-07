import MonopoleEquations.ConnectionsAndCurvature.DivergenceCalculus
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace CovariantDerivativeCalculus
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {e : Frame} {U : Set RealFourSpace}
  {x : RealFourSpace} {Γ : Connection W}

def curvatureApplied (e : Frame) (Γ : Connection W) (u : RealFourSpace → W) (y : RealFourSpace) : CotangentTensor (CotangentTensor W) :=
  WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => curvature e Γ y i j (u y)

def transpose (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] :
    CotangentTensor (CotangentTensor W) →L[ℝ] CotangentTensor (CotangentTensor W) := piLpCLM fun i => piLpCLM fun j => cotangentTensorEntry W j i

theorem transpose_apply (B : CotangentTensor (CotangentTensor W)) (i j : Fin 4) : transpose W B i j = B j i := rfl

def trace (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] : CotangentTensor (CotangentTensor W) →L[ℝ] W :=
  ∑ i, cotangentTensorEntry W i i

theorem trace_apply (B : CotangentTensor (CotangentTensor W)) : trace W B = ∑ i, B i i := by
  simp [trace]

theorem contDiffOn_curvatureApplied (he : e.IsSmoothOn U) (hΓ : ContDiffOn ℝ ∞ Γ U) {u : RealFourSpace → W}
    (hu : ContDiffOn ℝ ∞ u U) : ContDiffOn ℝ ∞ (curvatureApplied e Γ u) U :=
  contDiffOn_toLp fun i => contDiffOn_toLp fun j => (contDiffOn_curvature he hΓ i j).clm_apply hu

theorem divCovariantDeriv_covariantDeriv_apply [Fact CurvatureIdentities] [Fact CurvatureOfInducedConnections] [Fact CurvatureTensorSymmetries] [Fact ParallelMapProperties] {u : RealFourSpace → W}
    (he : e.IsSmoothOn U) (hΓ : ContDiffOn ℝ ∞ Γ U) (hu : ContDiffOn ℝ ∞ u U) (hx : x ∈ U)
    (k : Fin 4) :
    divCovariantDeriv e (Γ.cotangentTensor e) (covariantDeriv e Γ u) x k = covariantDerivAlong e Γ k (divCovariantDeriv e Γ u) x +
      ∑ l, e.contractedCurvature x k l • covariantDerivAlong e Γ l u x + ∑ i, curvature e Γ x i k (covariantDerivAlong e Γ i u x) +
      divergence e (Γ.cotangentTensor e) (curvatureApplied e Γ u) x k := by
  have RI : CurvatureIdentities := Fact.out
  have CT : CurvatureOfInducedConnections := Fact.out
  have RS : CurvatureTensorSymmetries := Fact.out
  have PA : ParallelMapProperties := Fact.out
  have hΓ' := contDiffOn_cotangentTensor he hΓ
  have hv := contDiffOn_covariantDeriv he hΓ hu
  have hw : ContDiffOn ℝ ∞ (iteratedCovariantDerivTwo e Γ u) U := contDiffOn_secondCovariantDeriv he hΓ hu
  have hwx := he.differentiableAt hw hx
  have hA : ∀ i, covariantDerivAlong e ((Γ.cotangentTensor e).cotangentTensor e) i (iteratedCovariantDerivTwo e Γ u) x =
      transpose W (covariantDerivAlong e ((Γ.cotangentTensor e).cotangentTensor e) i (iteratedCovariantDerivTwo e Γ u) x) + covariantDerivAlong e ((Γ.cotangentTensor e).cotangentTensor e) i (curvatureApplied e Γ u) x := by
    intro i
    have hPar : IsParallel e U ((Γ.cotangentTensor e).cotangentTensor e) ((Γ.cotangentTensor e).cotangentTensor e) (fun _ => transpose W) := (PA.isParallel_trace_transpose_antisymmetrize e U Γ).2.1
    have hev : iteratedCovariantDerivTwo e Γ u =ᶠ[𝓝 x] fun y => transpose W (iteratedCovariantDerivTwo e Γ u y) + curvatureApplied e Γ u y := by
      filter_upwards [he.isOpen.mem_nhds hx] with y hy
      refine PiLp.ext fun a => PiLp.ext fun b => ?_
      have := RI.secondCovariantDeriv_sub_swap_eq_curvature he hΓ hu y hy a b
      rw [PiLp.add_apply, PiLp.add_apply, transpose_apply]
      change iteratedCovariantDerivTwo e Γ u y a b = iteratedCovariantDerivTwo e Γ u y b a + curvature e Γ y a b (u y)
      rw [← this]; abel
    have e1 := (covariantDerivAlong_congr (e := e) (Γ := (Γ.cotangentTensor e).cotangentTensor e) hev i).eq_of_nhds
    have hd : DifferentiableAt ℝ (fun y => transpose W (iteratedCovariantDerivTwo e Γ u y)) x :=
      (transpose W).differentiableAt.comp x hwx
    rw [covariantDerivAlong_add hd (he.differentiableAt (contDiffOn_curvatureApplied he hΓ hu) hx), PA.covariantDerivAlong_map_eq he.isOpen hPar x hx hwx i] at e1
    exact e1
  have hB : ∀ i, covariantDerivAlong e ((Γ.cotangentTensor e).cotangentTensor e) i (iteratedCovariantDerivTwo e Γ u) x k i =
      covariantDerivAlong e ((Γ.cotangentTensor e).cotangentTensor e) k (iteratedCovariantDerivTwo e Γ u) x i i +
        (curvature e Γ x i k (covariantDerivAlong e Γ i u x) - ∑ l, e.curvatureTensor x i k i l • covariantDerivAlong e Γ l u x) := by
    intro i
    have h1 := RI.secondCovariantDeriv_sub_swap_eq_curvature he hΓ' hv x hx i k
    have h2 := congrArg (fun z : CotangentTensor W => z i) h1
    simp only [PiLp.sub_apply] at h2
    rw [CT.curvature_cotangentTensor_apply he hΓ x hx i k (covariantDeriv e Γ u x) i] at h2
    change covariantDerivAlong e ((Γ.cotangentTensor e).cotangentTensor e) i (iteratedCovariantDerivTwo e Γ u) x k i -
      covariantDerivAlong e ((Γ.cotangentTensor e).cotangentTensor e) k (iteratedCovariantDerivTwo e Γ u) x i i = _ at h2
    simp only [covariantDeriv_apply] at h2
    rw [← h2]; abel
  have hC : ∑ i, covariantDerivAlong e ((Γ.cotangentTensor e).cotangentTensor e) k (iteratedCovariantDerivTwo e Γ u) x i i = covariantDerivAlong e Γ k (divCovariantDeriv e Γ u) x := by
    have hPt : IsParallel e U ((Γ.cotangentTensor e).cotangentTensor e) Γ (fun _ => trace W) := (PA.isParallel_trace_transpose_antisymmetrize e U Γ).1
    have h := PA.covariantDerivAlong_map_eq he.isOpen hPt x hx hwx k
    have hl : (fun y => trace W (iteratedCovariantDerivTwo e Γ u y)) = divCovariantDeriv e Γ u :=
      funext fun y => by rw [trace_apply, traceSecondCovariantDeriv_eq_sum]
    rw [hl] at h
    rw [h, trace_apply]
  have hric : ∑ l, e.contractedCurvature x k l • covariantDerivAlong e Γ l u x =
      -∑ i, ∑ l, e.curvatureTensor x i k i l • covariantDerivAlong e Γ l u x := by
    have hs : ∀ i l, e.curvatureTensor x i k l i = -e.curvatureTensor x i k i l := fun i l => RS.curvatureTensor_antisymm_last_pair he x hx i k i l
    simp only [Frame.contractedCurvature, Finset.sum_smul, hs, neg_smul, Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
  have hL : divCovariantDeriv e (Γ.cotangentTensor e) (covariantDeriv e Γ u) x k =
      ∑ i, covariantDerivAlong e ((Γ.cotangentTensor e).cotangentTensor e) i (iteratedCovariantDerivTwo e Γ u) x i k :=
    cotangentTensor_sum_apply Finset.univ (fun i => covariantDerivAlong e ((Γ.cotangentTensor e).cotangentTensor e) i (iteratedCovariantDerivTwo e Γ u) x i) k
  have hD : divergence e (Γ.cotangentTensor e) (curvatureApplied e Γ u) x k = ∑ i, covariantDerivAlong e ((Γ.cotangentTensor e).cotangentTensor e) i (curvatureApplied e Γ u) x i k :=
    cotangentTensor_sum_apply Finset.univ (fun i => covariantDerivAlong e ((Γ.cotangentTensor e).cotangentTensor e) i (curvatureApplied e Γ u) x i) k
  have hterm : ∀ i, covariantDerivAlong e ((Γ.cotangentTensor e).cotangentTensor e) i (iteratedCovariantDerivTwo e Γ u) x i k =
      covariantDerivAlong e ((Γ.cotangentTensor e).cotangentTensor e) k (iteratedCovariantDerivTwo e Γ u) x i i +
        (curvature e Γ x i k (covariantDerivAlong e Γ i u x) - ∑ l, e.curvatureTensor x i k i l • covariantDerivAlong e Γ l u x) +
        covariantDerivAlong e ((Γ.cotangentTensor e).cotangentTensor e) i (curvatureApplied e Γ u) x i k := by
    intro i
    rw [hA i, PiLp.add_apply, PiLp.add_apply, transpose_apply, hB i]
  rw [hL, hD, Finset.sum_congr rfl fun i _ => hterm i, hric, ← hC]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  abel

end CovariantDerivativeCalculus
end MonopoleEquations
