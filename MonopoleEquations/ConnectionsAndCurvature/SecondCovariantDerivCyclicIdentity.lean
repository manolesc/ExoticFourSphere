import MonopoleEquations.ConnectionsAndCurvature.SelfDualFieldStrengthDivergence
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace SelfDualFieldStrengthDivergence

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {e : Frame} {U : Set RealFourSpace}
  {x : RealFourSpace} {Γ : Connection W} {B : RealFourSpace → CotangentTensor (CotangentTensor W)}

theorem curvature_cotangentTensor_two_apply (hCT : CurvatureOfInducedConnections) (he : e.IsSmoothOn U) (hΓ : ContDiffOn ℝ ∞ Γ U) (hx : x ∈ U)
    (i j : Fin 4) (w : CotangentTensor (CotangentTensor W)) (p q : Fin 4) :
    curvature e ((Γ.cotangentTensor e).cotangentTensor e) x i j w p q = curvature e Γ x i j (w p q) -
      ∑ l, e.curvatureTensor x i j q l • w p l - ∑ l, e.curvatureTensor x i j p l • w l q := by
  rw [hCT.curvature_cotangentTensor_apply he (contDiffOn_cotangentTensor he hΓ) x hx i j w p, PiLp.sub_apply, hCT.curvature_cotangentTensor_apply he hΓ x hx i j (w p) q]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply]

theorem curvature_cotangentTensor_two_swap_of_antisymm (hCT : CurvatureOfInducedConnections) (he : e.IsSmoothOn U) (hΓ : ContDiffOn ℝ ∞ Γ U) (hx : x ∈ U)
    (i j : Fin 4) (w : CotangentTensor (CotangentTensor W)) (hw : ∀ p q, w q p = -w p q) (p q : Fin 4) :
    curvature e ((Γ.cotangentTensor e).cotangentTensor e) x i j w q p = -curvature e ((Γ.cotangentTensor e).cotangentTensor e) x i j w p q := by
  rw [curvature_cotangentTensor_two_apply hCT he hΓ hx, curvature_cotangentTensor_two_apply hCT he hΓ hx, hw p q, map_neg]
  have h1 : ∑ l, e.curvatureTensor x i j p l • w q l = -∑ l, e.curvatureTensor x i j p l • w l q := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun l _ => by rw [hw l q, smul_neg]
  have h2 : ∑ l, e.curvatureTensor x i j q l • w l p = -∑ l, e.curvatureTensor x i j q l • w p l := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun l _ => by rw [hw p l, smul_neg]
  rw [h1, h2]; abel

theorem secondCovariantDeriv_swap_of_antisymm (he : e.IsSmoothOn U) (hΓ : ContDiffOn ℝ ∞ Γ U) (hB : ContDiffOn ℝ ∞ B U)
    (hBs : ∀ y ∈ U, ∀ p q, B y q p = -B y p q) (hx : x ∈ U) (a b p q : Fin 4) :
    iteratedCovariantDerivTwo e ((Γ.cotangentTensor e).cotangentTensor e) B x a b q p = -iteratedCovariantDerivTwo e ((Γ.cotangentTensor e).cotangentTensor e) B x a b p q := by
  have hC : ContDiffOn ℝ ∞ (covariantDeriv e ((Γ.cotangentTensor e).cotangentTensor e) B) U := contDiffOn_covariantDeriv he (contDiffOn_cotangentTensor he (contDiffOn_cotangentTensor he hΓ)) hB
  have hCd : DifferentiableAt ℝ (covariantDeriv e ((Γ.cotangentTensor e).cotangentTensor e) B) x := he.differentiableAt hC hx
  have hCb : ContDiffOn ℝ ∞ (fun y => covariantDeriv e ((Γ.cotangentTensor e).cotangentTensor e) B y b) U := contDiffOn_piLp_iff.1 hC b
  have hsk : ∀ y ∈ U, ∀ m p q, covariantDeriv e ((Γ.cotangentTensor e).cotangentTensor e) B y m q p = -covariantDeriv e ((Γ.cotangentTensor e).cotangentTensor e) B y m p q :=
    fun y hy m p q => covariantDerivAlong_swap_of_antisymm he.isOpen hy hBs (he.differentiableAt hB hy) m p q
  show covariantDerivAlong e (((Γ.cotangentTensor e).cotangentTensor e).cotangentTensor e) a (covariantDeriv e ((Γ.cotangentTensor e).cotangentTensor e) B) x b q p =
    -covariantDerivAlong e (((Γ.cotangentTensor e).cotangentTensor e).cotangentTensor e) a (covariantDeriv e ((Γ.cotangentTensor e).cotangentTensor e) B) x b p q
  rw [covariantDerivAlong_cotangentTensor_apply hCd, PiLp.sub_apply, PiLp.sub_apply, PiLp.sub_apply, PiLp.sub_apply,
    covariantDerivAlong_swap_of_antisymm he.isOpen hx (fun y hy p q => hsk y hy b p q) (he.differentiableAt hCb hx) a p q]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, hsk x hx _ p q, smul_neg,
    Finset.sum_neg_distrib]
  abel

theorem covariantDerivAlong_divergence_eq_sum (hPA : ParallelMapProperties) (he : e.IsSmoothOn U) (hΓ : ContDiffOn ℝ ∞ Γ U)
    (hB : ContDiffOn ℝ ∞ B U) (hx : x ∈ U) (j : Fin 4) :
    covariantDerivAlong e (Γ.cotangentTensor e) j (divergence e (Γ.cotangentTensor e) B) x = ∑ i, iteratedCovariantDerivTwo e ((Γ.cotangentTensor e).cotangentTensor e) B x j i i := by
  have hCd : DifferentiableAt ℝ (covariantDeriv e ((Γ.cotangentTensor e).cotangentTensor e) B) x :=
    he.differentiableAt (contDiffOn_covariantDeriv he (contDiffOn_cotangentTensor he (contDiffOn_cotangentTensor he hΓ)) hB) hx
  have hpar := (hPA.isParallel_trace_transpose_antisymmetrize e U (Γ.cotangentTensor e)).1
  have hfun : divergence e (Γ.cotangentTensor e) B = fun y =>
      (fun _ => ∑ i, cotangentTensorEntry (CotangentTensor W) i i) y (covariantDeriv e ((Γ.cotangentTensor e).cotangentTensor e) B y) := by
    funext y
    simp only [divergence, ContinuousLinearMap.sum_apply, cotangentTensorEntry_apply]
  rw [hfun, hPA.covariantDerivAlong_map_eq he.isOpen hpar x hx hCd j]
  simp only [ContinuousLinearMap.sum_apply, cotangentTensorEntry_apply]
  rfl

theorem cyclic_secondCovariantDeriv_eq_zero (he : e.IsSmoothOn U) (hΓ : ContDiffOn ℝ ∞ Γ U) (hB : ContDiffOn ℝ ∞ B U)
    (hbi : ∀ y ∈ U, ∀ i j k, covariantDeriv e ((Γ.cotangentTensor e).cotangentTensor e) B y i j k + covariantDeriv e ((Γ.cotangentTensor e).cotangentTensor e) B y j k i +
      covariantDeriv e ((Γ.cotangentTensor e).cotangentTensor e) B y k i j = 0) (hx : x ∈ U) (a i j k : Fin 4) :
    iteratedCovariantDerivTwo e ((Γ.cotangentTensor e).cotangentTensor e) B x a i j k + iteratedCovariantDerivTwo e ((Γ.cotangentTensor e).cotangentTensor e) B x a j k i +
      iteratedCovariantDerivTwo e ((Γ.cotangentTensor e).cotangentTensor e) B x a k i j = 0 := by
  have hC : ContDiffOn ℝ ∞ (covariantDeriv e ((Γ.cotangentTensor e).cotangentTensor e) B) U := contDiffOn_covariantDeriv he (contDiffOn_cotangentTensor he (contDiffOn_cotangentTensor he hΓ)) hB
  have hCd : DifferentiableAt ℝ (covariantDeriv e ((Γ.cotangentTensor e).cotangentTensor e) B) x := he.differentiableAt hC hx
  have hCc : ∀ p q r, DifferentiableAt ℝ (fun y => covariantDeriv e ((Γ.cotangentTensor e).cotangentTensor e) B y p q r) x := fun p q r =>
    he.differentiableAt (contDiffOn_piLp_iff.1 (contDiffOn_piLp_iff.1 (contDiffOn_piLp_iff.1 hC p) q) r) hx
  show covariantDerivAlong e (((Γ.cotangentTensor e).cotangentTensor e).cotangentTensor e) a (covariantDeriv e ((Γ.cotangentTensor e).cotangentTensor e) B) x i j k +
    covariantDerivAlong e (((Γ.cotangentTensor e).cotangentTensor e).cotangentTensor e) a (covariantDeriv e ((Γ.cotangentTensor e).cotangentTensor e) B) x j k i +
    covariantDerivAlong e (((Γ.cotangentTensor e).cotangentTensor e).cotangentTensor e) a (covariantDeriv e ((Γ.cotangentTensor e).cotangentTensor e) B) x k i j = 0
  rw [covariantDerivAlong_cotangentTensor_three_apply hCd, covariantDerivAlong_cotangentTensor_three_apply hCd, covariantDerivAlong_cotangentTensor_three_apply hCd]
  have hev : (fun y => covariantDeriv e ((Γ.cotangentTensor e).cotangentTensor e) B y i j k + covariantDeriv e ((Γ.cotangentTensor e).cotangentTensor e) B y j k i +
      covariantDeriv e ((Γ.cotangentTensor e).cotangentTensor e) B y k i j) =ᶠ[𝓝 x] fun _ => 0 :=
    Filter.eventually_of_mem (he.isOpen.mem_nhds hx) fun y hy => hbi y hy i j k
  have hs : covariantDerivAlong e Γ a (fun y => covariantDeriv e ((Γ.cotangentTensor e).cotangentTensor e) B y i j k) x +
      covariantDerivAlong e Γ a (fun y => covariantDeriv e ((Γ.cotangentTensor e).cotangentTensor e) B y j k i) x +
      covariantDerivAlong e Γ a (fun y => covariantDeriv e ((Γ.cotangentTensor e).cotangentTensor e) B y k i j) x = 0 := by
    rw [← covariantDerivAlong_add (hCc i j k) (hCc j k i), ← covariantDerivAlong_add ((hCc i j k).fun_add (hCc j k i)) (hCc k i j),
      (covariantDerivAlong_congr (e := e) (Γ := Γ) hev a).eq_of_nhds]
    simp [covariantDerivAlong]
  have l1 : ∑ m, e.connectionCoeff a i m x • covariantDeriv e ((Γ.cotangentTensor e).cotangentTensor e) B x m j k +
      ∑ m, e.connectionCoeff a i m x • covariantDeriv e ((Γ.cotangentTensor e).cotangentTensor e) B x j k m +
      ∑ m, e.connectionCoeff a i m x • covariantDeriv e ((Γ.cotangentTensor e).cotangentTensor e) B x k m j = 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun m _ => by rw [← smul_add, ← smul_add, hbi x hx m j k, smul_zero]
  have l2 : ∑ m, e.connectionCoeff a j m x • covariantDeriv e ((Γ.cotangentTensor e).cotangentTensor e) B x i m k +
      ∑ m, e.connectionCoeff a j m x • covariantDeriv e ((Γ.cotangentTensor e).cotangentTensor e) B x m k i +
      ∑ m, e.connectionCoeff a j m x • covariantDeriv e ((Γ.cotangentTensor e).cotangentTensor e) B x k i m = 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [← smul_add, ← smul_add]
    refine smul_eq_zero.2 (Or.inr ?_)
    rw [← hbi x hx m k i]; abel
  have l3 : ∑ m, e.connectionCoeff a k m x • covariantDeriv e ((Γ.cotangentTensor e).cotangentTensor e) B x i j m +
      ∑ m, e.connectionCoeff a k m x • covariantDeriv e ((Γ.cotangentTensor e).cotangentTensor e) B x j m i +
      ∑ m, e.connectionCoeff a k m x • covariantDeriv e ((Γ.cotangentTensor e).cotangentTensor e) B x m i j = 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [← smul_add, ← smul_add]
    refine smul_eq_zero.2 (Or.inr ?_)
    rw [← hbi x hx m i j]; abel
  linear_combination (norm := module) hs - l1 - l2 - l3
end

end SelfDualFieldStrengthDivergence
end MonopoleEquations
