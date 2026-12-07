import MonopoleEquations.ConnectionsAndCurvature.SecondCovariantDerivCyclicIdentity
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace SelfDualFieldStrengthDivergence

theorem sum_smul_eq_zero_of_symm_of_antisymm {V : Type} [AddCommGroup V] [Module ℝ V] (r : Fin 4 → Fin 4 → ℝ)
    (hr : ∀ i j, r i j = r j i) (b : Fin 4 → Fin 4 → V) (hb : ∀ i j, b j i = -b i j) :
    ∑ i, ∑ j, r i j • b i j = 0 := by
  have h : ∑ i, ∑ j, r i j • b i j = -∑ i, ∑ j, r i j • b i j := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    rw [hr x y, hb y x, smul_neg]
  have h2 : (2 : ℝ) • ∑ i, ∑ j, r i j • b i j = 0 := by
    rw [two_smul]
    calc _ = ∑ i, ∑ j, r i j • b i j + -∑ i, ∑ j, r i j • b i j := congrArg (_ + ·) h
      _ = 0 := add_neg_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {e : Frame} {U : Set RealFourSpace}
  {x : RealFourSpace} {Γ : Connection W} {B : RealFourSpace → CotangentTensor (CotangentTensor W)}

theorem divergence_divergence_eq_sum_curvature (hRI : CurvatureIdentities) (hCT : CurvatureOfInducedConnections) (hRS : CurvatureTensorSymmetries) (hPA : ParallelMapProperties)
    (he : e.IsSmoothOn U) (hΓ : ContDiffOn ℝ ∞ Γ U) (hB : ContDiffOn ℝ ∞ B U)
    (hBs : ∀ x ∈ U, ∀ i j, B x j i = -B x i j) (hx : x ∈ U) :
    divergence e Γ (divergence e (Γ.cotangentTensor e) B) x = (1 / 2 : ℝ) • ∑ i, ∑ j, curvature e Γ x j i (B x i j) := by
  have hBs' : ∀ y ∈ U, ∀ p q, B y q p = -B y p q := fun y hy p q => hBs y hy p q
  have h1 : divergence e Γ (divergence e (Γ.cotangentTensor e) B) x = ∑ j, ∑ i, iteratedCovariantDerivTwo e ((Γ.cotangentTensor e).cotangentTensor e) B x j i i j := by
    show ∑ j, covariantDerivAlong e (Γ.cotangentTensor e) j (divergence e (Γ.cotangentTensor e) B) x j = _
    simp only [covariantDerivAlong_divergence_eq_sum hPA he hΓ hB hx, WithLp.ofLp_sum, Finset.sum_apply]
  have hric : ∀ i j, iteratedCovariantDerivTwo e ((Γ.cotangentTensor e).cotangentTensor e) B x j i - iteratedCovariantDerivTwo e ((Γ.cotangentTensor e).cotangentTensor e) B x i j =
      curvature e ((Γ.cotangentTensor e).cotangentTensor e) x j i (B x) := fun i j =>
    hRI.secondCovariantDeriv_sub_swap_eq_curvature he (contDiffOn_cotangentTensor he (contDiffOn_cotangentTensor he hΓ)) hB x hx j i
  have hsk := secondCovariantDeriv_swap_of_antisymm he hΓ hB hBs' hx
  have h2 : ∑ i, ∑ j, curvature e ((Γ.cotangentTensor e).cotangentTensor e) x j i (B x) i j =
      (2 : ℝ) • ∑ j, ∑ i, iteratedCovariantDerivTwo e ((Γ.cotangentTensor e).cotangentTensor e) B x j i i j := by
    have h0 : ∀ i j, curvature e ((Γ.cotangentTensor e).cotangentTensor e) x j i (B x) i j =
        iteratedCovariantDerivTwo e ((Γ.cotangentTensor e).cotangentTensor e) B x j i i j - iteratedCovariantDerivTwo e ((Γ.cotangentTensor e).cotangentTensor e) B x i j i j := fun i j => by
      rw [← hric]; rfl
    simp only [h0, Finset.sum_sub_distrib]
    have e1 : ∑ i, ∑ j, iteratedCovariantDerivTwo e ((Γ.cotangentTensor e).cotangentTensor e) B x j i i j =
        ∑ j, ∑ i, iteratedCovariantDerivTwo e ((Γ.cotangentTensor e).cotangentTensor e) B x j i i j := Finset.sum_comm
    have e2 : ∑ i, ∑ j, iteratedCovariantDerivTwo e ((Γ.cotangentTensor e).cotangentTensor e) B x i j i j =
        -∑ j, ∑ i, iteratedCovariantDerivTwo e ((Γ.cotangentTensor e).cotangentTensor e) B x j i i j := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun b _ => hsk a b b a
    rw [e1, e2, sub_neg_eq_add, two_smul]
  have z1 : ∑ i, ∑ j, ∑ l, e.curvatureTensor x j i j l • B x i l = 0 := by
    have hr : ∀ i l, ∑ j, e.curvatureTensor x j i j l = -e.contractedCurvature x i l := fun i l => by
      simp only [Frame.contractedCurvature, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun m _ => hRS.curvatureTensor_antisymm_last_pair he x hx m i l m
    have : ∑ i, ∑ j, ∑ l, e.curvatureTensor x j i j l • B x i l = ∑ i, ∑ l, (-e.contractedCurvature x i l) • B x i l := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => by rw [← hr, Finset.sum_smul]
    rw [this]
    simp only [neg_smul, Finset.sum_neg_distrib]
    rw [sum_smul_eq_zero_of_symm_of_antisymm _ (hRS.contractedCurvature_symm he x hx) _ (fun i j => hBs x hx i j), neg_zero]
  have z2 : ∑ i, ∑ j, ∑ l, e.curvatureTensor x j i i l • B x l j = 0 := by
    have hr : ∀ j l, ∑ i, e.curvatureTensor x j i i l = e.contractedCurvature x j l := fun j l => by
      simp only [Frame.contractedCurvature]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hRS.curvatureTensor_antisymm_first_pair e x i j i l, hRS.curvatureTensor_antisymm_last_pair he x hx i j l i, neg_neg]
    have : ∑ i, ∑ j, ∑ l, e.curvatureTensor x j i i l • B x l j = ∑ j, ∑ l, e.contractedCurvature x j l • (-B x j l) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => by rw [← hr, Finset.sum_smul, hBs x hx j l]
    rw [this]
    simp only [smul_neg, Finset.sum_neg_distrib]
    rw [sum_smul_eq_zero_of_symm_of_antisymm _ (hRS.contractedCurvature_symm he x hx) _ (fun i j => hBs x hx i j), neg_zero]
  have h3 : ∑ i, ∑ j, curvature e ((Γ.cotangentTensor e).cotangentTensor e) x j i (B x) i j = ∑ i, ∑ j, curvature e Γ x j i (B x i j) := by
    simp only [curvature_cotangentTensor_two_apply hCT he hΓ hx, Finset.sum_sub_distrib, z1, z2, sub_zero]
  rw [h1, ← h3, h2, smul_smul]
  norm_num

theorem divCovariantDeriv_eq_antisymmetrize_add_curvature (hRI : CurvatureIdentities) (hCT : CurvatureOfInducedConnections) (hPA : ParallelMapProperties)
    (he : e.IsSmoothOn U) (hΓ : ContDiffOn ℝ ∞ Γ U) (hB : ContDiffOn ℝ ∞ B U)
    (hBs : ∀ x ∈ U, ∀ i j, B x j i = -B x i j)
    (hbi : ∀ x ∈ U, ∀ i j k, covariantDeriv e ((Γ.cotangentTensor e).cotangentTensor e) B x i j k + covariantDeriv e ((Γ.cotangentTensor e).cotangentTensor e) B x j k i +
      covariantDeriv e ((Γ.cotangentTensor e).cotangentTensor e) B x k i j = 0) (hx : x ∈ U) (j k : Fin 4) :
    divCovariantDeriv e ((Γ.cotangentTensor e).cotangentTensor e) B x j k = antisymmetrize W (covariantDeriv e (Γ.cotangentTensor e) (divergence e (Γ.cotangentTensor e) B) x) j k +
      ∑ i, (curvature e ((Γ.cotangentTensor e).cotangentTensor e) x i j (B x) i k - curvature e ((Γ.cotangentTensor e).cotangentTensor e) x i k (B x) i j) := by
  have hBs' : ∀ y ∈ U, ∀ p q, B y q p = -B y p q := fun y hy p q => hBs y hy p q
  have hsk := secondCovariantDeriv_swap_of_antisymm he hΓ hB hBs' hx
  have hL : divCovariantDeriv e ((Γ.cotangentTensor e).cotangentTensor e) B x j k = ∑ i, iteratedCovariantDerivTwo e ((Γ.cotangentTensor e).cotangentTensor e) B x i i j k := by
    show (∑ i, covariantDeriv e (((Γ.cotangentTensor e).cotangentTensor e).cotangentTensor e) (covariantDeriv e ((Γ.cotangentTensor e).cotangentTensor e) B) x i i) j k = _
    simp only [WithLp.ofLp_sum, Finset.sum_apply]
    rfl
  have hA : ∀ i, iteratedCovariantDerivTwo e ((Γ.cotangentTensor e).cotangentTensor e) B x i i j k =
      -iteratedCovariantDerivTwo e ((Γ.cotangentTensor e).cotangentTensor e) B x i j k i - iteratedCovariantDerivTwo e ((Γ.cotangentTensor e).cotangentTensor e) B x i k i j := fun i => by
    have := cyclic_secondCovariantDeriv_eq_zero he hΓ hB hbi hx i i j k
    linear_combination (norm := module) this
  have hR : ∀ i a p q, iteratedCovariantDerivTwo e ((Γ.cotangentTensor e).cotangentTensor e) B x i a p q =
      iteratedCovariantDerivTwo e ((Γ.cotangentTensor e).cotangentTensor e) B x a i p q + curvature e ((Γ.cotangentTensor e).cotangentTensor e) x i a (B x) p q := fun i a p q => by
    have := congrArg (fun T : CotangentTensor (CotangentTensor W) => T p q)
      (hRI.secondCovariantDeriv_sub_swap_eq_curvature he (contDiffOn_cotangentTensor he (contDiffOn_cotangentTensor he hΓ)) hB x hx i a)
    simp only [PiLp.sub_apply] at this
    linear_combination (norm := module) this
  have hT1 : ∑ i, iteratedCovariantDerivTwo e ((Γ.cotangentTensor e).cotangentTensor e) B x j i k i = -covariantDeriv e (Γ.cotangentTensor e) (divergence e (Γ.cotangentTensor e) B) x j k := by
    rw [covariantDeriv_apply, covariantDerivAlong_divergence_eq_sum hPA he hΓ hB hx j]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => hsk j i i k
  have hT2 : ∑ i, iteratedCovariantDerivTwo e ((Γ.cotangentTensor e).cotangentTensor e) B x k i i j = covariantDeriv e (Γ.cotangentTensor e) (divergence e (Γ.cotangentTensor e) B) x k j := by
    rw [covariantDeriv_apply, covariantDerivAlong_divergence_eq_sum hPA he hΓ hB hx k]
    simp only [WithLp.ofLp_sum, Finset.sum_apply]
  have hC : ∀ i, curvature e ((Γ.cotangentTensor e).cotangentTensor e) x i j (B x) k i = -curvature e ((Γ.cotangentTensor e).cotangentTensor e) x i j (B x) i k :=
    fun i => curvature_cotangentTensor_two_swap_of_antisymm hCT he hΓ hx i j (B x) (hBs' x hx) i k
  rw [hL, antisymmetrize_apply]
  calc ∑ i, iteratedCovariantDerivTwo e ((Γ.cotangentTensor e).cotangentTensor e) B x i i j k
      = ∑ i, (-iteratedCovariantDerivTwo e ((Γ.cotangentTensor e).cotangentTensor e) B x j i k i - curvature e ((Γ.cotangentTensor e).cotangentTensor e) x i j (B x) k i -
          iteratedCovariantDerivTwo e ((Γ.cotangentTensor e).cotangentTensor e) B x k i i j - curvature e ((Γ.cotangentTensor e).cotangentTensor e) x i k (B x) i j) :=
        Finset.sum_congr rfl fun i _ => by rw [hA, hR i j k i, hR i k i j]; abel
    _ = -∑ i, iteratedCovariantDerivTwo e ((Γ.cotangentTensor e).cotangentTensor e) B x j i k i - ∑ i, curvature e ((Γ.cotangentTensor e).cotangentTensor e) x i j (B x) k i -
          ∑ i, iteratedCovariantDerivTwo e ((Γ.cotangentTensor e).cotangentTensor e) B x k i i j - ∑ i, curvature e ((Γ.cotangentTensor e).cotangentTensor e) x i k (B x) i j := by
        simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    _ = _ := by
        rw [hT1, hT2]
        simp only [hC, Finset.sum_neg_distrib, Finset.sum_sub_distrib]
        abel
end

section
variable {r s : ℕ} {e : Frame} {A a : GaugePotential r s} {x : RealFourSpace}

theorem fieldStrength_add (hA : DifferentiableAt ℝ A x) (ha : DifferentiableAt ℝ a x) (i j : Fin 4) :
    fieldStrength e (A + a) x i j = fieldStrength e A x i j + antisymmetrize _ (covariantDeriv e ((adjointConnection A).cotangentTensor e) a x) i j +
      InfinitesimalGaugeAlgebra.bracket (a x i) (a x j) := by
  have h1 : ∀ p q, e.directionalDeriv p (fun y => (A + a) y q) x =
      e.directionalDeriv p (fun y => A y q) x + e.directionalDeriv p (fun y => a y q) x := fun p q =>
    Frame.directionalDeriv_add (differentiableAt_component hA q) (differentiableAt_component ha q) p
  show e.directionalDeriv i (fun y => (A + a) y j) x - e.directionalDeriv j (fun y => (A + a) y i) x +
      InfinitesimalGaugeAlgebra.bracket ((A + a) x i) ((A + a) x j) - ∑ k, e.structureCoeff i j k x • (A + a) x k =
    (e.directionalDeriv i (fun y => A y j) x - e.directionalDeriv j (fun y => A y i) x + InfinitesimalGaugeAlgebra.bracket (A x i) (A x j) -
      ∑ k, e.structureCoeff i j k x • A x k) +
      (covariantDerivAlong e ((adjointConnection A).cotangentTensor e) i a x j - covariantDerivAlong e ((adjointConnection A).cotangentTensor e) j a x i) + InfinitesimalGaugeAlgebra.bracket (a x i) (a x j)
  rw [h1, h1, covariantDerivAlong_cotangentTensor_apply ha, covariantDerivAlong_cotangentTensor_apply ha]
  have hc : ∑ k, e.structureCoeff i j k x • a x k = ∑ k, e.connectionCoeff i j k x • a x k - ∑ k, e.connectionCoeff j i k x • a x k := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [← sub_smul, e.connectionCoeff_sub_swap]
  have hAa : (A + a) x = A x + a x := rfl
  simp only [hAa, PiLp.add_apply, map_add, ContinuousLinearMap.add_apply, smul_add,
    Finset.sum_add_distrib, covariantDerivAlong, adjointConnection, hc]
  rw [InfinitesimalGaugeAlgebra.bracket_anticomm (a x i) (A x j)]
  abel
end

end SelfDualFieldStrengthDivergence
end MonopoleEquations
