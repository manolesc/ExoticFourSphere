import MonopoleEquations.ConnectionsAndCurvature.WedgePairingSelfDualParts
import MonopoleEquations.ConnectionsAndCurvature.SelfDualDivergenceIdentity
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace WedgePairingCalculus

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {e : Frame} {U : Set RealFourSpace}
  {x : RealFourSpace}

theorem covariantDerivAlong_zero (χ : RealFourSpace → ℝ) (i : Fin 4) : covariantDerivAlong e (0 : Connection ℝ) i χ x = e.directionalDeriv i χ x := by
  simp [covariantDerivAlong]
theorem covariantDeriv_zero_apply (χ : RealFourSpace → ℝ) (i : Fin 4) : covariantDeriv e (0 : Connection ℝ) χ x i = e.directionalDeriv i χ x := by
  simp [covariantDeriv, covariantDerivAlong]

theorem extDerivOneForm_smul {Γ : Connection W} {χ : RealFourSpace → ℝ} {α : RealFourSpace → CotangentTensor W} (hχ : DifferentiableAt ℝ χ x)
    (hα : DifferentiableAt ℝ α x) :
    extDerivOneForm e Γ (fun y => χ y • α y) x = χ x • extDerivOneForm e Γ α x + wedgeOneForm (covariantDeriv e (0 : Connection ℝ) χ x) (α x) := by
  have hc : ∀ i, covariantDerivAlong e (Γ.cotangentTensor e) i (fun y => χ y • α y) x =
      e.directionalDeriv i χ x • α x + χ x • covariantDerivAlong e (Γ.cotangentTensor e) i α x := fun i => covariantDerivAlong_smul hχ hα i
  refine PiLp.ext fun i => PiLp.ext fun j => ?_
  simp only [extDerivOneForm, antisymmetrize_apply, covariantDeriv_apply, hc, PiLp.add_apply, PiLp.smul_apply, wedgeOneForm, covariantDerivAlong_zero,
    PiLp.toLp_apply]
  module

theorem isParallel_smul_sub {W' : Type} [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] {Γ : Connection W}
    {Γ' : Connection W'} {κ1 κ2 : W →L[ℝ] W'} (c : ℝ) (h1 : IsParallel e U Γ Γ' (fun _ => κ1))
    (h2 : IsParallel e U Γ Γ' (fun _ => κ2)) : IsParallel e U Γ Γ' (fun _ => c • (κ1 - κ2)) := by
  refine ⟨contDiffOn_const, fun y hy i => ?_⟩
  have e1 := h1.frameDeriv_add_comp_eq_comp y hy i
  have e2 := h2.frameDeriv_add_comp_eq_comp y hy i
  simp only [Frame.directionalDeriv_const, zero_add] at e1 e2 ⊢
  rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_sub,
    ContinuousLinearMap.sub_comp, e1, e2]

theorem secondCovariantDeriv_cyclic_alternating_sum_eq_zero (hRI : CurvatureIdentities) (hCT : CurvatureOfInducedConnections) (hRS : CurvatureTensorSymmetries) {α : RealFourSpace → CotangentTensor W} (he : e.IsSmoothOn U)
    (hα : ContDiffOn ℝ ∞ α U) (hx : x ∈ U) (i j k : Fin 4) :
    (iteratedCovariantDerivTwo e ((0 : Connection W).cotangentTensor e) α x i j k - iteratedCovariantDerivTwo e ((0 : Connection W).cotangentTensor e) α x i k j) +
      (iteratedCovariantDerivTwo e ((0 : Connection W).cotangentTensor e) α x j k i - iteratedCovariantDerivTwo e ((0 : Connection W).cotangentTensor e) α x j i k) +
      (iteratedCovariantDerivTwo e ((0 : Connection W).cotangentTensor e) α x k i j - iteratedCovariantDerivTwo e ((0 : Connection W).cotangentTensor e) α x k j i) = 0 := by
  have hΓs : ContDiffOn ℝ ∞ ((0 : Connection W).cotangentTensor e) U := contDiffOn_cotangentTensor he contDiffOn_const
  have hR : ∀ i j k, iteratedCovariantDerivTwo e ((0 : Connection W).cotangentTensor e) α x i j k - iteratedCovariantDerivTwo e ((0 : Connection W).cotangentTensor e) α x j i k =
      -∑ l, e.curvatureTensor x i j k l • α x l := by
    intro i j k
    have h1 := hRI.secondCovariantDeriv_sub_swap_eq_curvature he hΓs hα x hx i j
    have h2 := hCT.curvature_cotangentTensor_apply (W := W) (Γ := 0) he contDiffOn_const x hx i j (α x) k
    have h3 : iteratedCovariantDerivTwo e ((0 : Connection W).cotangentTensor e) α x i j k - iteratedCovariantDerivTwo e ((0 : Connection W).cotangentTensor e) α x j i k =
        (iteratedCovariantDerivTwo e ((0 : Connection W).cotangentTensor e) α x i j - iteratedCovariantDerivTwo e ((0 : Connection W).cotangentTensor e) α x j i) k := rfl
    have h0 : curvature e (0 : Connection W) x i j = 0 := by simp [curvature]
    rw [h3, h1, h2, h0]
    simp
  have hb : ∑ l, e.curvatureTensor x i j k l • α x l + ∑ l, e.curvatureTensor x j k i l • α x l +
      ∑ l, e.curvatureTensor x k i j l • α x l = 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun l _ => by
      rw [← add_smul, ← add_smul, hRS.curvatureTensor_cyclic_sum_eq_zero he x hx i j k l, zero_smul]
  linear_combination (norm := module) hR i j k + hR j k i + hR k i j - hb

theorem isClosedTwoFormOn_extDerivOneForm_and_exact (hRI : CurvatureIdentities) (hCT : CurvatureOfInducedConnections) (hRS : CurvatureTensorSymmetries) (hPA : ParallelMapProperties) {α : RealFourSpace → CotangentTensor W}
    {f : RealFourSpace → W} (he : e.IsSmoothOn U) :
    (ContDiffOn ℝ ∞ α U → IsClosedTwoFormOn e 0 U (extDerivOneForm e 0 α)) ∧
    (ContDiffOn ℝ ∞ f U → ∀ x ∈ U, extDerivOneForm e 0 (covariantDeriv e 0 f) x = 0) := by
  refine ⟨fun hα => ⟨?_, ?_, ?_⟩, fun hf x hx => ?_⟩
  · exact (antisymmetrize W).contDiff.comp_contDiffOn (contDiffOn_covariantDeriv he (contDiffOn_cotangentTensor he contDiffOn_const) hα)
  · intro x _ i j
    simp only [extDerivOneForm, antisymmetrize_apply, neg_sub]
  · intro x hx i j k
    have hC : ContDiffOn ℝ ∞ (covariantDeriv e ((0 : Connection W).cotangentTensor e) α) U :=
      contDiffOn_covariantDeriv he (contDiffOn_cotangentTensor he contDiffOn_const) hα
    have hp := (hPA.isParallel_trace_transpose_antisymmetrize e U (0 : Connection W)).2.2
    have key : ∀ a, covariantDeriv e (((0 : Connection W).cotangentTensor e).cotangentTensor e) (extDerivOneForm e 0 α) x a =
        antisymmetrize W (iteratedCovariantDerivTwo e ((0 : Connection W).cotangentTensor e) α x a) := by
      intro a
      rw [covariantDeriv_apply, show extDerivOneForm e 0 α = fun y => (fun _ => antisymmetrize W) y (covariantDeriv e ((0 : Connection W).cotangentTensor e) α y)
        from rfl, hPA.covariantDerivAlong_map_eq he.isOpen hp x hx (he.differentiableAt hC hx) a]
      rfl
    rw [key, key, key]
    simp only [antisymmetrize_apply]
    have := secondCovariantDeriv_cyclic_alternating_sum_eq_zero hRI hCT hRS he hα hx i j k
    rw [← this]
  · refine PiLp.ext fun i => PiLp.ext fun j => ?_
    have h1 := hRI.secondCovariantDeriv_sub_swap_eq_curvature (Γ := (0 : Connection W)) he contDiffOn_const hf x hx i j
    have h0 : curvature e (0 : Connection W) x i j = 0 := by simp [curvature]
    rw [h0] at h1
    simp only [extDerivOneForm, antisymmetrize_apply]
    exact h1

theorem divergence_selfDualMinusAntiSelfDual_eq_zero (hFA : TwoFormDecomposition) (hPA : ParallelMapProperties) {Γ : Connection W} {b : RealFourSpace → CotangentTensor (CotangentTensor W)}
    (he : e.IsSmoothOn U) (hΓ : ContDiffOn ℝ ∞ Γ U) (hb : IsClosedTwoFormOn e Γ U b) :
    ∀ x ∈ U, divergence e (Γ.cotangentTensor e) (fun y => selfDualMinusAntiSelfDual W (b y)) x = 0 := by
  intro x hx
  obtain ⟨κ, hκ⟩ : ∃ κ : CotangentTensor (CotangentTensor W) →L[ℝ] CotangentTensor (CotangentTensor W),
      κ = (1 / 2 : ℝ) • (selfDualToTwoTensor W ∘L (selfDualComponents W ∘L antisymmetrize W) - antiSelfDualInclusion W ∘L (antiSelfDualComponents W ∘L antisymmetrize W)) := ⟨_, rfl⟩
  have hpP := hPA.isParallel_comp he.isOpen (hFA.inclusions_projections_isParallel e U Γ).2.2.1 (hFA.inclusions_projections_isParallel e U Γ).1
  have hpM := hPA.isParallel_comp he.isOpen (hFA.inclusions_projections_isParallel e U Γ).2.2.2 (hFA.inclusions_projections_isParallel e U Γ).2.1
  have hpar : IsParallel e U ((Γ.cotangentTensor e).cotangentTensor e) ((Γ.cotangentTensor e).cotangentTensor e) (fun _ => κ) := hκ ▸ isParallel_smul_sub _ hpP hpM
  have hev : (fun y => selfDualMinusAntiSelfDual W (b y)) =ᶠ[𝓝 x] fun y => (fun _ => κ) y (b y) := by
    filter_upwards [he.isOpen.mem_nhds hx] with y hy
    have h2 : antisymmetrize W (b y) = (2 : ℝ) • b y := (hFA.eq_selfDual_add_antiSelfDual_of_skew (b y) (hb.2.1 y hy)).2.2
    simp only [hκ, smul_apply, sub_apply, ContinuousLinearMap.comp_apply, h2, map_smul,
      selfDualMinusAntiSelfDual_apply]
    module
  rw [(divergence_congr hev).eq_of_nhds]
  unfold divergence
  have hc : ∀ a, covariantDeriv e ((Γ.cotangentTensor e).cotangentTensor e) (fun y => (fun _ => κ) y (b y)) x a =
      κ (covariantDeriv e ((Γ.cotangentTensor e).cotangentTensor e) b x a) := fun a =>
    hPA.covariantDerivAlong_map_eq he.isOpen hpar x hx (he.differentiableAt hb.1 hx) a
  rw [Finset.sum_congr rfl fun a _ => congrArg (fun t : CotangentTensor (CotangentTensor W) => t a) (hc a)]
  simp only [hκ, smul_apply, sub_apply, ContinuousLinearMap.comp_apply, PiLp.smul_apply,
    PiLp.sub_apply]
  rw [← Finset.smul_sum, Finset.sum_sub_distrib,
    SelfDualDivergenceIdentity.sum_selfDualInclusion_antisymmetrize_eq_of_cyclic (fun a => covariantDeriv e ((Γ.cotangentTensor e).cotangentTensor e) b x a) fun i j k => hb.2.2 x hx i j k,
    sub_self, smul_zero]

theorem wedgePairing_extDerivOneForm_eq_two_mul_divergence (hFA : TwoFormDecomposition) (hPA : ParallelMapProperties) (hSC : ScalarIdentities) {Γ : Connection W} {α : RealFourSpace → CotangentTensor W}
    {b : RealFourSpace → CotangentTensor (CotangentTensor W)} (he : e.IsSmoothOn U) (hΓ : Γ.IsMetricOn U) (hα : ContDiffOn ℝ ∞ α U)
    (hb : IsClosedTwoFormOn e Γ U b) : ∀ x ∈ U, wedgePairing (extDerivOneForm e Γ α x) (b x) =
      2 * divergence e (0 : Connection ℝ) (fun y => WithLp.toLp 2 fun i => ⟪α y, selfDualMinusAntiSelfDual W (b y) i⟫) x := by
  intro x hx
  have hd : DifferentiableAt ℝ (fun y => selfDualMinusAntiSelfDual W (b y)) x :=
    (selfDualMinusAntiSelfDual W).differentiableAt.comp x (he.differentiableAt hb.1 hx)
  have h1 := hSC.divergence_inner (e := e) (u := α) (w := fun y => selfDualMinusAntiSelfDual W (b y)) (hΓ.cotangentTensor he) x hx
    (he.differentiableAt hα hx) hd
  rw [h1, divergence_selfDualMinusAntiSelfDual_eq_zero hFA hPA he hΓ.contDiffOn hb x hx, inner_zero_right, add_zero]
  have hskew : ∀ i j, antisymmetrize W (covariantDeriv e (Γ.cotangentTensor e) α x) j i = -antisymmetrize W (covariantDeriv e (Γ.cotangentTensor e) α x) i j := by
    intro i j; simp only [antisymmetrize_apply, neg_sub]
  rw [extDerivOneForm, wedgePairing_eq_inner hFA _ _ hskew, inner_antisymmetrize _ _ (selfDualMinusAntiSelfDual_apply_swap hFA _)]
end

end WedgePairingCalculus
end MonopoleEquations
