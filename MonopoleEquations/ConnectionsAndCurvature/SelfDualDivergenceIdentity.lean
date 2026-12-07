import MonopoleEquations.ConnectionsAndCurvature.SelfDualDecompositionIdentities
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace SelfDualDivergenceIdentity

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem sum_selfDualInclusion_antisymmetrize_eq_of_cyclic (B : Fin 4 → CotangentTensor (CotangentTensor W)) (hB : ∀ i j k, B i j k + B j k i + B k i j = 0) :
    ∑ i, selfDualToTwoTensor W (selfDualComponents W (antisymmetrize W (B i))) i = ∑ i, antiSelfDualInclusion W (antiSelfDualComponents W (antisymmetrize W (B i))) i := by
  refine PiLp.ext fun k => ?_
  simp only [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [selfDualToTwoTensor, antiSelfDualInclusion, selfDualComponents, antiSelfDualComponents, piLpCLM_apply, Fin.sum_univ_four, Fin.sum_univ_three]
  fin_cases k <;> simp [quaternionBasis, imCoords, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
  all_goals first
    | linear_combination (norm := module) hB 1 2 3 - hB 1 3 2
    | linear_combination (norm := module) hB 1 3 2 - hB 1 2 3
    | linear_combination (norm := module) hB 0 2 3 - hB 0 3 2
    | linear_combination (norm := module) hB 0 3 2 - hB 0 2 3
    | linear_combination (norm := module) hB 0 1 3 - hB 0 3 1
    | linear_combination (norm := module) hB 0 3 1 - hB 0 1 3
    | linear_combination (norm := module) hB 0 1 2 - hB 0 2 1

theorem antisymmetrize_half_smul_antisymmetrize (X : CotangentTensor (CotangentTensor W)) : antisymmetrize W ((1 / 2 : ℝ) • antisymmetrize W X) = antisymmetrize W X := by
  refine PiLp.ext fun i => PiLp.ext fun j => ?_
  simp only [antisymmetrize_apply, PiLp.smul_apply]
  module

theorem sum_selfDual_eq_sum_antiSelfDual_of_cyclic_eq_zero (Bf : Fin 4 → CotangentTensor (CotangentTensor W))
    (h : ∀ i j k, (Bf i j k - Bf i k j) + (Bf j k i - Bf j i k) + (Bf k i j - Bf k j i) = 0) :
    ∑ i, selfDualToTwoTensor W (selfDualComponents W (antisymmetrize W (Bf i))) i = ∑ i, antiSelfDualInclusion W (antiSelfDualComponents W (antisymmetrize W (Bf i))) i := by
  have := sum_selfDualInclusion_antisymmetrize_eq_of_cyclic (fun i => (1 / 2 : ℝ) • antisymmetrize W (Bf i)) fun i j k => by
    simp only [PiLp.smul_apply, antisymmetrize_apply, ← smul_add]
    rw [h i j k, smul_zero]
  simpa only [antisymmetrize_half_smul_antisymmetrize] using this
end

theorem norm_selfDualPart_antisymmetrize_sq (C : CotangentTensor (CotangentTensor ℝ)) : ‖selfDualComponents ℝ (antisymmetrize ℝ C)‖ ^ 2 = 2 * ⟪C, selfDualToTwoTensor ℝ (selfDualComponents ℝ (antisymmetrize ℝ C))⟫ := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [PiLp.inner_apply, Real.norm_eq_abs, sq_abs, Fin.sum_univ_four, Fin.sum_univ_three]
  simp [selfDualToTwoTensor, selfDualComponents, piLpCLM_apply, Fin.sum_univ_three, quaternionBasis, imCoords, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul]
  ring

theorem norm_antiSelfDualPart_antisymmetrize_sq (C : CotangentTensor (CotangentTensor ℝ)) : ‖antiSelfDualComponents ℝ (antisymmetrize ℝ C)‖ ^ 2 = 2 * ⟪C, antiSelfDualInclusion ℝ (antiSelfDualComponents ℝ (antisymmetrize ℝ C))⟫ := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [PiLp.inner_apply, Real.norm_eq_abs, sq_abs, Fin.sum_univ_four, Fin.sum_univ_three]
  simp [antiSelfDualInclusion, antiSelfDualComponents, piLpCLM_apply, Fin.sum_univ_three, quaternionBasis, imCoords, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul]
  ring

theorem curvature_zero (e : Frame) (x : RealFourSpace) (i j : Fin 4) : curvature e (0 : Connection ℝ) x i j = 0 := by
  simp [curvature]

variable {e : Frame} {U : Set RealFourSpace} {x : RealFourSpace} {α : RealFourSpace → RealFourSpace}

theorem secondCovariantDeriv_cyclic_antisymm_sum_eq_zero (hRI : CurvatureIdentities) (hCT : CurvatureOfInducedConnections) (hRS : CurvatureTensorSymmetries) (he : e.IsSmoothOn U)
    (hα : ContDiffOn ℝ ∞ α U) (hx : x ∈ U) (i j k : Fin 4) :
    (iteratedCovariantDerivTwo e ((0 : Connection ℝ).cotangentTensor e) α x i j k - iteratedCovariantDerivTwo e ((0 : Connection ℝ).cotangentTensor e) α x i k j) +
      (iteratedCovariantDerivTwo e ((0 : Connection ℝ).cotangentTensor e) α x j k i - iteratedCovariantDerivTwo e ((0 : Connection ℝ).cotangentTensor e) α x j i k) +
      (iteratedCovariantDerivTwo e ((0 : Connection ℝ).cotangentTensor e) α x k i j - iteratedCovariantDerivTwo e ((0 : Connection ℝ).cotangentTensor e) α x k j i) = 0 := by
  have hΓs : ContDiffOn ℝ ∞ ((0 : Connection ℝ).cotangentTensor e) U := contDiffOn_cotangentTensor he contDiffOn_const
  have hR : ∀ i j k, iteratedCovariantDerivTwo e ((0 : Connection ℝ).cotangentTensor e) α x i j k - iteratedCovariantDerivTwo e ((0 : Connection ℝ).cotangentTensor e) α x j i k =
      -∑ l, e.curvatureTensor x i j k l * α x l := by
    intro i j k
    have h1 := hRI.secondCovariantDeriv_sub_swap_eq_curvature he hΓs hα x hx i j
    have h2 := hCT.curvature_cotangentTensor_apply (W := ℝ) (Γ := 0) he contDiffOn_const x hx i j (α x) k
    have h3 : iteratedCovariantDerivTwo e ((0 : Connection ℝ).cotangentTensor e) α x i j k - iteratedCovariantDerivTwo e ((0 : Connection ℝ).cotangentTensor e) α x j i k =
        (iteratedCovariantDerivTwo e ((0 : Connection ℝ).cotangentTensor e) α x i j - iteratedCovariantDerivTwo e ((0 : Connection ℝ).cotangentTensor e) α x j i) k := rfl
    rw [h3, h1, h2, curvature_zero]
    simp
  have hb : ∑ l, e.curvatureTensor x i j k l * α x l + ∑ l, e.curvatureTensor x j k i l * α x l +
      ∑ l, e.curvatureTensor x k i j l * α x l = 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun l _ => by
      rw [← add_mul, ← add_mul, hRS.curvatureTensor_cyclic_sum_eq_zero he x hx i j k l, zero_mul]
  linear_combination hR i j k + hR j k i + hR k i j - hb

theorem divergence_selfDualInclusion_selfDualPart (hFA : TwoFormDecomposition) (hPA : ParallelMapProperties) (he : e.IsSmoothOn U) (hα : ContDiffOn ℝ ∞ α U)
    (hx : x ∈ U) : divergence e ((0 : Connection ℝ).cotangentTensor e)
      (fun y => selfDualToTwoTensor ℝ (selfDualComponents ℝ (antisymmetrize ℝ (covariantDeriv e ((0 : Connection ℝ).cotangentTensor e) α y)))) x =
      ∑ i, selfDualToTwoTensor ℝ (selfDualComponents ℝ (antisymmetrize ℝ (iteratedCovariantDerivTwo e ((0 : Connection ℝ).cotangentTensor e) α x i))) i := by
  have hpar := hPA.isParallel_comp he.isOpen (hFA.inclusions_projections_isParallel e U (0 : Connection ℝ)).2.2.1 (hFA.inclusions_projections_isParallel e U (0 : Connection ℝ)).1
  have hcov : ContDiffOn ℝ ∞ (covariantDeriv e ((0 : Connection ℝ).cotangentTensor e) α) U :=
    contDiffOn_covariantDeriv he (contDiffOn_cotangentTensor he contDiffOn_const) hα
  unfold divergence
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [covariantDeriv_apply, show (fun y => selfDualToTwoTensor ℝ (selfDualComponents ℝ (antisymmetrize ℝ (covariantDeriv e ((0 : Connection ℝ).cotangentTensor e) α y)))) =
    fun y => (fun _ => selfDualToTwoTensor ℝ ∘L (selfDualComponents ℝ ∘L antisymmetrize ℝ)) y (covariantDeriv e ((0 : Connection ℝ).cotangentTensor e) α y) from rfl,
    hPA.covariantDerivAlong_map_eq he.isOpen hpar x hx (he.differentiableAt hcov hx) i]
  rfl

theorem divergence_antiSelfDualInclusion_antiSelfDualPart (hFA : TwoFormDecomposition) (hPA : ParallelMapProperties) (he : e.IsSmoothOn U) (hα : ContDiffOn ℝ ∞ α U)
    (hx : x ∈ U) : divergence e ((0 : Connection ℝ).cotangentTensor e)
      (fun y => antiSelfDualInclusion ℝ (antiSelfDualComponents ℝ (antisymmetrize ℝ (covariantDeriv e ((0 : Connection ℝ).cotangentTensor e) α y)))) x =
      ∑ i, antiSelfDualInclusion ℝ (antiSelfDualComponents ℝ (antisymmetrize ℝ (iteratedCovariantDerivTwo e ((0 : Connection ℝ).cotangentTensor e) α x i))) i := by
  have hpar := hPA.isParallel_comp he.isOpen (hFA.inclusions_projections_isParallel e U (0 : Connection ℝ)).2.2.2 (hFA.inclusions_projections_isParallel e U (0 : Connection ℝ)).2.1
  have hcov : ContDiffOn ℝ ∞ (covariantDeriv e ((0 : Connection ℝ).cotangentTensor e) α) U :=
    contDiffOn_covariantDeriv he (contDiffOn_cotangentTensor he contDiffOn_const) hα
  unfold divergence
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [covariantDeriv_apply, show (fun y => antiSelfDualInclusion ℝ (antiSelfDualComponents ℝ (antisymmetrize ℝ (covariantDeriv e ((0 : Connection ℝ).cotangentTensor e) α y)))) =
    fun y => (fun _ => antiSelfDualInclusion ℝ ∘L (antiSelfDualComponents ℝ ∘L antisymmetrize ℝ)) y (covariantDeriv e ((0 : Connection ℝ).cotangentTensor e) α y) from rfl,
    hPA.covariantDerivAlong_map_eq he.isOpen hpar x hx (he.differentiableAt hcov hx) i]
  rfl

theorem divergence_selfDual_eq_divergence_antiSelfDual (hRI : CurvatureIdentities) (hCT : CurvatureOfInducedConnections) (hRS : CurvatureTensorSymmetries) (hFA : TwoFormDecomposition) (hPA : ParallelMapProperties)
    (he : e.IsSmoothOn U) (hα : ContDiffOn ℝ ∞ α U) (hx : x ∈ U) :
    divergence e ((0 : Connection ℝ).cotangentTensor e) (fun y => selfDualToTwoTensor ℝ (selfDualComponents ℝ (antisymmetrize ℝ (covariantDeriv e ((0 : Connection ℝ).cotangentTensor e) α y)))) x =
    divergence e ((0 : Connection ℝ).cotangentTensor e) (fun y => antiSelfDualInclusion ℝ (antiSelfDualComponents ℝ (antisymmetrize ℝ (covariantDeriv e ((0 : Connection ℝ).cotangentTensor e) α y)))) x := by
  rw [divergence_selfDualInclusion_selfDualPart hFA hPA he hα hx, divergence_antiSelfDualInclusion_antiSelfDualPart hFA hPA he hα hx]
  exact sum_selfDual_eq_sum_antiSelfDual_of_cyclic_eq_zero _ fun i j k => secondCovariantDeriv_cyclic_antisymm_sum_eq_zero hRI hCT hRS he hα hx i j k

end SelfDualDivergenceIdentity
end MonopoleEquations
