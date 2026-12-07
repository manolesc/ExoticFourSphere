import MonopoleEquations.APrioriEstimates.APrioriHypotheses
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace OrbitDefectEstimate

theorem functionBoundedOn_mono {u : RealFourSpace → ℝ} {S : Set RealFourSpace} {k k' : ℕ} {K K' : ℝ} (h : IteratedFDerivBoundedOn u S k K) (hk : k' ≤ k)
    (hK : K ≤ K') : IteratedFDerivBoundedOn u S k' K' := fun x hx j hj => (h x hx j (hj.trans hk)).trans hK

theorem frameBoundedOn_mono {e : Frame} {S : Set RealFourSpace} {k k' : ℕ} {K K' : ℝ} (h : FrameBoundedOn e S k K) (hk : k' ≤ k)
    (hK : K ≤ K') : FrameBoundedOn e S k' K' := fun x hx =>
  ⟨(h x hx).1.trans hK, fun j hj => ((h x hx).2 j (hj.trans hk)).trans hK⟩

theorem continuousOn_volumeDensity {e : Frame} {U : Set RealFourSpace} (h : e.IsSmoothOn U) : ContinuousOn e.volumeDensity U := by
  have hc : ContinuousOn (fun x => (e x).det) U :=
    ContinuousLinearMap.continuous_det.comp_continuousOn h.contDiffOn.continuousOn
  refine (hc.abs).inv₀ fun x hx => ?_
  obtain ⟨E, hE⟩ := h.isInvertible x hx
  rw [abs_ne_zero, ← hE]
  exact (LinearEquiv.isUnit_det' E.toLinearEquiv).ne_zero

theorem volumeDensity_nonneg (e : Frame) (x : RealFourSpace) : 0 ≤ e.volumeDensity x := inv_nonneg.2 (abs_nonneg _)

theorem exists_volumeDensity_le_of_norm_coframe_le (K : ℝ) : ∃ M : ℝ, ∀ (e : Frame) (x : RealFourSpace), (e x).IsInvertible → ‖e.coframe x‖ ≤ K →
    e.volumeDensity x ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : RealFourSpace →L[ℝ] RealFourSpace) K).exists_bound_of_continuousOn
    ContinuousLinearMap.continuous_det.continuousOn
  refine ⟨M, fun e x hi hx => ?_⟩
  obtain ⟨E, hE⟩ := hi
  have hco : e.coframe x = (E.symm : RealFourSpace →L[ℝ] RealFourSpace) := by
    rw [Frame.coframe, ← hE, ContinuousLinearMap.inverse_equiv]
  have hdet : e.volumeDensity x = |(E.symm : RealFourSpace →L[ℝ] RealFourSpace).det| := by
    rw [Frame.volumeDensity, ← hE, ContinuousLinearEquiv.det_coe_symm, abs_inv]
  rw [hdet, ← hco]
  have := hM (e.coframe x) (by simpa using hx)
  rwa [Real.norm_eq_abs] at this

theorem integral_ball_le_integral_unitBall {g : RealFourSpace → ℝ} {ρ : ℝ} (hρ : ρ ≤ 1) (hcont : ContinuousOn g (ball 0 1))
    (hb : ∃ M, ∀ x ∈ ball (0 : RealFourSpace) 1, ‖g x‖ ≤ M) (h0 : ∀ x ∈ ball (0 : RealFourSpace) 1, 0 ≤ g x) :
    ∫ x in ball (0 : RealFourSpace) ρ, g x ≤ ∫ x in ball (0 : RealFourSpace) 1, g x := by
  obtain ⟨M, hM⟩ := hb
  have hint : IntegrableOn g (ball (0 : RealFourSpace) 1) :=
    IntegrableOn.of_bound measure_ball_lt_top
      (hcont.aestronglyMeasurable measurableSet_ball) M (ae_restrict_of_forall_mem measurableSet_ball hM)
  exact setIntegral_mono_set hint (ae_restrict_of_forall_mem measurableSet_ball h0)
    (ball_subset_ball hρ).eventuallyLE

theorem isPinnedSolution_congr_cutoff {D : LocalConfiguration 2 2 RepresentationSpace} {n : RepresentationSpace → RankTwoGaugeAlgebra} {f ρ ρ' lam : RealFourSpace → ℝ} (h : D.IsPinnedSolution n f ρ lam)
    (hρ : ∀ x ∈ D.domain, ρ x = ρ' x) (hs : ContDiffOn ℝ ∞ ρ' D.domain) : D.IsPinnedSolution n f ρ' lam where
  isSmooth := h.isSmooth
  contDiffOn_f := h.contDiffOn_f
  contDiffOn_rho := hs
  contDiffOn_lam := h.contDiffOn_lam
  curvatureResidual_eq a x hx := by rw [h.curvatureResidual_eq a x hx]; simp only [curvatureEquationRhs, hρ x hx]
  chiralOperator_eq x hx := by rw [h.chiralOperator_eq x hx]; simp only [chiralEquationRhs, hρ x hx]

theorem chiralEquationRhs_sub (e : Frame) (f ρ ρ' : RealFourSpace → ℝ) (z : RealFourSpace × RepresentationSpace) :
    chiralEquationRhs e f ρ z - chiralEquationRhs e f ρ' z = (ρ z.1 - ρ' z.1) • ∑ i, bifundamentalDoubletFirstRep.symbol i (bifundamentalDoubletFirstRep.quaternionMul (e.connectionFormJKPart z.1 i) z.2) := by
  simp only [chiralEquationRhs]; rw [sub_smul]; abel

theorem norm_sum_symbol_quaternionMul_le (k : CotangentTensor ℍ) (v : RepresentationSpace) :
    ‖∑ i, bifundamentalDoubletFirstRep.symbol i (bifundamentalDoubletFirstRep.quaternionMul (k i) v)‖ ≤ (∑ i, ‖bifundamentalDoubletFirstRep.symbol i‖) * ‖bifundamentalDoubletFirstRep.quaternionMul‖ * ‖k‖ * ‖v‖ := by
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  calc ‖bifundamentalDoubletFirstRep.symbol i (bifundamentalDoubletFirstRep.quaternionMul (k i) v)‖ ≤ ‖bifundamentalDoubletFirstRep.symbol i‖ * ‖bifundamentalDoubletFirstRep.quaternionMul (k i) v‖ := (bifundamentalDoubletFirstRep.symbol i).le_opNorm _
    _ ≤ ‖bifundamentalDoubletFirstRep.symbol i‖ * (‖bifundamentalDoubletFirstRep.quaternionMul‖ * ‖k‖ * ‖v‖) := by
        gcongr
        calc ‖bifundamentalDoubletFirstRep.quaternionMul (k i) v‖ ≤ ‖bifundamentalDoubletFirstRep.quaternionMul (k i)‖ * ‖v‖ := (bifundamentalDoubletFirstRep.quaternionMul (k i)).le_opNorm _
          _ ≤ ‖bifundamentalDoubletFirstRep.quaternionMul‖ * ‖k i‖ * ‖v‖ := by gcongr; exact bifundamentalDoubletFirstRep.quaternionMul.le_opNorm _
          _ ≤ ‖bifundamentalDoubletFirstRep.quaternionMul‖ * ‖k‖ * ‖v‖ := by gcongr; exact PiLp.norm_apply_le k i
    _ = ‖bifundamentalDoubletFirstRep.symbol i‖ * ‖bifundamentalDoubletFirstRep.quaternionMul‖ * ‖k‖ * ‖v‖ := by ring

theorem norm_selfDualTensor_le_of_eq_smul (s : SelfDualTensor RankTwoGaugeAlgebra) (c : SelfDualTensor ℝ) (w : RankTwoGaugeAlgebra) (hs : ∀ a, s a = c a • w) : ‖s‖ ≤ ‖c‖ * ‖w‖ := by
  have h2 : ‖s‖ ^ 2 = (‖c‖ * ‖w‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hs a, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have := congrArg Real.sqrt h2
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at this
  exact this.le

end OrbitDefectEstimate
end MonopoleEquations
