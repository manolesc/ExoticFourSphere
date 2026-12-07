import MonopoleEquations.NeckMetricEstimates.InvertibleOperatorSmoothness
open scoped RealInnerProductSpace ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace FlatCovariantDerivBound

theorem norm_covariantDeriv_zero_le (e : Frame) (f : RealFourSpace → ℝ) (x : RealFourSpace) :
    ‖covariantDeriv e (0 : Connection ℝ) f x‖ ≤ ‖fderiv ℝ f x‖ * ‖e x‖ := by
  have ha : ∀ i, (covariantDeriv e (0 : Connection ℝ) f x : RealFourSpace) i = (fderiv ℝ f x ∘L e x) (EuclideanSpace.single i 1) := by
    intro i; simp [covariantDeriv, covariantDerivAlong, Frame.directionalDeriv, Frame.basisVector]
  have key : ‖(covariantDeriv e (0 : Connection ℝ) f x : RealFourSpace)‖ ^ 2 =
      (fderiv ℝ f x ∘L e x) (covariantDeriv e (0 : Connection ℝ) f x : RealFourSpace) := by
    rw [EuclideanSpace.norm_sq_eq]
    conv_rhs => rw [← (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr (covariantDeriv e (0 : Connection ℝ) f x : RealFourSpace)]
    simp only [map_sum, map_smul, smul_eq_mul, EuclideanSpace.basisFun_apply,
      EuclideanSpace.basisFun_repr, Real.norm_eq_abs, sq_abs]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← ha i, sq]
  have hL : ‖fderiv ℝ f x ∘L e x‖ ≤ ‖fderiv ℝ f x‖ * ‖e x‖ := ContinuousLinearMap.opNorm_comp_le _ _
  have h2 : ‖(covariantDeriv e (0 : Connection ℝ) f x : RealFourSpace)‖ ^ 2 ≤
      ‖fderiv ℝ f x‖ * ‖e x‖ * ‖(covariantDeriv e (0 : Connection ℝ) f x : RealFourSpace)‖ := by
    rw [key]
    exact (le_abs_self _).trans (((fderiv ℝ f x ∘L e x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hL (norm_nonneg _)))
  have hM : 0 ≤ ‖fderiv ℝ f x‖ * ‖e x‖ := by positivity
  change ‖(covariantDeriv e (0 : Connection ℝ) f x : RealFourSpace)‖ ≤ _
  nlinarith [norm_nonneg (covariantDeriv e (0 : Connection ℝ) f x : RealFourSpace)]

end FlatCovariantDerivBound

theorem frameBoundsOfUniformBounds_of_closedUnderComp [Fact UniformDerivBoundsClosedUnderComp] : FrameBoundsOfUniformBounds := by
  intro ι k S
  refine ⟨fun e c hc he hl => ?_, fun f hf => ?_, fun e T C C' hC h x hx => ?_,
    fun f T C C' hC h x hx j hj => ?_, FlatCovariantDerivBound.norm_covariantDeriv_zero_le⟩
  · obtain ⟨C0, hC0, hb0⟩ := he.2
    obtain ⟨C1, hC1, hb1⟩ := InvertibleOperatorSmoothness.exists_norm_le he
    have hK : ∀ i, MapsTo (e i) (S i) (InvertibleOperatorSmoothness.boundedBelowOperators C1 c) :=
      fun i x hx => ⟨mem_closedBall_zero_iff.2 (hb1 i x hx), hl i x hx⟩
    have hinv : HasUniformDerivBounds k S 1 (fun i x => (e i x).inverse) :=
      (InvertibleOperatorSmoothness.hasUniformDerivBounds_comp_of_isCompact (w := (1 : ι → ℝ)) (g' := e) (fun A : RealFourSpace →L[ℝ] RealFourSpace => A.inverse)
        (InvertibleOperatorSmoothness.isCompact_boundedBelowOperators C1 c)
        (fun y hy => InvertibleOperatorSmoothness.isSmoothNear_inverse (InvertibleOperatorSmoothness.det_ne_zero_of_lower_bound hc hy.2)) he hK).1
    have hlog : HasUniformDerivBounds k S 1 (fun i x => Real.log ((e i).volumeDensity x)) :=
      (InvertibleOperatorSmoothness.hasUniformDerivBounds_comp_of_isCompact (w := (1 : ι → ℝ)) (g' := e) (fun A : RealFourSpace →L[ℝ] RealFourSpace => Real.log (|A.det|⁻¹))
        (InvertibleOperatorSmoothness.isCompact_boundedBelowOperators C1 c)
        (fun y hy => InvertibleOperatorSmoothness.isSmoothNear_log_inv_abs_det (InvertibleOperatorSmoothness.det_ne_zero_of_lower_bound hc hy.2)) he hK).1
    obtain ⟨Ci, hCi, hbi⟩ := InvertibleOperatorSmoothness.exists_norm_le hinv
    obtain ⟨Cl, hCl, hbl⟩ := InvertibleOperatorSmoothness.exists_norm_le hlog
    refine ⟨⟨max 1 (max Ci C0), le_max_left _ _, fun i x hx => ⟨?_, fun j hj => ?_⟩⟩,
      fun i ho => ⟨ho, fun x hx => (he.1 i x hx).self_of_nhds.contDiffWithinAt,
        fun x hx => InvertibleOperatorSmoothness.isInvertible_of_injective (InvertibleOperatorSmoothness.injective_of_lower_bound hc (hl i x hx))⟩, hlog,
      ⟨Real.exp Cl, Real.exp_pos _, fun i x hx => ?_⟩⟩
    · exact (hbi i x hx).trans (le_trans (le_max_left _ _) (le_max_right _ _))
    · have := hb0 i x hx j hj
      simp only [Pi.one_apply, mul_one] at this
      exact this.trans (le_trans (le_max_right _ _) (le_max_right _ _))
    · have hpos : 0 < (e i).volumeDensity x :=
        inv_pos.mpr (abs_pos.mpr (InvertibleOperatorSmoothness.det_ne_zero_of_lower_bound hc (hl i x hx)))
      have hb := hbl i x hx
      rw [Real.norm_eq_abs, abs_le] at hb
      constructor
      · rw [← Real.exp_neg, ← Real.exp_log hpos]
        exact Real.exp_le_exp.2 (by linarith [hb.1])
      · rw [← Real.exp_log hpos]
        exact Real.exp_le_exp.2 (by linarith [hb.2])
  · obtain ⟨C0, hC0, hb0⟩ := hf.2
    refine ⟨max 1 C0, le_max_left _ _, fun i x hx j hj => ?_⟩
    have := hb0 i x hx j hj
    simp only [Pi.one_apply, mul_one] at this
    exact this.trans (le_max_right _ _)
  · obtain ⟨h1, h2⟩ := h x hx
    exact ⟨h1.trans hC, fun j hj => (h2 j hj).trans hC⟩
  · exact (h x hx j hj).trans hC

instance instFactFrameBoundsOfUniformBounds [Fact UniformDerivBoundsClosedUnderComp] : Fact FrameBoundsOfUniformBounds := ⟨frameBoundsOfUniformBounds_of_closedUnderComp⟩

end MonopoleEquations
