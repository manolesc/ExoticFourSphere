import MonopoleEquations.ConnectionsAndCurvature.GeometricHypothesisInstances
open scoped ContDiff Topology RealInnerProductSpace
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace FlatSecondDerivTraceRadial

theorem fderiv_fderiv_sub_const_mul {f g : RealFourSpace → ℝ} {x : RealFourSpace} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    (c : ℝ) : fderiv ℝ (fderiv ℝ (fun y => f y - c * g y)) x =
      fderiv ℝ (fderiv ℝ f) x - c • fderiv ℝ (fderiv ℝ g) x := by
  have hf' : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    (hf.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
  have hg' : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y :=
    (hg.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
  have h : fderiv ℝ (fun y => f y - c * g y) =ᶠ[𝓝 x] fun y => fderiv ℝ f y - c • fderiv ℝ g y := by
    filter_upwards [hf', hg'] with y h1 h2
    exact (h1.hasFDerivAt.sub (h2.hasFDerivAt.const_mul c)).fderiv
  rw [h.fderiv_eq]
  have d1 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have d2 : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  exact (d1.hasFDerivAt.sub (d2.hasFDerivAt.const_smul c)).fderiv

theorem flat_basisVector (i : Fin 4) : Frame.flat.basisVector i = fun _ => EuclideanSpace.single i 1 := by
  funext y; rfl

theorem flat_divCovariantDeriv_eq_sum_fderiv_fderiv [Fact LocalMaxAndSecondDerivInCoordinates] {f : RealFourSpace → ℝ} {x : RealFourSpace} (hf : ContDiffAt ℝ 2 f x) :
    divCovariantDeriv Frame.flat (0 : Connection ℝ) f x = ∑ i : Fin 4,
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
  rw [(Fact.out : LocalMaxAndSecondDerivInCoordinates).traceSecondCovariantDeriv_eq_sum_fderiv (U := univ) (Frame.isSmoothOn_flat isOpen_univ) x (mem_univ x) hf]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [flat_basisVector]
  simp

theorem flat_divCovariantDeriv_sub_const_mul [Fact LocalMaxAndSecondDerivInCoordinates] {f g : RealFourSpace → ℝ} {x : RealFourSpace} (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 g x) (c : ℝ) :
    divCovariantDeriv Frame.flat (0 : Connection ℝ) (fun y => f y - c * g y) x =
      divCovariantDeriv Frame.flat (0 : Connection ℝ) f x - c * divCovariantDeriv Frame.flat (0 : Connection ℝ) g x := by
  rw [flat_divCovariantDeriv_eq_sum_fderiv_fderiv (hf.sub (contDiffAt_const.mul hg)), flat_divCovariantDeriv_eq_sum_fderiv_fderiv hf, flat_divCovariantDeriv_eq_sum_fderiv_fderiv hg, fderiv_fderiv_sub_const_mul hf hg]
  simp [Finset.mul_sum, Finset.sum_sub_distrib]

theorem flat_covariantDerivAlong_norm_sq (x : RealFourSpace) (i : Fin 4) :
    covariantDerivAlong Frame.flat (0 : Connection ℝ) i (fun y : RealFourSpace => ‖y‖ ^ 2) x = 2 * x i := by
  simp only [covariantDerivAlong, Frame.directionalDeriv, fderiv_norm_sq_apply, flat_basisVector]
  simp [EuclideanSpace.inner_single_right]

theorem sq_norm_flat_covariantDeriv_norm_sq (x : RealFourSpace) : ‖covariantDeriv Frame.flat (0 : Connection ℝ) (fun y : RealFourSpace => ‖y‖ ^ 2) x‖ ^ 2 = 4 * ‖x‖ ^ 2 := by
  rw [sq_norm_covariantDeriv_eq_sum, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [flat_covariantDerivAlong_norm_sq]
  simp only [Real.norm_eq_abs, sq_abs]
  ring

theorem flat_divCovariantDeriv_norm_sq [Fact LocalMaxAndSecondDerivInCoordinates] (x : RealFourSpace) : divCovariantDeriv Frame.flat (0 : Connection ℝ) (fun y : RealFourSpace => ‖y‖ ^ 2) x = 8 := by
  have h2 : fderiv ℝ (fun y : RealFourSpace => ‖y‖ ^ 2) = fun y => (2 • innerSL ℝ (E := RealFourSpace)) y := by
    funext y; rw [fderiv_norm_sq_apply]; rfl
  rw [flat_divCovariantDeriv_eq_sum_fderiv_fderiv ((contDiff_norm_sq ℝ).contDiffAt), h2, ContinuousLinearMap.fderiv]
  have hi : ∀ i : Fin 4, innerSL ℝ (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i 1) = 1 :=
    fun i => by
      change ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single i (1 : ℝ)⟫ = 1
      simp [EuclideanSpace.inner_single_right]
  simp [Fin.sum_univ_four, hi]
  norm_num

end FlatSecondDerivTraceRadial
end MonopoleEquations
