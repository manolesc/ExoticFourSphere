import MonopoleEquations.NeckMetricEstimates.ModelPotentialLogSincProfile
open scoped ContDiff Topology Real RealInnerProductSpace ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.ModelPotentialSwapChart
open MonopoleEquations.BubbleGluing

def swapHalfMatrix : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1 / 2; 1, 0]
def swapDoubleMatrix : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 2, 0]
def swapHalfTranslate (c : ℂ) (w : RealFourSpace) : RealFourSpace := realMatrixActionCLM swapHalfMatrix w + complexPairToRealFourSpace (0, c)

theorem swapHalfMatrix_mul_swapDoubleMatrix : swapHalfMatrix * swapDoubleMatrix = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [swapHalfMatrix, swapDoubleMatrix, Matrix.mul_apply, Fin.sum_univ_two]

theorem det_swapHalfMatrix : swapHalfMatrix.det = -(1 / 2) := by simp [swapHalfMatrix, Matrix.det_fin_two]

theorem det_realMatrixActionCLM_swapHalfMatrix : (realMatrixActionCLM swapHalfMatrix).det = 1 / 4 := by
  rw [(multiplicityCalculus.realMatrixActionCLM_spec swapHalfMatrix swapHalfMatrix).2.1, det_swapHalfMatrix]; norm_num

theorem realMatrixActionCLM_swapHalfMatrix_swapDoubleMatrix_apply (v : RealFourSpace) : realMatrixActionCLM swapHalfMatrix (realMatrixActionCLM swapDoubleMatrix v) = v := by
  rw [← ContinuousLinearMap.comp_apply, ← (multiplicityCalculus.realMatrixActionCLM_spec swapHalfMatrix swapDoubleMatrix).2.2.1, swapHalfMatrix_mul_swapDoubleMatrix,
    (multiplicityCalculus.realMatrixActionCLM_spec swapHalfMatrix swapHalfMatrix).2.2.2.1]; rfl

theorem realMatrixActionCLM_swapHalfMatrix_complexStructure (v : RealFourSpace) : realMatrixActionCLM swapHalfMatrix (complexStructure v) = complexStructure (realMatrixActionCLM swapHalfMatrix v) := (multiplicityCalculus.realMatrixActionCLM_spec swapHalfMatrix swapHalfMatrix).1 v

theorem isInvertible_realMatrixActionCLM_swapHalfMatrix : (realMatrixActionCLM swapHalfMatrix).IsInvertible :=
  (multiplicityCalculus.realMatrixActionCLM_spec swapHalfMatrix swapHalfMatrix).2.2.2.2.1 (by rw [det_swapHalfMatrix]; norm_num)

theorem fderiv_swapHalfTranslate (c : ℂ) (w : RealFourSpace) : fderiv ℝ (swapHalfTranslate c) w = realMatrixActionCLM swapHalfMatrix := by
  unfold swapHalfTranslate; rw [fderiv_add_const]; exact (realMatrixActionCLM swapHalfMatrix).fderiv

theorem contDiff_swapHalfTranslate (c : ℂ) : ContDiff ℝ ∞ (swapHalfTranslate c) := (realMatrixActionCLM swapHalfMatrix).contDiff.add contDiff_const

theorem realFourSpaceToComplexPair_add (v w : RealFourSpace) : realFourSpaceToComplexPair (v + w) = realFourSpaceToComplexPair v + realFourSpaceToComplexPair w := by
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp [realFourSpaceToComplexPair]

theorem realFourSpaceToComplexPair_realMatrixActionCLM_swapHalfMatrix (v : RealFourSpace) : realFourSpaceToComplexPair (realMatrixActionCLM swapHalfMatrix v) = (2⁻¹ * (realFourSpaceToComplexPair v).2, (realFourSpaceToComplexPair v).1) := by
  rw [(multiplicityCalculus.realMatrixActionCLM_spec swapHalfMatrix swapHalfMatrix).2.2.2.2.2 v]; simp [swapHalfMatrix]

theorem eventually_eq_of_eventually_fderiv_eq_zero {ph : ℂ → ℂ} {z : ℂ} (h : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ ph y ∧ fderiv ℝ ph y = 0) :
    ∀ᶠ y in 𝓝 z, ph y = ph z := by
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.mp h
  filter_upwards [ball_mem_nhds z hr] with y hy
  exact Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball z r).isPreconnected
    (fun w hw => (hb w hw).1.differentiableWithinAt) (fun w hw => (hb w hw).2) hy (mem_ball_self hr)

theorem det_pos_of_mem_posDefOperators {S : RealFourSpace →L[ℝ] RealFourSpace} (h : S ∈ posDefOperators) : 0 < S.det := by
  obtain ⟨-, h1, h2, -⟩ := inverseSqrtProperties_holds.isInvertible_invSqrt_of_mem S h
  by_contra h3
  push Not at h3
  have : (inverseSqrt S).det ^ 2 * S.det ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h3
  linarith

theorem isCoordinatePrimitive_one_id (w : RealFourSpace) : IsCoordinatePrimitive (fun _ => (1 : RealFourSpace →L[ℝ] RealFourSpace)) id w := by
  refine ⟨Filter.Eventually.of_forall fun y => contDiffAt_id, Filter.Eventually.of_forall fun y => ?_,
    ⟨ContinuousLinearEquiv.refl ℝ RealFourSpace, rfl⟩⟩
  rw [fderiv_id]; rfl

end MonopoleEquations.ModelPotentialSwapChart
