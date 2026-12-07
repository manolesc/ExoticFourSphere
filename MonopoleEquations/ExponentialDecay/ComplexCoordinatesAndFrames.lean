import MonopoleEquations.ExponentialDecay.SmallDefectDiscSolutions
import MonopoleEquations.ExponentialDecay.CovariantDerivativeCalculus
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace SpinConnectionCoefficientBounds
open PlanarFieldEquations

def complexCoordL : RealFourSpace →L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap ∘L
    ((EuclideanSpace.proj (0 : Fin 4) : RealFourSpace →L[ℝ] ℝ).prod (EuclideanSpace.proj (2 : Fin 4)))

theorem complexCoordL_apply (x : RealFourSpace) : complexCoordL x = planeComplexCoord x := by
  apply Complex.ext <;> simp [complexCoordL, planeComplexCoord]

theorem complexCoord_eq_coe_complexCoordL : planeComplexCoord = ⇑complexCoordL := funext fun x => (complexCoordL_apply x).symm

theorem complexCoord_single (i : Fin 4) : planeComplexCoord (EuclideanSpace.single i 1) = ![1, 0, Complex.I, 0] i := by
  fin_cases i <;> apply Complex.ext <;> simp [planeComplexCoord]

theorem complexCoord_complexEmbedding (z : ℂ) : planeComplexCoord (complexEmbedding z) = z := by
  apply Complex.ext <;> simp [planeComplexCoord, complexEmbedding]

theorem complexCoord_add (x y : RealFourSpace) : planeComplexCoord (x + y) = planeComplexCoord x + planeComplexCoord y := by rw [complexCoord_eq_coe_complexCoordL, map_add]

theorem complexCoord_smul (a : ℝ) (x : RealFourSpace) : planeComplexCoord (a • x) = a • planeComplexCoord x := by rw [complexCoord_eq_coe_complexCoordL, map_smul]

theorem continuous_complexCoord : Continuous planeComplexCoord := by rw [complexCoord_eq_coe_complexCoordL]; exact complexCoordL.continuous

theorem contDiff_complexCoord : ContDiff ℝ ∞ planeComplexCoord := by rw [complexCoord_eq_coe_complexCoordL]; exact complexCoordL.contDiff

theorem complexEmbedding_add (z w : ℂ) : complexEmbedding (z + w) = complexEmbedding z + complexEmbedding w := by
  ext i; fin_cases i <;> simp [complexEmbedding]

theorem complexEmbedding_smul (a : ℝ) (z : ℂ) : complexEmbedding (a • z) = a • complexEmbedding z := by
  ext i; fin_cases i <;> simp [complexEmbedding]

def complexEmbeddingL : ℂ →L[ℝ] RealFourSpace := LinearMap.toContinuousLinearMap
  { toFun := complexEmbedding, map_add' := complexEmbedding_add, map_smul' := complexEmbedding_smul }

theorem complexEmbeddingL_apply (z : ℂ) : complexEmbeddingL z = complexEmbedding z := rfl

theorem complexEmbedding_eq_single (v : ℂ) :
    complexEmbedding v = v.re • EuclideanSpace.single 0 1 + v.im • EuclideanSpace.single 2 1 := by
  ext i; fin_cases i <;> simp [complexEmbedding]

theorem orthonormalFrame_apply (m : WarpedMetric) (x v : RealFourSpace) (k : Fin 4) : m.orthonormalFrame x v k = m.frameScales (planeComplexCoord x) k * v k := by
  simp [WarpedMetric.orthonormalFrame, piLpCLM]

theorem basisVector_orthonormalFrame (m : WarpedMetric) (i : Fin 4) (x : RealFourSpace) :
    m.orthonormalFrame.basisVector i x = m.frameScales (planeComplexCoord x) i • EuclideanSpace.single i 1 := by
  ext k
  simp only [Frame.basisVector, orthonormalFrame_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single_apply]
  split_ifs with h
  · subst h; simp
  · simp

theorem frameScales_zero_eq_one_and_two_eq_one (z₀ z : ℂ) : (normalizedHyperbolicProductMetric z₀).frameScales z 0 = 1 ∧ (normalizedHyperbolicProductMetric z₀).frameScales z 2 = 1 := by
  simp [WarpedMetric.frameScales, normalizedHyperbolicProductMetric]

theorem normalized_frameScales_fiber_eq_one (z₀ : ℂ) : (normalizedHyperbolicProductMetric z₀).frameScales z₀ 1 = 1 ∧ (normalizedHyperbolicProductMetric z₀).frameScales z₀ 3 = 1 := by
  simp [WarpedMetric.frameScales, normalizedHyperbolicProductMetric, div_self (Real.cosh_pos _).ne']

def frameBaseDirections : Fin 4 → ℂ := ![1, 0, Complex.I, 0]

theorem norm_frameBaseDirections_le_one (i : Fin 4) : ‖frameBaseDirections i‖ ≤ 1 := by
  fin_cases i <;> simp [frameBaseDirections]

theorem complexCoord_basisVector (z₀ : ℂ) (i : Fin 4) (x : RealFourSpace) : planeComplexCoord ((normalizedHyperbolicProductMetric z₀).orthonormalFrame.basisVector i x) = frameBaseDirections i := by
  rw [basisVector_orthonormalFrame, complexCoord_smul, complexCoord_single]
  fin_cases i <;> simp [frameBaseDirections, WarpedMetric.frameScales, normalizedHyperbolicProductMetric]

theorem directionalDeriv_comp_complexCoord (z₀ : ℂ) {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f : ℂ → A) (x : RealFourSpace)
    (hf : DifferentiableAt ℝ f (planeComplexCoord x)) (i : Fin 4) :
    (normalizedHyperbolicProductMetric z₀).orthonormalFrame.directionalDeriv i (fun y => f (planeComplexCoord y)) x = fderiv ℝ f (planeComplexCoord x) (frameBaseDirections i) := by
  have h : HasFDerivAt (fun y => f (planeComplexCoord y)) ((fderiv ℝ f (planeComplexCoord x)).comp complexCoordL) x := by
    have := hf.hasFDerivAt.comp x (complexCoordL.hasFDerivAt (x := x))
    simpa [Function.comp_def, complexCoordL_apply] using this
  rw [Frame.directionalDeriv, h.fderiv, ContinuousLinearMap.comp_apply, complexCoordL_apply, complexCoord_basisVector]

theorem hasDerivAt_comp_line_of_frameScales_eq_one (z₀ : ℂ) {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {G : RealFourSpace → A}
    (x : RealFourSpace) (i : Fin 4) (s : ℝ) (hG : DifferentiableAt ℝ G (x + s • EuclideanSpace.single i 1))
    (hdg : (normalizedHyperbolicProductMetric z₀).frameScales (planeComplexCoord (x + s • EuclideanSpace.single i 1)) i = 1) :
    HasDerivAt (fun t : ℝ => G (x + t • EuclideanSpace.single i 1))
      ((normalizedHyperbolicProductMetric z₀).orthonormalFrame.directionalDeriv i G (x + s • EuclideanSpace.single i 1)) s := by
  have h1 : HasDerivAt (fun t : ℝ => x + t • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i 1) s := by
    simpa using ((hasDerivAt_id s).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add x
  have := hG.hasFDerivAt.comp_hasDerivAt s h1
  rw [Frame.directionalDeriv, basisVector_orthonormalFrame, hdg, one_smul]
  exact this

theorem hasFDerivAt_comp_complexEmbedding (z₀ : ℂ) {G : RealFourSpace → ℝ} (z : ℂ) (hG : DifferentiableAt ℝ G (complexEmbedding z)) :
    HasFDerivAt (fun w => G (complexEmbedding w)) ((fderiv ℝ G (complexEmbedding z)).comp complexEmbeddingL) z := by
  have := hG.hasFDerivAt.comp z complexEmbeddingL.hasFDerivAt
  simpa [Function.comp_def, complexEmbeddingL_apply] using this

theorem norm_fderiv_comp_complexEmbeddingL_le (z₀ : ℂ) {G : RealFourSpace → ℝ} (z : ℂ) {K : ℝ}
    (h0 : |(normalizedHyperbolicProductMetric z₀).orthonormalFrame.directionalDeriv 0 G (complexEmbedding z)| ≤ K) (h2 : |(normalizedHyperbolicProductMetric z₀).orthonormalFrame.directionalDeriv 2 G (complexEmbedding z)| ≤ K) :
    ‖(fderiv ℝ G (complexEmbedding z)).comp complexEmbeddingL‖ ≤ 2 * K := by
  have hK : 0 ≤ K := (abs_nonneg _).trans h0
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have e0 : (normalizedHyperbolicProductMetric z₀).orthonormalFrame.basisVector 0 (complexEmbedding z) = EuclideanSpace.single 0 1 := by
    rw [basisVector_orthonormalFrame, (frameScales_zero_eq_one_and_two_eq_one z₀ _).1, one_smul]
  have e2 : (normalizedHyperbolicProductMetric z₀).orthonormalFrame.basisVector 2 (complexEmbedding z) = EuclideanSpace.single 2 1 := by
    rw [basisVector_orthonormalFrame, (frameScales_zero_eq_one_and_two_eq_one z₀ _).2, one_smul]
  rw [ContinuousLinearMap.comp_apply, complexEmbeddingL_apply, complexEmbedding_eq_single v, map_add, map_smul, map_smul]
  simp only [Frame.directionalDeriv, e0, e2] at h0 h2
  have hre : |v.re| ≤ ‖v‖ := Complex.abs_re_le_norm v
  have him : |v.im| ≤ ‖v‖ := Complex.abs_im_le_norm v
  rw [Real.norm_eq_abs, smul_eq_mul, smul_eq_mul]
  calc |v.re * fderiv ℝ G (complexEmbedding z) (EuclideanSpace.single 0 1) +
        v.im * fderiv ℝ G (complexEmbedding z) (EuclideanSpace.single 2 1)|
      ≤ |v.re| * K + |v.im| * K := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]; exact mul_le_mul_of_nonneg_left h0 (abs_nonneg _)
        · rw [abs_mul]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    _ ≤ 2 * K * ‖v‖ := by nlinarith

end SpinConnectionCoefficientBounds
end MonopoleEquations
