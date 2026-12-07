import MonopoleEquations.PhaseTransitionEnergy.ReferencePotentialSmoothness
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace CutoffPotentialFieldStrength

def basisProductNormAverage : ℝ := ∑ k : Fin 4, ∑ l : Fin 4, ‖quaternionBasis l * star (quaternionBasis k)‖ / 4
def actionNormConstant : ℝ := ‖diagonalGaugeAlgebraCLM‖ * (‖leftRightMulCLM (imaginaryUnits 0) 1‖ / 4 * ‖imaginaryUnits 0‖ + 1)
def quadraticTermBound (K : ℝ) : ℝ := ‖diagonalGaugeAlgebraCLM‖ * (basisProductNormAverage * K) + 2 * K * ‖diagonalImagUnit‖ + 2 * (K * (actionNormConstant * K)) +
  ‖(InfinitesimalGaugeAlgebra.bracket : InfinitesimalGaugeAlgebra 2 2 →L[ℝ] InfinitesimalGaugeAlgebra 2 2 →L[ℝ] InfinitesimalGaugeAlgebra 2 2)‖ * (actionNormConstant * K) * (actionNormConstant * K)

theorem basisProductNormAverage_nonneg : 0 ≤ basisProductNormAverage := by
  unfold basisProductNormAverage; positivity
theorem actionNormConstant_nonneg : 0 ≤ actionNormConstant := by
  unfold actionNormConstant; positivity
theorem quadraticTermBound_nonneg {K : ℝ} (hK : 0 ≤ K) : 0 ≤ quadraticTermBound K := by
  have := basisProductNormAverage_nonneg; have := actionNormConstant_nonneg
  unfold quadraticTermBound; positivity

theorem norm_selfDualCurvatureQuaternion_le (e : Frame) (x : RealFourSpace) {K : ℝ} (hr : ∀ i j k l, |e.curvatureTensor x i j k l| ≤ K) (i j : Fin 4) :
    ‖e.selfDualCurvatureQuaternion x i j‖ ≤ basisProductNormAverage * K := by
  unfold Frame.selfDualCurvatureQuaternion
  calc ‖∑ k, ∑ l, (e.curvatureTensor x i j k l / 4) • (quaternionBasis l * star (quaternionBasis k))‖
      ≤ ∑ k, ∑ l, ‖(e.curvatureTensor x i j k l / 4) • (quaternionBasis l * star (quaternionBasis k))‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => norm_sum_le _ _)
    _ ≤ ∑ k : Fin 4, ∑ l : Fin 4, ‖quaternionBasis l * star (quaternionBasis k)‖ / 4 * K :=
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => by
          rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 4)]
          have h1 := hr i j k l
          have h2 := norm_nonneg (quaternionBasis l * star (quaternionBasis k))
          nlinarith
    _ = basisProductNormAverage * K := by simp only [basisProductNormAverage, Finset.sum_mul]

theorem norm_scaledComplexGradient_le (e : Frame) (f : RealFourSpace → ℝ) (x : RealFourSpace) {K : ℝ} (hdf : ‖covariantDeriv e (0 : Connection ℝ) f x‖ ≤ K) :
    ‖e.scaledComplexGradient (1 / 4) f x‖ ≤ ‖leftRightMulCLM (imaginaryUnits 0) 1‖ / 4 * K := by
  have h : e.scaledComplexGradient (1 / 4) f x = (-(1 / 4 : ℝ)) • leftRightMulCLM (imaginaryUnits 0) 1 (covariantDeriv e (0 : Connection ℝ) f x) := rfl
  rw [h, norm_smul]
  have h1 := (leftRightMulCLM (imaginaryUnits 0) 1).le_opNorm (covariantDeriv e (0 : Connection ℝ) f x)
  have h2 := norm_nonneg (leftRightMulCLM (imaginaryUnits 0) 1)
  have h3 : ‖(-(1 / 4 : ℝ))‖ = 1 / 4 := by norm_num
  rw [h3]
  nlinarith

theorem norm_reducedPotentialDifference_le (e : Frame) (f : RealFourSpace → ℝ) (x : RealFourSpace) {K : ℝ}
    (hdf : ‖covariantDeriv e (0 : Connection ℝ) f x‖ ≤ K) (hkap : ‖e.connectionFormJKPart x‖ ≤ K) (j : Fin 4) :
    ‖e.reducedPotentialDifference (e.scaledComplexGradient (1 / 4) f) x j‖ ≤ actionNormConstant * K := by
  have h : e.reducedPotentialDifference (e.scaledComplexGradient (1 / 4) f) x j = diagonalGaugeAlgebraCLM (e.scaledComplexGradient (1 / 4) f x j • imaginaryUnits 0 - e.connectionFormJKPart x j) := rfl
  rw [h]
  have hθ := norm_scaledComplexGradient_le e f x hdf
  have hθj : ‖e.scaledComplexGradient (1 / 4) f x j‖ ≤ ‖e.scaledComplexGradient (1 / 4) f x‖ := PiLp.norm_apply_le _ j
  have hkj : ‖e.connectionFormJKPart x j‖ ≤ ‖e.connectionFormJKPart x‖ := PiLp.norm_apply_le _ j
  have hv : ‖e.scaledComplexGradient (1 / 4) f x j • imaginaryUnits 0 - e.connectionFormJKPart x j‖ ≤ (‖leftRightMulCLM (imaginaryUnits 0) 1‖ / 4 * ‖imaginaryUnits 0‖ + 1) * K := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul]
    have := norm_nonneg (imaginaryUnits 0)
    have := norm_nonneg (e.scaledComplexGradient (1 / 4) f x j)
    nlinarith
  calc ‖diagonalGaugeAlgebraCLM (e.scaledComplexGradient (1 / 4) f x j • imaginaryUnits 0 - e.connectionFormJKPart x j)‖ ≤ ‖diagonalGaugeAlgebraCLM‖ * ‖e.scaledComplexGradient (1 / 4) f x j • imaginaryUnits 0 - e.connectionFormJKPart x j‖ :=
        diagonalGaugeAlgebraCLM.le_opNorm _
    _ ≤ ‖diagonalGaugeAlgebraCLM‖ * ((‖leftRightMulCLM (imaginaryUnits 0) 1‖ / 4 * ‖imaginaryUnits 0‖ + 1) * K) := by gcongr
    _ = actionNormConstant * K := by unfold actionNormConstant; ring

theorem norm_directionalDeriv_le (e : Frame) (ζ : RealFourSpace → ℝ) (x : RealFourSpace) {K : ℝ} (h : ‖covariantDeriv e (0 : Connection ℝ) ζ x‖ ≤ K) (i : Fin 4) :
    ‖e.directionalDeriv i ζ x‖ ≤ K := by
  have : covariantDeriv e (0 : Connection ℝ) ζ x i = e.directionalDeriv i ζ x := by simp [covariantDeriv, covariantDerivAlong]
  rw [← this]
  exact (PiLp.norm_apply_le _ i).trans h

theorem norm_antisymmetrize_covariantDeriv_smul_le [Fact TwoFormDecomposition] (e : Frame) (θ : RealFourSpace → RealFourSpace) (x : RealFourSpace) {K : ℝ} (hK : 0 ≤ K)
    (hphi : ‖e.twistSelfDualCurvature θ x‖ ≤ K) (hphiM : ‖e.twistAntiSelfDualCurvature θ x‖ ≤ K) (i j : Fin 4) :
    ‖antisymmetrize ℝ (covariantDeriv e (Connection.cotangentTensor 0 e) (fun y => e.connectionFormICoeff y + θ y) x) i j • diagonalImagUnit‖ ≤ 2 * K * ‖diagonalImagUnit‖ := by
  set G := antisymmetrize ℝ (covariantDeriv e (Connection.cotangentTensor 0 e) (fun y => e.connectionFormICoeff y + θ y) x) with hG
  have hskew : ∀ i j, G j i = -G i j := fun i j => by simp [hG, antisymmetrize, cotangentTensorEntry]
  have hs := ((Fact.out : TwoFormDecomposition).eq_selfDual_add_antiSelfDual_of_skew G hskew).2.1
  have hp : selfDualComponents ℝ G = e.twistSelfDualCurvature θ x := rfl
  have hm : antiSelfDualComponents ℝ G = e.twistAntiSelfDualCurvature θ x := rfl
  rw [hp, hm] at hs
  have hGn : ‖G‖ ≤ 2 * K := by
    have := norm_nonneg (e.twistSelfDualCurvature θ x); have := norm_nonneg (e.twistAntiSelfDualCurvature θ x)
    nlinarith [norm_nonneg G]
  have hij : ‖G i j‖ ≤ ‖G‖ := (PiLp.norm_apply_le (G i) j).trans (PiLp.norm_apply_le G i)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hij.trans hGn) (norm_nonneg _)

end CutoffPotentialFieldStrength
end MonopoleEquations
