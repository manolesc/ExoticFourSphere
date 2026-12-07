import MonopoleEquations.PhaseTransitionEnergy.ReferencePotentialNormEstimates
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace CutoffPotentialFieldStrength

theorem norm_diagonalGaugeAlgebraCLM_apply_le (p : ℍ) {K : ℝ} (h : ‖p‖ ≤ K) : ‖diagonalGaugeAlgebraCLM p‖ ≤ ‖diagonalGaugeAlgebraCLM‖ * K :=
  (diagonalGaugeAlgebraCLM.le_opNorm p).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))

theorem norm_fieldStrength_le_of_cutoff_mem_unitInterval [Fact CurvatureOfInducedConnections] [Fact TwoFormDecomposition] {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U)
    {f ζ : RealFourSpace → ℝ} (hf : ContDiffOn ℝ ∞ f U) (hζ : ContDiffOn ℝ ∞ ζ U) {x : RealFourSpace} (hx : x ∈ U)
    {K : ℝ} (hK : 0 ≤ K) (hr : ∀ i j k l, |e.curvatureTensor x i j k l| ≤ K)
    (hdf : ‖covariantDeriv e (0 : Connection ℝ) f x‖ ≤ K) (hdz : ‖covariantDeriv e (0 : Connection ℝ) ζ x‖ ≤ K)
    (hz0 : 0 ≤ ζ x) (hz1 : ζ x ≤ 1) (hkap : ‖e.connectionFormJKPart x‖ ≤ K)
    (hphi : ‖e.twistSelfDualCurvature (e.scaledComplexGradient (1 / 4) f) x‖ ≤ K) (hphiM : ‖e.twistAntiSelfDualCurvature (e.scaledComplexGradient (1 / 4) f) x‖ ≤ K) :
    ‖fieldStrength e (fun y => e.selfDualConnectionPotential y + ζ y • e.reducedPotentialDifference (e.scaledComplexGradient (1 / 4) f) y) x‖ ≤ 2 * (2 * quadraticTermBound K) := by
  set θ := e.scaledComplexGradient (1 / 4) f with hθdef
  have hθ : ContDiffOn ℝ ∞ θ U := contDiffOn_scaledComplexGradient he hf (1 / 4)
  have hA : ∀ j, DifferentiableAt ℝ (fun y => e.selfDualConnectionPotential y j) x := fun j =>
    differentiableAt_component (he.differentiableAt (contDiffOn_selfDualConnectionPotential he) hx) j
  have ha : ∀ j, DifferentiableAt ℝ (fun y => e.reducedPotentialDifference θ y j) x := fun j =>
    differentiableAt_component (he.differentiableAt (contDiffOn_reducedPotentialDifference he hθ) hx) j
  have hz : DifferentiableAt ℝ ζ x := he.differentiableAt hζ hx
  have hc : DifferentiableAt ℝ (fun y => e.connectionFormICoeff y + θ y) x :=
    (he.differentiableAt (contDiffOn_connectionFormICoeff he) hx).add (he.differentiableAt hθ hx)
  have hQnonneg := quadraticTermBound_nonneg hK
  have hcomp : ∀ i j, ‖fieldStrength e (fun y => e.selfDualConnectionPotential y + ζ y • e.reducedPotentialDifference θ y) x i j‖ ≤ quadraticTermBound K := by
    intro i j
    rw [fieldStrength_add_smul e hA ha hz, fieldStrength_add_reducedPotentialDifference e θ hc, fieldStrength_selfDualConnectionPotential he hx]
    have t1 : ‖(1 - ζ x) • diagonalGaugeAlgebraCLM (e.selfDualCurvatureQuaternion x i j)‖ ≤ ‖diagonalGaugeAlgebraCLM‖ * (basisProductNormAverage * K) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      have h := norm_diagonalGaugeAlgebraCLM_apply_le _ (norm_selfDualCurvatureQuaternion_le e x hr i j)
      have := norm_nonneg (diagonalGaugeAlgebraCLM (e.selfDualCurvatureQuaternion x i j))
      nlinarith
    have t2 : ‖ζ x • (antisymmetrize ℝ (covariantDeriv e (Connection.cotangentTensor 0 e) (fun y => e.connectionFormICoeff y + θ y) x) i j • diagonalImagUnit)‖ ≤
        2 * K * ‖diagonalImagUnit‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hz0]
      have h := norm_antisymmetrize_covariantDeriv_smul_le e θ x hK hphi hphiM i j
      have := norm_nonneg (antisymmetrize ℝ (covariantDeriv e (Connection.cotangentTensor 0 e) (fun y => e.connectionFormICoeff y + θ y) x) i j • diagonalImagUnit)
      nlinarith
    have hai := norm_reducedPotentialDifference_le e f x hdf hkap i
    have haj := norm_reducedPotentialDifference_le e f x hdf hkap j
    have hdi := norm_directionalDeriv_le e ζ x hdz i
    have hdj := norm_directionalDeriv_le e ζ x hdz j
    have t3 : ‖e.directionalDeriv i ζ x • e.reducedPotentialDifference θ x j - e.directionalDeriv j ζ x • e.reducedPotentialDifference θ x i‖ ≤ 2 * (K * (actionNormConstant * K)) := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, norm_smul]
      have h1 : ‖e.directionalDeriv i ζ x‖ * ‖e.reducedPotentialDifference θ x j‖ ≤ K * (actionNormConstant * K) :=
        mul_le_mul hdi haj (norm_nonneg _) hK
      have h2 : ‖e.directionalDeriv j ζ x‖ * ‖e.reducedPotentialDifference θ x i‖ ≤ K * (actionNormConstant * K) :=
        mul_le_mul hdj hai (norm_nonneg _) hK
      linarith
    have hbracket : ‖(ζ x ^ 2 - ζ x) • InfinitesimalGaugeAlgebra.bracket (e.reducedPotentialDifference θ x i) (e.reducedPotentialDifference θ x j)‖ ≤
        ‖(InfinitesimalGaugeAlgebra.bracket : InfinitesimalGaugeAlgebra 2 2 →L[ℝ] InfinitesimalGaugeAlgebra 2 2 →L[ℝ] InfinitesimalGaugeAlgebra 2 2)‖ * (actionNormConstant * K) * (actionNormConstant * K) := by
      rw [norm_smul, Real.norm_eq_abs]
      have hab : |ζ x ^ 2 - ζ x| ≤ 1 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
      have hb := (InfinitesimalGaugeAlgebra.bracket : InfinitesimalGaugeAlgebra 2 2 →L[ℝ] InfinitesimalGaugeAlgebra 2 2 →L[ℝ] InfinitesimalGaugeAlgebra 2 2).le_opNorm₂ (e.reducedPotentialDifference θ x i)
        (e.reducedPotentialDifference θ x j)
      have hb2 : ‖(InfinitesimalGaugeAlgebra.bracket : InfinitesimalGaugeAlgebra 2 2 →L[ℝ] InfinitesimalGaugeAlgebra 2 2 →L[ℝ] InfinitesimalGaugeAlgebra 2 2)‖ * ‖e.reducedPotentialDifference θ x i‖ *
          ‖e.reducedPotentialDifference θ x j‖ ≤ ‖(InfinitesimalGaugeAlgebra.bracket : InfinitesimalGaugeAlgebra 2 2 →L[ℝ] InfinitesimalGaugeAlgebra 2 2 →L[ℝ] InfinitesimalGaugeAlgebra 2 2)‖ * (actionNormConstant * K) * (actionNormConstant * K) := by
        have := actionNormConstant_nonneg
        gcongr
      have := norm_nonneg (InfinitesimalGaugeAlgebra.bracket (e.reducedPotentialDifference θ x i) (e.reducedPotentialDifference θ x j))
      calc |ζ x ^ 2 - ζ x| * ‖InfinitesimalGaugeAlgebra.bracket (e.reducedPotentialDifference θ x i) (e.reducedPotentialDifference θ x j)‖
          ≤ 1 * ‖InfinitesimalGaugeAlgebra.bracket (e.reducedPotentialDifference θ x i) (e.reducedPotentialDifference θ x j)‖ :=
            mul_le_mul_of_nonneg_right hab (norm_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact hb.trans hb2
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl).trans ?_
    unfold quadraticTermBound
    linarith
  exact norm_cotangentTensor_le_two_mul _ (by positivity) fun i => norm_cotangentTensor_le_two_mul _ hQnonneg fun j => hcomp i j

theorem norm_fieldStrength_le_of_cutoff_eventuallyEq_zero [Fact CurvatureOfInducedConnections] {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) {f ζ : RealFourSpace → ℝ}
    {x : RealFourSpace} (hx : x ∈ U) (hz : ζ =ᶠ[𝓝 x] 0) {K : ℝ} (hK : 0 ≤ K)
    (hr : ∀ i j k l, |e.curvatureTensor x i j k l| ≤ K) :
    ‖fieldStrength e (fun y => e.selfDualConnectionPotential y + ζ y • e.reducedPotentialDifference (e.scaledComplexGradient (1 / 4) f) y) x‖ ≤
      2 * (2 * (‖diagonalGaugeAlgebraCLM‖ * (basisProductNormAverage * K))) := by
  have hev : (fun y => e.selfDualConnectionPotential y + ζ y • e.reducedPotentialDifference (e.scaledComplexGradient (1 / 4) f) y) =ᶠ[𝓝 x] e.selfDualConnectionPotential :=
    hz.mono fun y hy => by simp [hy]
  rw [fieldStrength_congr_of_eventuallyEq e hev]
  have h0 : 0 ≤ ‖diagonalGaugeAlgebraCLM‖ * (basisProductNormAverage * K) := by have := basisProductNormAverage_nonneg; positivity
  exact norm_cotangentTensor_le_two_mul _ (by positivity) fun i => norm_cotangentTensor_le_two_mul _ h0 fun j => by
    rw [fieldStrength_selfDualConnectionPotential he hx]; exact norm_diagonalGaugeAlgebraCLM_apply_le _ (norm_selfDualCurvatureQuaternion_le e x hr i j)

end CutoffPotentialFieldStrength
end MonopoleEquations
