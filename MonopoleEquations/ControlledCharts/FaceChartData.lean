import MonopoleEquations.ControlledCharts.FaceUniformBallEstimates
open scoped ContDiff Topology Real RealInnerProductSpace Manifold
open Set Metric Filter FourManifoldQuotient MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.FaceOverlapCorrection

def TubeCoordChangeNormalizedAt (k : Parameters) (D : TubeFace) (w : ℂ) : Prop := IsSmoothNear (tubeCoordChangeFactor k D) (0, w) ∧ IsSmoothNear (tubeCoordChangeSnd k D) (0, w) ∧
  tubeCoordChangeFactor k D (0, w) = 1 ∧ tubeCoordChangeSnd k D (0, w) = w ∧ IsSmoothLocalDiffeomorphAt (tubeCoordChange k D) (0, w) ∧
  ∀ᶠ p in 𝓝 ((0, w) : ComplexTwoSpace), p.1 ≠ 0 → rawFaceChart D p ∈ genericLocus ∧ IsHolomorphicWithSignAt (faceChart D) 1 p ∧ p ∈ tubeDomain k D ∧
    tubeChart k D p = faceChart D (tubeCoordChange k D p)

structure FaceChartData [Fact OrthogonalComplexStructureFacts] [Fact ComplexSecondDerivCalculus] (k : Parameters) (D : TubeFace) (s1 : ℝ) (w0 : ℂ) (Ps : ComplexTwoSpace → ComplexTwoSpace)
    (ρ g U : RealFourSpace → ℝ) (δ η C cp : ℝ) : Prop where
  radius_pos : 0 < δ
  radius_le_one : δ ≤ 1
  eta_pos : 0 < η
  bound_nonneg : 0 ≤ C
  coercivity_pos : 0 < cp
  contDiffAt_densityRatio : ∀ x ∈ ball (complexPairToRealFourSpace (0, w0)) δ, ContDiffAt ℝ ∞ ρ x
  contDiffAt_remainder : ∀ x ∈ ball (complexPairToRealFourSpace (0, w0)) δ, ContDiffAt ℝ ∞ g x
  densityRatio_eq_zero_of_fst_eq_zero : ∀ x ∈ ball (complexPairToRealFourSpace (0, w0)) δ, (realFourSpaceToComplexPair x).1 = 0 → ρ x = 0
  norm_fderiv_densityRatio_le : ∀ x ∈ ball (complexPairToRealFourSpace (0, w0)) δ, ‖fderiv ℝ ρ x‖ ≤ C ∧ ‖fderiv ℝ (fderiv ℝ ρ) x‖ ≤ C ∧
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ ρ)) x‖ ≤ C
  norm_fderiv_remainder_le : ∀ x ∈ ball (complexPairToRealFourSpace (0, w0)) δ, |g x| ≤ C ∧ ‖fderiv ℝ g x‖ ≤ C ∧ ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ C
  inner_complexSecondDeriv_ge : ∀ x ∈ ball (complexPairToRealFourSpace (0, w0)) δ, ∀ v, cp * ‖v‖ ^ 2 ≤ ⟪complexSecondDeriv U x v, v⟫
  continuousAt_comp : ∀ x ∈ ball (complexPairToRealFourSpace (0, w0)) δ, ContinuousAt (Ps ∘ realFourSpaceToComplexPair) x
  faceChart_compat_of_fst_ne_zero : ∀ x ∈ ball (complexPairToRealFourSpace (0, w0)) δ, (realFourSpaceToComplexPair x).1 ≠ 0 → IsHolomorphicWithSignAt (faceChart D) 1 (realFourSpaceToComplexPair x) ∧
    tubeChart k D (Ps (realFourSpaceToComplexPair x)) = faceChart D (realFourSpaceToComplexPair x) ∧ Ps (realFourSpaceToComplexPair x) ∈ tubeDomain k D ∧ tubeLogDensityRatio k D (Ps (realFourSpaceToComplexPair x)) = ρ x ∧
    complexSecondDeriv (logSumSqTwoForms ∘ faceChart D ∘ realFourSpaceToComplexPair) x = complexSecondDeriv U x ∧ tubeLogWeight s1 D (Ps (realFourSpaceToComplexPair x)) = -faceMultiplicity D * logNorm (realFourSpaceToComplexPair x).1 + g x
  tubeCoordChange_mem_ball : ∀ p : ComplexTwoSpace, ‖p.1‖ < η → ‖p.2 - w0‖ < η → p.1 ≠ 0 → complexPairToRealFourSpace (tubeCoordChange k D p) ∈ ball (complexPairToRealFourSpace (0, w0)) δ ∧
    Ps (tubeCoordChange k D p) = p ∧ (tubeCoordChange k D p).1 ≠ 0

section
variable [Fact OrthogonalComplexStructureFacts]

theorem contDiffAt_comp_realFourSpaceToComplexPair {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ComplexTwoSpace → F} {x : RealFourSpace}
    (h : ContDiffAt ℝ ∞ f (realFourSpaceToComplexPair x)) : ContDiffAt ℝ ∞ (fun x => f (realFourSpaceToComplexPair x)) x := by
  have h2 : ContDiffAt ℝ ∞ (fun x : RealFourSpace => complexPairEquivRealFourSpace.symm x) x := complexPairEquivRealFourSpace.symm.contDiff.contDiffAt
  rw [← complexPairEquivRealFourSpace_symm_apply] at h
  exact (h.comp x h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by simp [complexPairEquivRealFourSpace_symm_apply])

theorem tubeCoordChange_zero_fst_eq {k : Parameters} {D : TubeFace} {w : ℂ} (h1 : tubeCoordChangeFactor k D (0, w) = 1) (h2 : tubeCoordChangeSnd k D (0, w) = w) :
    tubeCoordChange k D (0, w) = (0, w) := by
  simp [tubeCoordChange, h2]

theorem tubeCoordChange_fst (k : Parameters) (D : TubeFace) (p : ComplexTwoSpace) : (tubeCoordChange k D p).1 = p.1 * tubeCoordChangeFactor k D p := rfl

theorem one_le_faceMultiplicity_and_le_two (D : TubeFace) : 1 ≤ faceMultiplicity D ∧ faceMultiplicity D ≤ 2 := by
  unfold faceMultiplicity; split_ifs <;> norm_num

theorem logNorm_mul {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) : logNorm (a * b) = logNorm a + logNorm b := by
  simp only [logNorm, norm_mul]
  exact Real.log_mul (norm_ne_zero_iff.2 ha) (norm_ne_zero_iff.2 hb)

theorem mem_ball_zero_pair_of_norm_lt {p : ComplexTwoSpace} {w0 : ℂ} {η : ℝ} (h1 : ‖p.1‖ < η) (h2 : ‖p.2 - w0‖ < η) :
    p ∈ ball ((0, w0) : ComplexTwoSpace) η := by
  rw [mem_ball, Prod.dist_eq, dist_eq_norm, dist_eq_norm]; simp [h1, h2]

end
end MonopoleEquations.FaceOverlapCorrection
