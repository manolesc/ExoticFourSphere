import MonopoleEquations.RoundFourSphere.RadialGaugeDecayBounds
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace RadialGaugeRotation
variable {r s : ℕ}

variable {v : TwoChartConnection r s}

def expSMulOneParam (I : ℍ) (σ : ℝ) : ℍ := NormedSpace.exp (σ • I)

theorem norm_expSMulOneParam {I : ℍ} (hI : I.re = 0) (σ : ℝ) : ‖expSMulOneParam I σ‖ = 1 := by
  rw [expSMulOneParam, Quaternion.norm_exp]
  simp [hI]

theorem expSMulOneParam_zero (I : ℍ) : expSMulOneParam I 0 = 1 := by
  rw [expSMulOneParam, zero_smul, NormedSpace.exp_zero]

theorem leftRightMulCLM_one_apply (p : ℍ) (y : RealFourSpace) : leftRightMulCLM p 1 y = ofQuaternion (p * toQuaternion y) := by
  rw [← QuaternionInversion.ofQuaternion_toQuaternion (leftRightMulCLM p 1 y), QuaternionInversion.toQuaternion_leftRightMulCLM, star_one, mul_one]

theorem norm_leftRightMulCLM_one_apply (p : ℍ) (y : RealFourSpace) : ‖leftRightMulCLM p 1 y‖ = ‖p‖ * ‖y‖ := by
  rw [leftRightMulCLM_one_apply, QuaternionInversion.norm_ofQuaternion, norm_mul, QuaternionInversion.norm_toQuaternion]

theorem leftRightMulCLM_one_apply_ne_zero {p : ℍ} (hp : ‖p‖ = 1) {y : RealFourSpace} (hy : y ≠ 0) : leftRightMulCLM p 1 y ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_leftRightMulCLM_one_apply, hp, one_mul]; exact norm_ne_zero_iff.2 hy

theorem hasDerivAt_leftRightMulCLM_expSMulOneParam (I : ℍ) (y : RealFourSpace) (σ : ℝ) :
    HasDerivAt (fun τ => leftRightMulCLM (expSMulOneParam I τ) 1 y) (leftRightMulCLM I 1 (leftRightMulCLM (expSMulOneParam I σ) 1 y)) σ := by
  have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) I σ
  let L : ℍ →L[ℝ] RealFourSpace := QuaternionInversion.ofQuaternionCLM.comp ((ContinuousLinearMap.mul ℝ ℍ).flip (toQuaternion y))
  have hL := L.hasFDerivAt.comp_hasDerivAt σ h
  have e1 : (fun τ => leftRightMulCLM (expSMulOneParam I τ) 1 y) = ⇑L ∘ fun u : ℝ => NormedSpace.exp (u • I) := by
    funext τ
    simp [L, expSMulOneParam, leftRightMulCLM_one_apply]
  have e2 : leftRightMulCLM I 1 (leftRightMulCLM (expSMulOneParam I σ) 1 y) = L (I * NormedSpace.exp (σ • I)) := by
    simp [L, expSMulOneParam, leftRightMulCLM_one_apply, QuaternionInversion.toQuaternion_ofQuaternion, mul_assoc]
  rw [e1, e2]
  exact hL

section
variable [Fact SegmentTransportProperties] [Fact RadialGaugeExistsUnique] [Fact NegInvPullbackIsConformal] [Fact FramingAtInfinityProperties] [Fact GaugeConnectionIdentities]

theorem differentiableAt_framedAntiSelfDualFieldStrength (hv : v.IsSmoothAntiSelfDual) {z : RealFourSpace} (hz : z ≠ 0) : DifferentiableAt ℝ v.framedAntiSelfDualFieldStrength z := by
  have h := (contDiffOn_framedAntiSelfDualFieldStrength hv).contDiffAt (isOpen_compl_singleton.mem_nhds hz)
  exact h.differentiableAt (by simp)

theorem hasFDerivAt_framedAntiSelfDualFieldStrength_comp_rotation (hv : v.IsSmoothAntiSelfDual) {I : ℍ} (hI : I.re = 0)
    (hD : ∀ y, y ≠ 0 → fderiv ℝ v.framedAntiSelfDualFieldStrength y (leftRightMulCLM I 1 y) = 0) {y : RealFourSpace} (hy : y ≠ 0) (τ : ℝ) :
    HasFDerivAt (fun τ => v.framedAntiSelfDualFieldStrength (leftRightMulCLM (expSMulOneParam I τ) 1 y)) (0 : ℝ →L[ℝ] SelfDualTensor (InfinitesimalGaugeAlgebra r s)) τ := by
  have hz : leftRightMulCLM (expSMulOneParam I τ) 1 y ≠ 0 := leftRightMulCLM_one_apply_ne_zero (norm_expSMulOneParam hI τ) hy
  have h1 := (differentiableAt_framedAntiSelfDualFieldStrength hv hz).hasFDerivAt
  have h2 := h1.comp τ (hasDerivAt_leftRightMulCLM_expSMulOneParam I y τ).hasFDerivAt
  have h3 : fderiv ℝ v.framedAntiSelfDualFieldStrength (leftRightMulCLM (expSMulOneParam I τ) 1 y) ∘L
      (ContinuousLinearMap.toSpanSingleton ℝ (leftRightMulCLM I 1 (leftRightMulCLM (expSMulOneParam I τ) 1 y))) = 0 := by
    ext1
    simp [hD _ hz]
  rw [h3] at h2
  simp only [Function.comp_def] at h2
  exact h2

theorem eq_of_hasFDerivAt_zero {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (f : ℝ → W)
    (h : ∀ τ, HasFDerivAt f (0 : ℝ →L[ℝ] W) τ) (a b : ℝ) : f a = f b :=
  is_const_of_fderiv_eq_zero (fun τ => (h τ).differentiableAt) (fun τ => (h τ).fderiv) a b

theorem framedAntiSelfDualFieldStrength_expSMulOneParam_eq (hv : v.IsSmoothAntiSelfDual) {I : ℍ} (hI : I.re = 0)
    (hD : ∀ y, y ≠ 0 → fderiv ℝ v.framedAntiSelfDualFieldStrength y (leftRightMulCLM I 1 y) = 0) {y : RealFourSpace} (hy : y ≠ 0) (σ : ℝ) :
    v.framedAntiSelfDualFieldStrength (leftRightMulCLM (expSMulOneParam I σ) 1 y) = v.framedAntiSelfDualFieldStrength y := by
  have hc := eq_of_hasFDerivAt_zero (fun τ => v.framedAntiSelfDualFieldStrength (leftRightMulCLM (expSMulOneParam I τ) 1 y)) (hasFDerivAt_framedAntiSelfDualFieldStrength_comp_rotation hv hI hD hy) σ 0
  have e : leftRightMulCLM (expSMulOneParam I 0) 1 y = y := by rw [expSMulOneParam_zero, leftRightMulCLM_one_apply, one_mul, QuaternionInversion.ofQuaternion_toQuaternion]
  beta_reduce at hc
  rw [e] at hc
  exact hc
end

theorem quaternionNegInv_leftRightMulCLM {q : ℍ} (hq1 : ‖q‖ = 1) (y : RealFourSpace) : quaternionNegInv (leftRightMulCLM q 1 y) = leftRightMulCLM 1 q (quaternionNegInv y) := by
  have inj : Function.Injective toQuaternion := fun a b h => by
    rw [← QuaternionInversion.ofQuaternion_toQuaternion a, h, QuaternionInversion.ofQuaternion_toQuaternion]
  have hinv : q⁻¹ = star q := by
    rw [Quaternion.inv_def, Quaternion.normSq_eq_norm_mul_self, hq1]; simp
  apply inj
  simp only [quaternionNegInv, QuaternionInversion.toQuaternion_leftRightMulCLM, QuaternionInversion.toQuaternion_ofQuaternion, star_one, mul_one, one_mul]
  rw [mul_inv_rev, hinv, neg_mul]

theorem fderiv_quaternionNegInv_leftRightMulCLM {q : ℍ} (hq1 : ‖q‖ = 1) {y : RealFourSpace} (hy : y ≠ 0) :
    fderiv ℝ quaternionNegInv (leftRightMulCLM q 1 y) ∘L leftRightMulCLM q 1 = leftRightMulCLM 1 q ∘L fderiv ℝ quaternionNegInv y := by
  have hz : leftRightMulCLM q 1 y ≠ 0 := leftRightMulCLM_one_apply_ne_zero hq1 hy
  have h1 : HasFDerivAt (quaternionNegInv ∘ ⇑(leftRightMulCLM q 1)) (fderiv ℝ quaternionNegInv (leftRightMulCLM q 1 y) ∘L leftRightMulCLM q 1) y :=
    (QuaternionInversion.hasFDerivAt_quaternionNegInv hz).differentiableAt.hasFDerivAt.comp y (leftRightMulCLM q 1).hasFDerivAt
  have h2 : HasFDerivAt (⇑(leftRightMulCLM 1 q) ∘ quaternionNegInv) (leftRightMulCLM 1 q ∘L fderiv ℝ quaternionNegInv y) y :=
    (leftRightMulCLM 1 q).hasFDerivAt.comp y (QuaternionInversion.hasFDerivAt_quaternionNegInv hy).differentiableAt.hasFDerivAt
  have hfun : quaternionNegInv ∘ ⇑(leftRightMulCLM q 1) = ⇑(leftRightMulCLM 1 q) ∘ quaternionNegInv := funext fun z => quaternionNegInv_leftRightMulCLM hq1 z
  rw [hfun] at h1
  exact h1.unique h2

def rotatedPotential (v : TwoChartConnection r s) (q : ℍ) : GaugePotential r s := pullbackPotential (radialGaugePotential v) (leftRightMulCLM 1 q) (fun _ => leftRightMulCLM 1 q)

theorem pullbackSimilarity_eq_pullbackPotential_rotatedPotential {q : ℍ} (hq1 : ‖q‖ = 1) {y : RealFourSpace} (hy : y ≠ 0) :
    pullbackSimilarity (radialGaugePotentialPullback v) 0 q y = pullbackPotential (rotatedPotential v q) quaternionNegInv (fderiv ℝ quaternionNegInv) y := by
  rw [pullbackSimilarity, radialGaugePotentialPullback, rotatedPotential, pullbackPotential_pullbackPotential, pullbackPotential_pullbackPotential]
  simp only [pullbackPotential, Function.comp, quaternionAffineMap, zero_add]
  rw [quaternionNegInv_leftRightMulCLM hq1 y, fderiv_quaternionNegInv_leftRightMulCLM hq1 hy]

end RadialGaugeRotation
end MonopoleEquations
