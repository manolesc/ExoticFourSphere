import MonopoleEquations.RoundFourSphere.WeightedSectionStatements
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace InversionCovariance
variable {r s : ℕ}

theorem toQuaternion_add (x y : RealFourSpace) : toQuaternion (x + y) = toQuaternion x + toQuaternion y := by ext <;> simp [toQuaternion]
theorem toQuaternion_smul (c : ℝ) (x : RealFourSpace) : toQuaternion (c • x) = c • toQuaternion x := by ext <;> simp [toQuaternion]
def toQuaternionCLM : RealFourSpace →L[ℝ] ℍ := LinearMap.toContinuousLinearMap ⟨⟨toQuaternion, toQuaternion_add⟩, toQuaternion_smul⟩
@[simp] theorem toQuaternionCLM_apply (y : RealFourSpace) : toQuaternionCLM y = toQuaternion y := rfl
theorem ofQuaternion_add (p q : ℍ) : ofQuaternion (p + q) = ofQuaternion p + ofQuaternion q := by
  ext i; fin_cases i <;> simp [ofQuaternion, quaternionCoords]
theorem ofQuaternion_smul (c : ℝ) (p : ℍ) : ofQuaternion (c • p) = c • ofQuaternion p := by
  ext i; fin_cases i <;> simp [ofQuaternion, quaternionCoords]
def ofQuaternionCLM : ℍ →L[ℝ] RealFourSpace := LinearMap.toContinuousLinearMap ⟨⟨ofQuaternion, ofQuaternion_add⟩, ofQuaternion_smul⟩
@[simp] theorem ofQuaternionCLM_apply (p : ℍ) : ofQuaternionCLM p = ofQuaternion p := rfl
@[simp] theorem toQuaternion_ofQuaternion (p : ℍ) : toQuaternion (ofQuaternion p) = p := by ext <;> simp [toQuaternion, ofQuaternion, quaternionCoords]
@[simp] theorem ofQuaternion_toQuaternion (y : RealFourSpace) : ofQuaternion (toQuaternion y) = y := by ext i; fin_cases i <;> simp [toQuaternion, ofQuaternion, quaternionCoords]

theorem norm_toQuaternion (y : RealFourSpace) : ‖toQuaternion y‖ = ‖y‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), sq, ← Quaternion.normSq_eq_norm_mul_self,
    EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Quaternion.normSq_def']
  simp [toQuaternion, Fin.sum_univ_four]

theorem norm_ofQuaternion (p : ℍ) : ‖ofQuaternion p‖ = ‖p‖ := by rw [← norm_toQuaternion, toQuaternion_ofQuaternion]
theorem quaternionNegInv_quaternionNegInv (y : RealFourSpace) : quaternionNegInv (quaternionNegInv y) = y := by simp [quaternionNegInv]
theorem norm_quaternionNegInv (y : RealFourSpace) : ‖quaternionNegInv y‖ = ‖y‖⁻¹ := by simp [quaternionNegInv, norm_ofQuaternion, norm_toQuaternion]
theorem quaternionNegInv_eq_comp : quaternionNegInv = ofQuaternionCLM ∘ (fun q : ℍ => -q⁻¹) ∘ toQuaternionCLM := rfl
theorem toQuaternion_ne_zero {w : RealFourSpace} (hw : w ≠ 0) : toQuaternion w ≠ 0 := by
  intro h; apply hw; rw [← norm_eq_zero, ← norm_toQuaternion, h, norm_zero]
theorem quaternionNegInv_ne_zero {w : RealFourSpace} (hw : w ≠ 0) : quaternionNegInv w ≠ 0 := by
  intro h; apply hw; have := norm_quaternionNegInv w; rw [h, norm_zero] at this
  exact norm_eq_zero.1 (inv_eq_zero.1 this.symm)

theorem hasFDerivAt_quaternionNegInv {w : RealFourSpace} (hw : w ≠ 0) :
    HasFDerivAt quaternionNegInv (ofQuaternionCLM ∘L ContinuousLinearMap.mulLeftRight ℝ ℍ (toQuaternion w)⁻¹ (toQuaternion w)⁻¹ ∘L toQuaternionCLM) w := by
  have h1 := (hasFDerivAt_inv' (𝕜 := ℝ) (toQuaternion_ne_zero hw)).neg
  rw [neg_neg] at h1
  rw [quaternionNegInv_eq_comp]
  exact ofQuaternionCLM.hasFDerivAt.comp w (h1.comp w toQuaternionCLM.hasFDerivAt)

theorem contDiffOn_quaternionNegInv : ContDiffOn ℝ ∞ quaternionNegInv {0}ᶜ := by
  intro w hw
  refine ContDiffAt.contDiffWithinAt ?_
  have h0 := contDiffAt_ringInverse ℝ (n := ∞) (Units.mk0 (toQuaternion w) (toQuaternion_ne_zero hw))
  simp only [Ring.inverse_eq_inv', Units.val_mk0] at h0
  have h : ContDiffAt ℝ ∞ (fun q : ℍ => -q⁻¹) (toQuaternionCLM w) := h0.neg
  rw [quaternionNegInv_eq_comp]
  exact ofQuaternionCLM.contDiff.contDiffAt.comp w (h.comp w toQuaternionCLM.contDiff.contDiffAt)

theorem star_real_smul (c : ℝ) (q : ℍ) : star (c • q) = c • star q := by ext <;> simp

theorem toQuaternion_leftRightMulCLM (a b : ℍ) (v : RealFourSpace) : toQuaternion (leftRightMulCLM a b v) = a * toQuaternion v * star b := by
  ext <;> simp [leftRightMulCLM, leftRightMulMatrix, quaternionCoords, quaternionBasis, toQuaternion, Fin.sum_univ_four] <;> ring

theorem fderiv_quaternionNegInv_eq_smul_frameChange (g : RealFourSpace → GaugeAmbientAlgebra r s) {w : RealFourSpace} (hw : w ≠ 0) :
    fderiv ℝ quaternionNegInv w = (‖w‖⁻¹ ^ 2) • SpinGaugeMonoid.frameChange (clutchingTransition g) w := by
  rw [(hasFDerivAt_quaternionNegInv hw).fderiv]
  ext1 v
  apply_fun toQuaternion using (fun a b h => by rw [← ofQuaternion_toQuaternion a, h, ofQuaternion_toQuaternion])
  simp only [SpinGaugeMonoid.frameChange, clutchingTransition, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mulLeftRight_apply,
    toQuaternionCLM_apply, ofQuaternionCLM_apply, toQuaternion_ofQuaternion, FunLike.coe_smul, Pi.smul_apply, toQuaternion_smul, toQuaternion_leftRightMulCLM,
    star_star, star_real_smul, Quaternion.inv_def, Quaternion.normSq_eq_norm_mul_self, norm_toQuaternion]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  have : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  field_simp

theorem roundConformalFactor_pos (y : RealFourSpace) : 0 < roundConformalFactor y := by unfold roundConformalFactor; positivity
theorem contDiff_roundConformalFactor : ContDiff ℝ ∞ roundConformalFactor := by
  unfold roundConformalFactor
  exact ((contDiff_const.add (contDiff_norm_sq ℝ)).div_const 2)
theorem roundConformalFactor_quaternionNegInv {y : RealFourSpace} (hy : y ≠ 0) : roundConformalFactor (quaternionNegInv y) = roundConformalFactor y * ‖y‖⁻¹ ^ 2 := by
  have : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  unfold roundConformalFactor; rw [norm_quaternionNegInv]; field_simp; ring
theorem stereographicSphere_eq_conformalRescale_flat : Frame.stereographicSphere = Frame.flat.conformalRescale roundConformalFactor := rfl
theorem stereographicSphere_apply (y : RealFourSpace) : Frame.stereographicSphere y = roundConformalFactor y • ContinuousLinearMap.id ℝ RealFourSpace := rfl

theorem flat_isSmoothOn {U : Set RealFourSpace} (hU : IsOpen U) : Frame.flat.IsSmoothOn U :=
  ⟨hU, contDiffOn_const, fun _ _ => ⟨ContinuousLinearEquiv.refl ℝ RealFourSpace, rfl⟩⟩

theorem isTransition_stereographicSphere_quaternionNegInv [Fact ConstantCurvatureModels] {g : RealFourSpace → GaugeAmbientAlgebra r s} (hg : IsClutchingMap g) :
    IsTransition Frame.stereographicSphere {0}ᶜ Frame.stereographicSphere univ quaternionNegInv (clutchingTransition g) :=
  (Fact.out : ConstantCurvatureModels).isTransition_inversion hg.1 hg.2

theorem cotangentTensorMap_smul_left {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] (c : ℝ) (O : RealFourSpace →L[ℝ] RealFourSpace) (κ : W →L[ℝ] W')
    (w : CotangentTensor W) : pullbackTensorMap (c • O) κ w = c • pullbackTensorMap O κ w := by
  ext i
  simp [pullbackTensorMap, piLpCLM, piLpProj, Finset.smul_sum, smul_smul]

theorem cotangentTensorMap_apply {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] (O : RealFourSpace →L[ℝ] RealFourSpace) (κ : W →L[ℝ] W')
    (w : CotangentTensor W) (i : Fin 4) : pullbackTensorMap O κ w i = ∑ j, O (EuclideanSpace.single i 1) j • κ (w j) := by
  simp [pullbackTensorMap, piLpCLM, piLpProj]

theorem stereographicSphere_directionalDeriv {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f : RealFourSpace → A) (i : Fin 4) (y : RealFourSpace) :
    Frame.stereographicSphere.directionalDeriv i f y = roundConformalFactor y • Frame.flat.directionalDeriv i f y := by
  simp [Frame.directionalDeriv, Frame.basisVector, stereographicSphere_apply, Frame.flat]

theorem smul_eq_transitionPotential_of_eq_gaugeTransform {g : RealFourSpace → GaugeAmbientAlgebra r s} {B0 B1 : GaugePotential r s} {y : RealFourSpace} (hy : y ≠ 0)
    (h : B0 y = gaugeTransform Frame.flat g (pullbackPotential B1 quaternionNegInv (fderiv ℝ quaternionNegInv)) y) :
    roundConformalFactor y • B0 y = transitionPotential Frame.stereographicSphere quaternionNegInv (clutchingTransition g) (fun w => roundConformalFactor w • B1 w) y := by
  rw [h]
  have hg : SpinGaugeMonoid.gaugePart (clutchingTransition g) = g := rfl
  ext i : 1
  simp only [transitionPotential, gaugeTransform, pullbackPotential, PiLp.smul_apply, stereographicSphere_directionalDeriv, hg]
  rw [fderiv_quaternionNegInv_eq_smul_frameChange g hy, cotangentTensorMap_smul_left, roundConformalFactor_quaternionNegInv hy, map_smul]
  simp only [map_smul, PiLp.smul_apply, smul_mul_assoc, smul_sub, mul_smul]

end InversionCovariance
end MonopoleEquations
