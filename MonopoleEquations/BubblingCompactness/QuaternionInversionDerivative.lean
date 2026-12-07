import MonopoleEquations.BubblingCompactness.RemovableSingularityAndBubbling
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace QuaternionInversion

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

theorem quaternionNegInv_eq_neg_inv_norm_sq_smul_star (y : RealFourSpace) : quaternionNegInv y = -((‖y‖ ^ 2)⁻¹ • ofQuaternion (star (toQuaternion y))) := by
  rw [quaternionNegInv, Quaternion.inv_def, Quaternion.normSq_eq_norm_mul_self, norm_toQuaternion, ← ofQuaternionCLM_apply, map_neg,
    map_smul, ofQuaternionCLM_apply, sq]

theorem measurable_quaternionNegInv : Measurable quaternionNegInv := by
  have hc : Continuous fun y : RealFourSpace => ofQuaternion (star (toQuaternion y)) :=
    ofQuaternionCLM.continuous.comp (continuous_star.comp toQuaternionCLM.continuous)
  have : quaternionNegInv = fun y => -((‖y‖ ^ 2)⁻¹ • ofQuaternion (star (toQuaternion y))) := funext quaternionNegInv_eq_neg_inv_norm_sq_smul_star
  rw [this]
  exact (((measurable_norm.pow_const 2).inv).smul hc.measurable).neg

theorem star_real_smul (c : ℝ) (q : ℍ) : star (c • q) = c • star q := by ext <;> simp

theorem toQuaternion_leftRightMulCLM (a b : ℍ) (v : RealFourSpace) : toQuaternion (leftRightMulCLM a b v) = a * toQuaternion v * star b := by
  ext <;> simp [leftRightMulCLM, leftRightMulMatrix, quaternionCoords, quaternionBasis, toQuaternion, Fin.sum_univ_four] <;> ring

def unitQuaternion (w : RealFourSpace) : ℍ := ‖w‖⁻¹ • toQuaternion w
def starUnitQuaternion (w : RealFourSpace) : ℍ := ‖w‖⁻¹ • star (toQuaternion w)

theorem norm_unitQuaternion {w : RealFourSpace} (hw : w ≠ 0) : ‖unitQuaternion w‖ = 1 := by
  simp [unitQuaternion, norm_smul, norm_toQuaternion, hw]
theorem norm_starUnitQuaternion {w : RealFourSpace} (hw : w ≠ 0) : ‖starUnitQuaternion w‖ = 1 := by
  simp [starUnitQuaternion, norm_smul, norm_toQuaternion, hw]

theorem fderiv_quaternionNegInv {w : RealFourSpace} (hw : w ≠ 0) :
    fderiv ℝ quaternionNegInv w = (‖w‖⁻¹ ^ 2) • leftRightMulCLM (star (unitQuaternion w)) (star (starUnitQuaternion w)) := by
  rw [(hasFDerivAt_quaternionNegInv hw).fderiv]
  ext1 v
  apply_fun toQuaternion using (fun a b h => by rw [← ofQuaternion_toQuaternion a, h, ofQuaternion_toQuaternion])
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mulLeftRight_apply, toQuaternionCLM_apply,
    ofQuaternionCLM_apply, toQuaternion_ofQuaternion, ContinuousLinearMap.coe_smul', Pi.smul_apply, toQuaternion_smul, toQuaternion_leftRightMulCLM, star_star, unitQuaternion, starUnitQuaternion,
    star_real_smul, Quaternion.inv_def, Quaternion.normSq_eq_norm_mul_self, norm_toQuaternion]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  have : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  field_simp

theorem det_fderiv_quaternionNegInv [Fact LeftRightMulIsDoubleCover] {w : RealFourSpace} (hw : w ≠ 0) :
    (fderiv ℝ quaternionNegInv w).det = ‖w‖⁻¹ ^ 8 := by
  have h1 : ‖star (unitQuaternion w)‖ = 1 := by rw [norm_star, norm_unitQuaternion hw]
  have h2 : ‖star (starUnitQuaternion w)‖ = 1 := by rw [norm_star, norm_starUnitQuaternion hw]
  have hd := ((Fact.out : LeftRightMulIsDoubleCover).2.2.1 _ _ h1 h2).2.1
  rw [fderiv_quaternionNegInv hw, ContinuousLinearMap.det, ContinuousLinearMap.coe_smul, LinearMap.det_smul,
    finrank_euclideanSpace_fin]
  rw [ContinuousLinearMap.det] at hd
  rw [hd]; ring

end QuaternionInversion
end MonopoleEquations
