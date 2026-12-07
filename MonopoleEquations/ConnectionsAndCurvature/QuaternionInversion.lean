import MonopoleEquations.ConnectionsAndCurvature.StereographicSphereCurvature
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace ConstantCurvatureFrames

def starCLM : ℍ →L[ℝ] ℍ := LinearMap.toContinuousLinearMap
  { toFun := star
    map_add' := star_add
    map_smul' := fun c x => by ext <;> simp }

theorem toQuaternion_injective {a b : RealFourSpace} (h : toQuaternion a = toQuaternion b) : a = b := by
  rw [← ofQuaternion_toQuaternion a, h, ofQuaternion_toQuaternion]

theorem norm_ofQuaternion (p : ℍ) : ‖ofQuaternion p‖ = ‖p‖ := by
  rw [← norm_toQuaternion, toQuaternion_ofQuaternion]

theorem toQuaternion_ne_zero {x : RealFourSpace} (hx : x ≠ 0) : toQuaternion x ≠ 0 := by
  intro h; apply hx; rw [← norm_eq_zero, ← norm_toQuaternion, h, norm_zero]

theorem norm_inv_norm_smul_toQuaternion {x : RealFourSpace} (hx : x ≠ 0) : ‖‖x‖⁻¹ • toQuaternion x‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, norm_toQuaternion]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)

theorem norm_inv_norm_smul_star_toQuaternion {x : RealFourSpace} (hx : x ≠ 0) : ‖‖x‖⁻¹ • star (toQuaternion x)‖ = 1 := by
  rw [norm_smul, norm_star, norm_inv, norm_norm, norm_toQuaternion]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)

theorem contDiffAt_quaternion_inv {p : ℍ} (hp : p ≠ 0) : ContDiffAt ℝ ∞ (fun q : ℍ => q⁻¹) p := by
  simpa [Ring.inverse_eq_inv'] using contDiffAt_ringInverse ℝ (Units.mk0 p hp)

theorem ofQuaternion_neg_inv_eq_ofQuaternionCLM : (fun y => ofQuaternion (-(toQuaternion y)⁻¹)) = fun y => ofQuaternionCLM (-(toQuaternionCLM y)⁻¹) := by
  funext y; simp [toQuaternionCLM_apply, ofQuaternionCLM_apply]

theorem contDiffOn_ofQuaternion_neg_inv : ContDiffOn ℝ ∞ (fun y => ofQuaternion (-(toQuaternion y)⁻¹)) {0}ᶜ := by
  rw [ofQuaternion_neg_inv_eq_ofQuaternionCLM]
  intro x hx
  have hp : toQuaternionCLM x ≠ 0 := by rw [toQuaternionCLM_apply]; exact toQuaternion_ne_zero hx
  exact (ofQuaternionCLM.contDiff.contDiffAt.comp x
    ((contDiffAt_quaternion_inv hp).neg.comp x toQuaternionCLM.contDiff.contDiffAt)).contDiffWithinAt

theorem hasFDerivAt_ofQuaternion_neg_inv {x : RealFourSpace} (hx : x ≠ 0) :
    HasFDerivAt (fun y => ofQuaternion (-(toQuaternion y)⁻¹))
      (ofQuaternionCLM ∘L ContinuousLinearMap.mulLeftRight ℝ ℍ (toQuaternion x)⁻¹ (toQuaternion x)⁻¹ ∘L toQuaternionCLM) x := by
  rw [ofQuaternion_neg_inv_eq_ofQuaternionCLM]
  have hp : toQuaternionCLM x ≠ 0 := by rw [toQuaternionCLM_apply]; exact toQuaternion_ne_zero hx
  have h1 := (hasFDerivAt_inv' (𝕜 := ℝ) hp).neg
  rw [neg_neg] at h1
  have h2 := ofQuaternionCLM.hasFDerivAt.comp x (h1.comp x toQuaternionCLM.hasFDerivAt)
  rw [toQuaternionCLM_apply] at h2
  exact h2

theorem quaternion_inv_eq_smul_star (p : ℍ) : p⁻¹ = (‖p‖ ^ 2)⁻¹ • star p := by
  rw [Quaternion.inv_def, Quaternion.normSq_eq_norm_mul_self, sq]

theorem fderiv_neg_inv_comp_stereographicSphere {x : RealFourSpace} (hx : x ≠ 0) :
    fderiv ℝ (fun y => ofQuaternion (-(toQuaternion y)⁻¹)) x ∘L Frame.stereographicSphere x =
      Frame.stereographicSphere (ofQuaternion (-(toQuaternion x)⁻¹)) ∘L leftRightMulCLM (star (‖x‖⁻¹ • toQuaternion x)) (star (‖x‖⁻¹ • star (toQuaternion x))) := by
  rw [(hasFDerivAt_ofQuaternion_neg_inv hx).fderiv]
  ext1 v
  apply toQuaternion_injective
  have hs : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hn : ‖ofQuaternion (-(toQuaternion x)⁻¹)‖ = ‖x‖⁻¹ := by rw [norm_ofQuaternion, norm_neg, norm_inv, norm_toQuaternion]
  simp only [Frame.stereographicSphere, Frame.conformalRescale, Frame.flat, ContinuousLinearMap.comp_apply,
    smul_apply, ContinuousLinearMap.id_apply, ofQuaternionCLM_apply,
    ContinuousLinearMap.mulLeftRight_apply, toQuaternionCLM_apply, toQuaternion_ofQuaternion, hn]
  have hsm : ∀ (c : ℝ) (w : RealFourSpace), toQuaternion (c • w) = c • toQuaternion w := fun c w => by
    rw [← toQuaternionCLM_apply, map_smul, toQuaternionCLM_apply]
  have hst : star (‖x‖⁻¹ • toQuaternion x) = ‖x‖⁻¹ • star (toQuaternion x) := by ext <;> simp
  have hst2 : star (‖x‖⁻¹ • star (toQuaternion x)) = ‖x‖⁻¹ • toQuaternion x := by
    ext <;> simp
  rw [hsm, hsm, toQuaternion_leftRightMulCLM, quaternion_inv_eq_smul_star, norm_toQuaternion]
  simp only [hst, hst2]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  field_simp
  ring

end ConstantCurvatureFrames
end MonopoleEquations
