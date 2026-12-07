import MonopoleEquations.RoundFourSphere.WeightedSectionStatements
open scoped ContDiff Topology Quaternion
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace InversionPullbackSmoothness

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

theorem contDiffOn_quaternionNegInv : ContDiffOn ℝ ∞ quaternionNegInv {0}ᶜ := by
  intro w hw
  refine ContDiffAt.contDiffWithinAt ?_
  have h0 := contDiffAt_ringInverse ℝ (n := ∞) (Units.mk0 (toQuaternion w) (toQuaternion_ne_zero hw))
  simp only [Ring.inverse_eq_inv', Units.val_mk0] at h0
  have h : ContDiffAt ℝ ∞ (fun q : ℍ => -q⁻¹) (toQuaternionCLM w) := h0.neg
  rw [quaternionNegInv_eq_comp]
  exact ofQuaternionCLM.contDiff.contDiffAt.comp w (h.comp w toQuaternionCLM.contDiff.contDiffAt)

theorem quaternionNegInv_ne_zero {y : RealFourSpace} (hy : y ≠ 0) : quaternionNegInv y ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_quaternionNegInv]; exact inv_ne_zero (norm_ne_zero_iff.2 hy)

theorem contDiff_of_contDiffOn_of_isOpen_cover {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {g : RealFourSpace → W}
    {U V : Set RealFourSpace} (hU : IsOpen U) (hV : IsOpen V) (hUV : ∀ x, x ∈ U ∨ x ∈ V)
    (h1 : ContDiffOn ℝ ∞ g U) (h2 : ContDiffOn ℝ ∞ g V) : ContDiff ℝ ∞ g :=
  contDiff_iff_contDiffAt.2 fun x => (hUV x).elim (fun h => h1.contDiffAt (hU.mem_nhds h))
    (fun h => h2.contDiffAt (hV.mem_nhds h))

theorem contDiffOn_norm_inv_pow (n : ℕ) : ContDiffOn ℝ ∞ (fun w : RealFourSpace => ‖w‖⁻¹ ^ n) {0}ᶜ := by
  intro w hw
  exact (((contDiffAt_norm ℝ hw).inv (norm_ne_zero_iff.2 hw)).pow n).contDiffWithinAt

theorem exists_eq_zero_of_norm_ge_of_hasCompactSupport {W : Type} [NormedAddCommGroup W] {v : RealFourSpace → W} (hv : HasCompactSupport v) :
    ∃ R > 0, ∀ x, R ≤ ‖x‖ → v x = 0 := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : RealFourSpace)).1 hv.isCompact.isBounded
  refine ⟨max R 0 + 1, by positivity, fun x hx => ?_⟩
  apply image_eq_zero_of_notMem_tsupport
  intro h
  have := hR h
  rw [mem_closedBall, dist_zero_right] at this
  linarith [le_max_left R 0]

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

def scaledInversionPullback (σ : RealFourSpace → W →L[ℝ] W) (v : RealFourSpace → W) (n : ℕ) (w : RealFourSpace) : W := ‖w‖⁻¹ ^ n • σ w (v (quaternionNegInv w))
def scaledInversionPullbackExtendZero (σ : RealFourSpace → W →L[ℝ] W) (v : RealFourSpace → W) (n : ℕ) (w : RealFourSpace) : W := if w = 0 then 0 else scaledInversionPullback σ v n w

theorem contDiffOn_scaledInversionPullback {σ : RealFourSpace → W →L[ℝ] W} {v : RealFourSpace → W} (n : ℕ) (hσ : ContDiffOn ℝ ∞ σ {0}ᶜ)
    (hv : ContDiff ℝ ∞ v) : ContDiffOn ℝ ∞ (scaledInversionPullback σ v n) {0}ᶜ := by
  have hq : ContDiffOn ℝ ∞ (fun w => v (quaternionNegInv w)) {0}ᶜ := hv.comp_contDiffOn contDiffOn_quaternionNegInv
  exact (contDiffOn_norm_inv_pow n).smul (hσ.clm_apply hq)

theorem contDiff_scaledInversionPullbackExtendZero_and_eventually_zero {σ : RealFourSpace → W →L[ℝ] W} {v : RealFourSpace → W} (n : ℕ) (hσ : ContDiffOn ℝ ∞ σ {0}ᶜ)
    (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) :
    ContDiff ℝ ∞ (scaledInversionPullbackExtendZero σ v n) ∧ ∀ᶠ w in 𝓝 0, scaledInversionPullbackExtendZero σ v n w = 0 := by
  obtain ⟨R, hR, hRv⟩ := exists_eq_zero_of_norm_ge_of_hasCompactSupport hc
  have h0 : ∀ w ∈ ball (0 : RealFourSpace) R⁻¹, scaledInversionPullbackExtendZero σ v n w = 0 := by
    intro w hw
    by_cases h : w = 0
    · simp [scaledInversionPullbackExtendZero, h]
    · have hp : 0 < ‖w‖ := norm_pos_iff.2 h
      have hle : R ≤ ‖quaternionNegInv w‖ := by
        rw [mem_ball, dist_zero_right] at hw
        rw [norm_quaternionNegInv, le_inv_comm₀ hR hp]; exact hw.le
      simp [scaledInversionPullbackExtendZero, scaledInversionPullback, h, hRv _ hle]
  refine ⟨contDiff_of_contDiffOn_of_isOpen_cover (U := ball (0 : RealFourSpace) R⁻¹) (V := {0}ᶜ) isOpen_ball isOpen_compl_singleton (fun x => ?_) ?_ ?_, ?_⟩
  · by_cases h : x = 0
    · left; rw [h]; exact mem_ball_self (inv_pos.2 hR)
    · right; exact h
  · exact contDiffOn_const.congr h0
  · exact (contDiffOn_scaledInversionPullback n hσ hv).congr fun w hw => by simp [scaledInversionPullbackExtendZero, show w ≠ 0 from hw]
  · exact Filter.eventually_of_mem (ball_mem_nhds 0 (inv_pos.2 hR)) h0

theorem left_inv_of_norm_map_eq_of_right_inv {ρ ρ' : W →L[ℝ] W} (hi : ∀ w, ‖ρ w‖ = ‖w‖) (hr : ∀ w, ρ (ρ' w) = w) (w : W) :
    ρ' (ρ w) = w := by
  have : ‖ρ (ρ' (ρ w) - w)‖ = 0 := by rw [map_sub, hr, sub_self, norm_zero]
  rw [hi, norm_eq_zero, sub_eq_zero] at this; exact this

theorem isWeightedSection_of_eq_scaledInversionPullback {ρ ρ' : RealFourSpace → W →L[ℝ] W} {n : ℕ} (hr : ∀ y, y ≠ 0 → ∀ w, ρ y (ρ' y w) = w)
    {u u1 : RealFourSpace → W} (hu : ContDiff ℝ ∞ u) (hu1 : ContDiff ℝ ∞ u1)
    (he : ∀ w, w ≠ 0 → u1 w = scaledInversionPullback (fun w => ρ' (quaternionNegInv w)) u n w) : IsWeightedSection n ρ u u1 := by
  refine ⟨hu, hu1, fun y hy => ?_⟩
  rw [he _ (quaternionNegInv_ne_zero hy), scaledInversionPullback, quaternionNegInv_quaternionNegInv, norm_quaternionNegInv, inv_inv, map_smul, hr y hy, smul_smul,
    ← mul_pow, inv_mul_cancel₀ (norm_ne_zero_iff.2 hy), one_pow, one_smul]

theorem isWeightedSection_smul {ρ : RealFourSpace → W →L[ℝ] W} {n m : ℕ} {u u1 : RealFourSpace → W} (h : IsWeightedSection n ρ u u1)
    {a b : RealFourSpace → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hab : ∀ y, y ≠ 0 → a y * ‖y‖⁻¹ ^ n = ‖y‖⁻¹ ^ m * b (quaternionNegInv y)) :
    IsWeightedSection m ρ (fun y => a y • u y) (fun w => b w • u1 w) := by
  refine ⟨ha.smul h.contDiff, hb.smul h.contDiff_atInfinity, fun y hy => ?_⟩
  rw [h.eq_norm_inv_pow_smul y hy, smul_smul, hab y hy, map_smul, smul_smul]

end
end InversionPullbackSmoothness
end MonopoleEquations
