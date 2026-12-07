import MonopoleEquations.RoundFourSphere.ParallelTransportStatements
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SimilarityPullback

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

theorem norm_toQuaternion (y : RealFourSpace) : ‖toQuaternion y‖ = ‖y‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), sq, ← Quaternion.normSq_eq_norm_mul_self,
    EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Quaternion.normSq_def']
  simp [toQuaternion, Fin.sum_univ_four]
theorem norm_ofQuaternion (p : ℍ) : ‖ofQuaternion p‖ = ‖p‖ := by rw [← norm_toQuaternion, toQuaternion_ofQuaternion]
theorem norm_quaternionNegInv (y : RealFourSpace) : ‖quaternionNegInv y‖ = ‖y‖⁻¹ := by simp [quaternionNegInv, norm_ofQuaternion, norm_toQuaternion]
theorem quaternionNegInv_ne_zero {y : RealFourSpace} (hy : y ≠ 0) : quaternionNegInv y ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_quaternionNegInv]; exact inv_ne_zero (norm_ne_zero_iff.2 hy)
theorem toQuaternion_ne_zero {w : RealFourSpace} (hw : w ≠ 0) : toQuaternion w ≠ 0 := by
  intro h; apply hw; rw [← norm_eq_zero, ← norm_toQuaternion, h, norm_zero]

theorem toQuaternion_leftRightMulCLM_one [Fact ConstantCurvatureModels] (q : ℍ) (y : RealFourSpace) : toQuaternion (leftRightMulCLM q 1 y) = q * toQuaternion y := by
  rw [(Fact.out : ConstantCurvatureModels).toQuaternion_ofQuaternion.2.2.2.1 q 1 y, star_one, mul_one]
theorem norm_leftRightMulCLM_one [Fact ConstantCurvatureModels] (q : ℍ) (y : RealFourSpace) : ‖leftRightMulCLM q 1 y‖ = ‖q‖ * ‖y‖ := by
  rw [← norm_toQuaternion, toQuaternion_leftRightMulCLM_one, norm_mul, norm_toQuaternion]

theorem quaternionAffineMap_apply (c : RealFourSpace) (q : ℍ) (y : RealFourSpace) : quaternionAffineMap c q y = c + leftRightMulCLM q 1 y := rfl
theorem hasFDerivAt_quaternionAffineMap (c : RealFourSpace) (q : ℍ) (y : RealFourSpace) : HasFDerivAt (quaternionAffineMap c q) (leftRightMulCLM q 1) y :=
  (leftRightMulCLM q 1).hasFDerivAt.const_add c
theorem contDiff_quaternionAffineMap (c : RealFourSpace) (q : ℍ) : ContDiff ℝ ∞ (quaternionAffineMap c q) :=
  contDiff_const.add (leftRightMulCLM q 1).contDiff

def nonvanishingRadius (c : RealFourSpace) (q : ℍ) : ℝ := ‖c‖ / ‖q‖
theorem nonvanishingRadius_nonneg (c : RealFourSpace) (q : ℍ) : 0 ≤ nonvanishingRadius c q := div_nonneg (norm_nonneg _) (norm_nonneg _)

theorem quaternionAffineMap_ne_zero_of_nonvanishingRadius_lt [Fact ConstantCurvatureModels] {c : RealFourSpace} {q : ℍ} (hq : q ≠ 0) {z : RealFourSpace} (hz : nonvanishingRadius c q < ‖z‖) :
    quaternionAffineMap c q z ≠ 0 := by
  intro h
  have hqp : 0 < ‖q‖ := norm_pos_iff.2 hq
  have h1 : leftRightMulCLM q 1 z = -c := by
    rw [quaternionAffineMap_apply] at h; rw [eq_neg_iff_add_eq_zero, add_comm]; exact h
  have h2 := congrArg norm h1
  rw [norm_leftRightMulCLM_one, norm_neg] at h2
  have h3 : ‖c‖ < ‖q‖ * ‖z‖ := by
    rw [nonvanishingRadius, div_lt_iff₀ hqp] at hz; linarith
  linarith

def cutoffRadiusSq (c : RealFourSpace) (q : ℍ) : ℝ := (nonvanishingRadius c q + 1) ^ 2
def radialPushoff (c : RealFourSpace) (q : ℍ) (y : RealFourSpace) : RealFourSpace :=
  (1 + Real.smoothTransition (cutoffRadiusSq c q + 1 - ‖y‖ ^ 2) * (cutoffRadiusSq c q / ‖y‖ ^ 2)) • y

theorem radialPushoff_eq_self_of_lt_norm {c : RealFourSpace} {q : ℍ} {y : RealFourSpace} (hy : nonvanishingRadius c q + 2 < ‖y‖) : radialPushoff c q y = y := by
  have h0 := nonvanishingRadius_nonneg c q
  have : cutoffRadiusSq c q + 1 - ‖y‖ ^ 2 ≤ 0 := by unfold cutoffRadiusSq; nlinarith
  simp [radialPushoff, Real.smoothTransition.zero_of_nonpos this]

theorem nonvanishingRadius_add_one_le_norm_radialPushoff {c : RealFourSpace} {q : ℍ} {y : RealFourSpace} (hy : y ≠ 0) : nonvanishingRadius c q + 1 ≤ ‖radialPushoff c q y‖ := by
  have h0 := nonvanishingRadius_nonneg c q
  have ha : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hb0 : 0 ≤ Real.smoothTransition (cutoffRadiusSq c q + 1 - ‖y‖ ^ 2) := Real.smoothTransition.nonneg _
  have hT : 0 ≤ cutoffRadiusSq c q / ‖y‖ ^ 2 := by unfold cutoffRadiusSq; positivity
  have hf : 0 < 1 + Real.smoothTransition (cutoffRadiusSq c q + 1 - ‖y‖ ^ 2) * (cutoffRadiusSq c q / ‖y‖ ^ 2) := by
    positivity
  rw [radialPushoff, norm_smul, Real.norm_eq_abs, abs_of_pos hf]
  by_cases hc : (nonvanishingRadius c q + 1) ^ 2 ≤ ‖y‖ ^ 2
  · have h1 : nonvanishingRadius c q + 1 ≤ ‖y‖ := by
      by_contra h; push_neg at h; nlinarith
    nlinarith [mul_nonneg hb0 hT]
  · push_neg at hc
    have hb1 : Real.smoothTransition (cutoffRadiusSq c q + 1 - ‖y‖ ^ 2) = 1 :=
      Real.smoothTransition.one_of_one_le (by unfold cutoffRadiusSq; linarith)
    have hy1 : ‖y‖ < nonvanishingRadius c q + 1 := by
      by_contra h; push_neg at h; nlinarith
    rw [hb1, one_mul, add_mul, one_mul]
    have key : cutoffRadiusSq c q / ‖y‖ ^ 2 * ‖y‖ = (nonvanishingRadius c q + 1) ^ 2 / ‖y‖ := by
      unfold cutoffRadiusSq; field_simp
    have h2 : nonvanishingRadius c q + 1 ≤ (nonvanishingRadius c q + 1) ^ 2 / ‖y‖ := by
      rw [le_div_iff₀ ha]; nlinarith
    linarith

theorem contDiffOn_radialPushoff (c : RealFourSpace) (q : ℍ) : ContDiffOn ℝ ∞ (radialPushoff c q) {0}ᶜ := by
  have hn : ContDiff ℝ ∞ (fun y : RealFourSpace => ‖y‖ ^ 2) := contDiff_norm_sq ℝ
  have h1 : ContDiffOn ℝ ∞ (fun y : RealFourSpace => Real.smoothTransition (cutoffRadiusSq c q + 1 - ‖y‖ ^ 2)) {0}ᶜ :=
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub hn)).contDiffOn
  have h2 : ContDiffOn ℝ ∞ (fun y : RealFourSpace => cutoffRadiusSq c q / ‖y‖ ^ 2) {0}ᶜ :=
    contDiffOn_const.div hn.contDiffOn (fun y hy => by
      have : y ≠ 0 := hy
      positivity)
  exact (contDiffOn_const.add (h1.mul h2)).smul contDiffOn_id

theorem quaternionAffineMap_radialPushoff_ne_zero [Fact ConstantCurvatureModels] {c : RealFourSpace} {q : ℍ} (hq : q ≠ 0) {y : RealFourSpace} (hy : y ≠ 0) :
    quaternionAffineMap c q (radialPushoff c q y) ≠ 0 :=
  quaternionAffineMap_ne_zero_of_nonvanishingRadius_lt hq (by linarith [nonvanishingRadius_add_one_le_norm_radialPushoff (c := c) (q := q) hy])

def inversionConjAffineMap (c : RealFourSpace) (q : ℍ) (w : RealFourSpace) : RealFourSpace := ofQuaternion (toQuaternion w * (q - toQuaternion c * toQuaternion w)⁻¹)
def reciprocalRadius (c : RealFourSpace) (q : ℍ) : ℝ := 1 / (nonvanishingRadius c q + 2)
theorem reciprocalRadius_pos (c : RealFourSpace) (q : ℍ) : 0 < reciprocalRadius c q := by
  have := nonvanishingRadius_nonneg c q; unfold reciprocalRadius; positivity

theorem inversionConjAffineMap_eq [Fact ConstantCurvatureModels] (c : RealFourSpace) (q : ℍ) {w : RealFourSpace} (hw : w ≠ 0) :
    inversionConjAffineMap c q w = quaternionNegInv (quaternionAffineMap c q (quaternionNegInv w)) := by
  simp only [inversionConjAffineMap, quaternionNegInv, quaternionAffineMap_apply, toQuaternion_add, toQuaternion_leftRightMulCLM_one, toQuaternion_ofQuaternion]
  congr 1
  have hW := toQuaternion_ne_zero hw
  have h1 : toQuaternion c + q * -(toQuaternion w)⁻¹ = (toQuaternion c * toQuaternion w - q) * (toQuaternion w)⁻¹ := by
    rw [sub_mul, mul_assoc, mul_inv_cancel₀ hW, mul_one, mul_neg, sub_eq_add_neg]
  rw [h1, mul_inv_rev, inv_inv, ← mul_neg, neg_inv, neg_sub]

theorem nonvanishingRadius_add_two_lt_norm_quaternionNegInv {c : RealFourSpace} {q : ℍ} {w : RealFourSpace} (hw : w ≠ 0) (hwd : ‖w‖ < reciprocalRadius c q) :
    nonvanishingRadius c q + 2 < ‖quaternionNegInv w‖ := by
  have h0 := nonvanishingRadius_nonneg c q
  have ha : 0 < ‖w‖ := norm_pos_iff.2 hw
  rw [norm_quaternionNegInv, lt_inv_comm₀ (by positivity) ha]
  simpa [reciprocalRadius, one_div] using hwd

theorem contDiffOn_inversionConjAffineMap {c : RealFourSpace} {q : ℍ} (hq : q ≠ 0) : ContDiffOn ℝ ∞ (inversionConjAffineMap c q) (ball 0 (reciprocalRadius c q)) := by
  intro w hw
  refine ContDiffAt.contDiffWithinAt ?_
  have h0 := nonvanishingRadius_nonneg c q
  have hqp : 0 < ‖q‖ := norm_pos_iff.2 hq
  have hwn : ‖w‖ < reciprocalRadius c q := mem_ball_zero_iff.1 hw
  have hw2 : ‖w‖ * (nonvanishingRadius c q + 2) < 1 := by
    rw [reciprocalRadius, lt_div_iff₀ (by positivity)] at hwn; exact hwn
  have hc : ‖c‖ = nonvanishingRadius c q * ‖q‖ := by rw [nonvanishingRadius, div_mul_cancel₀ _ hqp.ne']
  have hne : q - toQuaternion c * toQuaternion w ≠ 0 := by
    intro h
    have h' : q = toQuaternion c * toQuaternion w := sub_eq_zero.1 h
    have h2 := congrArg norm h'
    rw [norm_mul, norm_toQuaternion, norm_toQuaternion, hc] at h2
    nlinarith [norm_nonneg w]
  have hin : ContDiffAt ℝ ∞ (fun p : ℍ => p⁻¹) (q - toQuaternion c * toQuaternion w) := by
    have h0 := contDiffAt_ringInverse ℝ (n := ∞) (Units.mk0 _ hne)
    simpa only [Ring.inverse_eq_inv', Units.val_mk0] using h0
  have hl : ContDiffAt ℝ ∞ (fun w : RealFourSpace => q - toQuaternion c * toQuaternionCLM w) w :=
    contDiffAt_const.sub (contDiffAt_const.mul toQuaternionCLM.contDiff.contDiffAt)
  have h := (toQuaternionCLM.contDiff.contDiffAt (x := w)).mul (hin.comp w hl)
  exact ofQuaternionCLM.contDiff.contDiffAt.comp w h

theorem fderiv_inversionConjAffineMap [Fact ConstantCurvatureModels] [Fact NegInvPullbackIsConformal] {c : RealFourSpace} {q : ℍ} (hq : q ≠ 0) {w : RealFourSpace}
    (hw : w ≠ 0) (hwd : ‖w‖ < reciprocalRadius c q) :
    fderiv ℝ (inversionConjAffineMap c q) w =
      fderiv ℝ quaternionNegInv (quaternionAffineMap c q (quaternionNegInv w)) ∘L (leftRightMulCLM q 1 ∘L fderiv ℝ quaternionNegInv w) := by
  have hqi : ContDiffOn ℝ ∞ quaternionNegInv {0}ᶜ :=
    ((Fact.out : NegInvPullbackIsConformal) 0 0 0 univ isOpen_univ contDiffOn_const).1.1
  have hd : ∀ u : RealFourSpace, u ≠ 0 → DifferentiableAt ℝ quaternionNegInv u := fun u hu =>
    (hqi.contDiffAt (isOpen_compl_singleton.mem_nhds hu)).differentiableAt (by simp)
  have hu : quaternionAffineMap c q (quaternionNegInv w) ≠ 0 := quaternionAffineMap_ne_zero_of_nonvanishingRadius_lt hq (by linarith [nonvanishingRadius_add_two_lt_norm_quaternionNegInv hw hwd])
  have heq : inversionConjAffineMap c q =ᶠ[𝓝 w] (quaternionNegInv ∘ quaternionAffineMap c q ∘ quaternionNegInv) :=
    Filter.eventually_of_mem (isOpen_compl_singleton.mem_nhds hw) fun x hx => inversionConjAffineMap_eq c q hx
  rw [heq.fderiv_eq]
  exact ((hd _ hu).hasFDerivAt.comp w ((hasFDerivAt_quaternionAffineMap c q (quaternionNegInv w)).comp w
    (hd w hw).hasFDerivAt)).fderiv

end SimilarityPullback
end MonopoleEquations
