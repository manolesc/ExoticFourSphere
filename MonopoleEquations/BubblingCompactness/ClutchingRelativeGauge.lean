import MonopoleEquations.BubblingCompactness.LocalSmoothConvergence
import MonopoleEquations.RoundFourSphere.ClutchedBundleStatements
open scoped ContDiff Topology Quaternion
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ClutchingGaugeInterpolation
open PartitionAveragedGauge

section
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
  intro h; apply hw
  have := norm_quaternionNegInv w
  rw [h, norm_zero] at this
  exact norm_eq_zero.1 (inv_eq_zero.1 this.symm)
theorem contDiffOn_quaternionNegInv : ContDiffOn ℝ ∞ quaternionNegInv {0}ᶜ := by
  intro w hw
  refine ContDiffAt.contDiffWithinAt ?_
  have h0 := contDiffAt_ringInverse ℝ (n := ∞) (Units.mk0 (toQuaternion w) (toQuaternion_ne_zero hw))
  simp only [Ring.inverse_eq_inv', Units.val_mk0] at h0
  have h : ContDiffAt ℝ ∞ (fun q : ℍ => -q⁻¹) (toQuaternionCLM w) := h0.neg
  rw [quaternionNegInv_eq_comp]
  exact ofQuaternionCLM.contDiff.contDiffAt.comp w (h.comp w toQuaternionCLM.contDiff.contDiffAt)
end

variable {r s : ℕ} {ι : Type}

def unitBallBump : ContDiffBump (0 : RealFourSpace) := ⟨1, 2, one_pos, one_lt_two⟩
def relativeGaugeMap (g0 : RealFourSpace → GaugeAmbientAlgebra r s) (g : ι → RealFourSpace → GaugeAmbientAlgebra r s) (n : ι) (y : RealFourSpace) : GaugeAmbientAlgebra r s := star (g0 y) * g n y
def cutoffRelativeGaugeMap (g0 : RealFourSpace → GaugeAmbientAlgebra r s) (g : ι → RealFourSpace → GaugeAmbientAlgebra r s) (n : ι) (y : RealFourSpace) : GaugeAmbientAlgebra r s :=
  1 + unitBallBump y • (relativeGaugeMap g0 g n y - 1)
def normalizedCutoffRelativeGauge (g0 : RealFourSpace → GaugeAmbientAlgebra r s) (g : ι → RealFourSpace → GaugeAmbientAlgebra r s) (n : ι) (y : RealFourSpace) : GaugeAmbientAlgebra r s := GaugeAmbientAlgebra.factorwiseNormalize (cutoffRelativeGaugeMap g0 g n y)
def gaugeTransformNearZero (g0 : RealFourSpace → GaugeAmbientAlgebra r s) (g : ι → RealFourSpace → GaugeAmbientAlgebra r s) (n : ι) (y : RealFourSpace) : GaugeAmbientAlgebra r s :=
  if y = 0 then 1 else g0 y * normalizedCutoffRelativeGauge g0 g n y * star (g n y)
def gaugeTransformNearInfinity (g0 : RealFourSpace → GaugeAmbientAlgebra r s) (g : ι → RealFourSpace → GaugeAmbientAlgebra r s) (n : ι) (w : RealFourSpace) : GaugeAmbientAlgebra r s :=
  if w = 0 then 1 else normalizedCutoffRelativeGauge g0 g n (quaternionNegInv w)
def comparisonAnnulus : Set RealFourSpace := closedBall 0 3 \ ball 0 (1 / 2)
def IsClutchingCloseOnAnnulus (g0 : RealFourSpace → GaugeAmbientAlgebra r s) (g : ι → RealFourSpace → GaugeAmbientAlgebra r s) (n : ι) : Prop :=
  IsClutchingMap (g n) ∧ ∀ y ∈ comparisonAnnulus, ‖g n y - g0 y‖ < 1 / 2

theorem isCompact_comparisonAnnulus : IsCompact comparisonAnnulus := (isCompact_closedBall 0 3).diff isOpen_ball
theorem comparisonAnnulus_subset_compl_zero : comparisonAnnulus ⊆ ({0}ᶜ : Set RealFourSpace) := fun y hy h => hy.2 (by rw [h]; simp)

variable {g0 : RealFourSpace → GaugeAmbientAlgebra r s} {g : ι → RealFourSpace → GaugeAmbientAlgebra r s} {n : ι}

theorem factorwiseNormalize_of_mem_unitary [Fact FactorwiseNormalizeIsSmoothRetraction] {u : GaugeAmbientAlgebra r s} (hu : u ∈ unitary (GaugeAmbientAlgebra r s)) : GaugeAmbientAlgebra.factorwiseNormalize u = u :=
  (((Fact.out : FactorwiseNormalizeIsSmoothRetraction) r s).2.1 u hu).2.1

theorem cutoffRelativeGaugeMap_eq_one_of_two_le_norm (g0 : RealFourSpace → GaugeAmbientAlgebra r s) (g : ι → RealFourSpace → GaugeAmbientAlgebra r s) (n : ι) {y : RealFourSpace} (hy : 2 ≤ ‖y‖) :
    cutoffRelativeGaugeMap g0 g n y = 1 := by
  have : unitBallBump y = 0 := unitBallBump.zero_of_le_dist (by simpa [unitBallBump, dist_zero_right] using hy)
  simp [cutoffRelativeGaugeMap, this]

theorem cutoffRelativeGaugeMap_eq_of_norm_le_one (g0 : RealFourSpace → GaugeAmbientAlgebra r s) (g : ι → RealFourSpace → GaugeAmbientAlgebra r s) (n : ι) {y : RealFourSpace} (hy : ‖y‖ ≤ 1) :
    cutoffRelativeGaugeMap g0 g n y = relativeGaugeMap g0 g n y := by
  have : unitBallBump y = 1 := unitBallBump.one_of_mem_closedBall (by simpa [unitBallBump] using hy)
  simp [cutoffRelativeGaugeMap, this]

theorem relativeGaugeMap_mem_unitary (hg0 : IsClutchingMap g0) (hgn : IsClutchingMap (g n)) {y : RealFourSpace} (hy : y ≠ 0) :
    relativeGaugeMap g0 g n y ∈ unitary (GaugeAmbientAlgebra r s) :=
  mul_mem (Unitary.star_mem (hg0.2 y hy)) (hgn.2 y hy)

theorem norm_relativeGaugeMap_sub_one [Fact FactorwiseNormalizeIsSmoothRetraction] {y : RealFourSpace} (hu : g0 y ∈ unitary (GaugeAmbientAlgebra r s)) :
    ‖relativeGaugeMap g0 g n y - 1‖ = ‖g n y - g0 y‖ := by
  have e : relativeGaugeMap g0 g n y - 1 = star (g0 y) * (g n y - g0 y) := by
    rw [relativeGaugeMap, mul_sub, Unitary.star_mul_self_of_mem hu]
  rw [e, ((((Fact.out : FactorwiseNormalizeIsSmoothRetraction) r s).2.1 _ (Unitary.star_mem hu)).2.2 _).1]

theorem cutoffRelativeGaugeMap_mem_unitaryThickening [Fact FactorwiseNormalizeIsSmoothRetraction] (hg0 : IsClutchingMap g0) (hG : IsClutchingCloseOnAnnulus g0 g n) {y : RealFourSpace} (hy : y ≠ 0) :
    cutoffRelativeGaugeMap g0 g n y ∈ GaugeAmbientAlgebra.unitaryThickening r s 1 := by
  by_cases h1 : ‖y‖ < 1 / 2
  · rw [cutoffRelativeGaugeMap_eq_of_norm_le_one g0 g n (by linarith)]
    exact ⟨_, relativeGaugeMap_mem_unitary hg0 hG.1 hy, by simp⟩
  by_cases h3 : 3 < ‖y‖
  · rw [cutoffRelativeGaugeMap_eq_one_of_two_le_norm g0 g n (by linarith)]
    exact ⟨1, one_mem _, by simp⟩
  refine ⟨1, one_mem _, ?_⟩
  have hK : y ∈ comparisonAnnulus := ⟨by simpa using (not_lt.1 h3), by simpa using h1⟩
  have hb0 : 0 ≤ unitBallBump y := unitBallBump.nonneg
  have hb1 : unitBallBump y ≤ 1 := unitBallBump.le_one
  rw [cutoffRelativeGaugeMap, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb0,
    norm_relativeGaugeMap_sub_one (hg0.2 y hy)]
  have := hG.2 y hK
  nlinarith [norm_nonneg (g n y - g0 y)]

theorem normalizedCutoffRelativeGauge_mem_unitary [Fact FactorwiseNormalizeIsSmoothRetraction] (hg0 : IsClutchingMap g0) (hG : IsClutchingCloseOnAnnulus g0 g n) {y : RealFourSpace} (hy : y ≠ 0) :
    normalizedCutoffRelativeGauge g0 g n y ∈ unitary (GaugeAmbientAlgebra r s) :=
  ((Fact.out : FactorwiseNormalizeIsSmoothRetraction) r s).2.2.2.2.1 _ (cutoffRelativeGaugeMap_mem_unitaryThickening hg0 hG hy)

theorem normalizedCutoffRelativeGauge_eq_one_of_two_le_norm [Fact FactorwiseNormalizeIsSmoothRetraction] (g0 : RealFourSpace → GaugeAmbientAlgebra r s) (g : ι → RealFourSpace → GaugeAmbientAlgebra r s) (n : ι) {y : RealFourSpace}
    (hy : 2 ≤ ‖y‖) : normalizedCutoffRelativeGauge g0 g n y = 1 := by
  rw [normalizedCutoffRelativeGauge, cutoffRelativeGaugeMap_eq_one_of_two_le_norm g0 g n hy, factorwiseNormalize_of_mem_unitary (one_mem _)]

theorem normalizedCutoffRelativeGauge_eq_of_norm_le_one [Fact FactorwiseNormalizeIsSmoothRetraction] (hg0 : IsClutchingMap g0) (hgn : IsClutchingMap (g n)) {y : RealFourSpace} (hy : y ≠ 0)
    (hy1 : ‖y‖ ≤ 1) : normalizedCutoffRelativeGauge g0 g n y = relativeGaugeMap g0 g n y := by
  rw [normalizedCutoffRelativeGauge, cutoffRelativeGaugeMap_eq_of_norm_le_one g0 g n hy1, factorwiseNormalize_of_mem_unitary (relativeGaugeMap_mem_unitary hg0 hgn hy)]

theorem contDiffOn_cutoffRelativeGaugeMap (hg0 : IsClutchingMap g0) (hgn : IsClutchingMap (g n)) :
    ContDiffOn ℝ ∞ (cutoffRelativeGaugeMap g0 g n) {0}ᶜ := by
  have hk : ContDiffOn ℝ ∞ (relativeGaugeMap g0 g n) {0}ᶜ :=
    ((starCLM r s).contDiff.comp_contDiffOn hg0.1).mul hgn.1
  exact contDiffOn_const.add (unitBallBump.contDiff.contDiffOn.smul (hk.sub contDiffOn_const))

theorem contDiffOn_normalizedCutoffRelativeGauge [Fact FactorwiseNormalizeIsSmoothRetraction] (hg0 : IsClutchingMap g0) (hG : IsClutchingCloseOnAnnulus g0 g n) :
    ContDiffOn ℝ ∞ (normalizedCutoffRelativeGauge g0 g n) {0}ᶜ :=
  ((Fact.out : FactorwiseNormalizeIsSmoothRetraction) r s).2.2.2.1.comp (contDiffOn_cutoffRelativeGaugeMap hg0 hG.1) (fun _ hy => cutoffRelativeGaugeMap_mem_unitaryThickening hg0 hG hy)

end ClutchingGaugeInterpolation
end MonopoleEquations
