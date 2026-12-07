import MonopoleEquations.QuotientGluingModel.CutoffSmoothness
import FourManifoldQuotient.EtaleQuotientGluing.SmoothStaircase
open scoped ContDiff Topology ComplexConjugate Real
open Set Complex FourManifoldQuotient Filter
noncomputable section
namespace MonopoleEquations.CutoffProfile
open MonopoleEquations.BubbleGluing

lemma hundred_lt_neckLength (g : GluingData) (hg : g.IsAdmissible) : 100 < g.params.neckLength := by
  obtain ⟨hc0, hc1, -, hT⟩ := hg.1.isSmall
  have hc4 : 1 / 1000 * g.params.cutoffRadius ^ 4 < 1 := by
    have : g.params.cutoffRadius ^ 4 ≤ 1 := pow_le_one₀ hc0.le (by linarith)
    linarith
  have := lt_trans hT hc4
  rw [Real.exp_lt_one_iff] at this
  have hL : tubeRadialLength = 100 := rfl
  linarith

lemma cutoffProfileProperties_of_isAdmissible (g : GluingData) (hg : g.IsAdmissible) : g.CutoffProfileProperties := by
  obtain ⟨hc0, hc1, -, hT⟩ := hg.1.isSmall
  have hT100 := hundred_lt_neckLength g hg
  have hL := hg.2
  refine {
    depth_ge := by linarith
    tubeRadius_bounds := ⟨?_, hc0, hc1, ?_⟩
    contDiffAt_cutoffOneSub := contDiffAt_cutoffOneSub
    cutoffOneSub_ne_zero := cutoffOneSub_ne_zero
    cutoffOneSub_conj := cutoffOneSub_conj
    cutoffOneSub_eq_one_of_norm_le := cutoffOneSub_eq_one_of_norm_le
    cutoffOneSub_eq_neg_of_le_norm := cutoffOneSub_eq_neg_of_le_norm
    cutoffOneSub_eq_neg_localCoordAtOne := cutoffOneSub_eq_neg_localCoordAtOne
    cutoffOneSub_eq_one_sub := cutoffOneSub_eq_one_sub
    norm_cutoffOneSub_comparable := norm_cutoffOneSub_bounds_of_ne_zero
    smoothRamp_eq_zero_of_le := smoothRamp_eq_zero_of_le
    smoothRamp_eq_self_of_le := smoothRamp_eq_self_of_le
    smoothRamp_nonneg_and_le_max := smoothRamp_nonneg_and_le_max
    contDiffAt_neckProfiles := contDiffAt_neckProfiles }
  · unfold tubeRadius; linarith
  · unfold tubeRadius; apply Real.exp_lt_exp.2
    have : tubeRadialLength = 100 := rfl
    linarith

open FourManifoldQuotient.SmoothStaircase in
def standardTwistFunctions : TwistFunctions where
  angularTwist := fun θ => staircase smoothStepProfile (θ / (2 * π))
  areaTwist := staircase doubleStepProfile
  radialTwist := fun s => -(π / 2) * (Real.smoothTransition (s - 1) - Real.smoothTransition (-s - 1))
  contDiff_angularTwist := (contDiff_staircase (by positivity) fourteen_div_ten_mul_pi_lt_one smoothStepProfile_eq_zero_of_nonpos smoothStepProfile_eq_one_of_le contDiff_smoothStepProfile).comp (by fun_prop)
  monotone_angularTwist := by
    intro x y hxy
    apply monotone_staircase smoothStepProfile_eq_zero_of_nonpos smoothStepProfile_eq_one_of_le monotone_smoothStepProfile
    gcongr
  angularTwist_add_two_pi := by
    intro θ
    show staircase smoothStepProfile ((θ + 2 * π) / (2 * π)) = staircase smoothStepProfile (θ / (2 * π)) + 1
    rw [show (θ + 2 * π) / (2 * π) = θ / (2 * π) + 1 by field_simp, staircase_add_one]
  angularTwist_eq_zero := by
    intro θ h1 h2
    have hpi := Real.pi_gt_three
    have hbg0 : (0 : ℝ) ≤ 14 / (10 * π) := by positivity
    have e : ((0 : ℤ) : ℝ) - 1 + 14 / (10 * π) = (14 / 5 - 2 * π) / (2 * π) := by
      field_simp; ring
    have hlo : ((0 : ℤ) : ℝ) - 1 + 14 / (10 * π) ≤ θ / (2 * π) := by
      rw [e]; gcongr
    have hhi : θ / (2 * π) < ((0 : ℤ) : ℝ) + 1 := by
      rw [Int.cast_zero, zero_add, div_lt_one (by positivity)]; linarith
    show staircase smoothStepProfile (θ / (2 * π)) = 0
    rw [staircase_eq_int_add hbg0 smoothStepProfile_eq_zero_of_nonpos smoothStepProfile_eq_one_of_le 0 _ hlo hhi, Int.cast_zero, sub_zero, zero_add, smoothStepProfile,
      Real.smoothTransition.zero_of_nonpos]
    apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
    rw [mul_div_cancel₀ _ (by positivity)]; linarith
  contDiff_areaTwist := contDiff_staircase (by norm_num) (by norm_num) doubleStepProfile_eq_zero_of_nonpos doubleStepProfile_eq_one_of_le contDiff_doubleStepProfile
  areaTwist_monotone := monotone_staircase doubleStepProfile_eq_zero_of_nonpos doubleStepProfile_eq_one_of_le monotone_doubleStepProfile
  areaTwist_add_one := fun x => staircase_add_one x
  areaTwist_eq_zero := by
    intro S hS
    rw [abs_le] at hS
    rw [staircase_eq_int_add (by norm_num) doubleStepProfile_eq_zero_of_nonpos doubleStepProfile_eq_one_of_le 0 _ (by push_cast; linarith) (by push_cast; linarith),
      Int.cast_zero, sub_zero, zero_add, doubleStepProfile_eq_zero_of_le_one_eighth _ hS.2]
  areaTwist_eq_half := by
    intro S hS
    rw [abs_le] at hS
    rw [staircase_eq_int_add (by norm_num) doubleStepProfile_eq_zero_of_nonpos doubleStepProfile_eq_one_of_le 0 _ (by push_cast; linarith) (by push_cast; linarith),
      Int.cast_zero, sub_zero, zero_add, doubleStepProfile_eq_half _ (by linarith) (by linarith)]
  contDiff_radialTwist := contDiff_const.mul
    ((Real.smoothTransition.contDiff.comp (by fun_prop)).sub
      (Real.smoothTransition.contDiff.comp (by fun_prop)))
  radialTwist_antitone := by
    intro x y hxy
    have a := Real.smoothTransition.monotone (show x - 1 ≤ y - 1 by linarith)
    have b := Real.smoothTransition.monotone (show -y - 1 ≤ -x - 1 by linarith)
    have hp : 0 < π / 2 := by positivity
    show -(π / 2) * (Real.smoothTransition (y - 1) - Real.smoothTransition (-y - 1)) ≤
      -(π / 2) * (Real.smoothTransition (x - 1) - Real.smoothTransition (-x - 1))
    nlinarith
  radialTwist_neg := by
    intro s
    show -(π / 2) * (Real.smoothTransition (-s - 1) - Real.smoothTransition (-(-s) - 1)) =
      -(-(π / 2) * (Real.smoothTransition (s - 1) - Real.smoothTransition (-s - 1)))
    rw [neg_neg]; ring
  radialTwist_eq_zero := by
    intro s hs
    rw [abs_le] at hs
    show -(π / 2) * (Real.smoothTransition (s - 1) - Real.smoothTransition (-s - 1)) = 0
    rw [Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith)]; ring
  radialTwist_eq_neg_pi_div_two := by
    intro s hs
    show -(π / 2) * (Real.smoothTransition (s - 1) - Real.smoothTransition (-s - 1)) = -(π / 2)
    rw [Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith)]; ring

end MonopoleEquations.CutoffProfile

namespace MonopoleEquations.BubbleGluing

theorem parameterBoundsHold : ParameterBoundsHold := fun g hg => MonopoleEquations.CutoffProfile.cutoffProfileProperties_of_isAdmissible g hg
instance instFactParameterBoundsHold : Fact ParameterBoundsHold := ⟨parameterBoundsHold⟩

theorem twistFunctionsNonempty : TwistFunctionsNonempty := ⟨MonopoleEquations.CutoffProfile.standardTwistFunctions⟩
instance instFactTwistFunctionsNonempty : Fact TwistFunctionsNonempty := ⟨twistFunctionsNonempty⟩

end MonopoleEquations.BubbleGluing
