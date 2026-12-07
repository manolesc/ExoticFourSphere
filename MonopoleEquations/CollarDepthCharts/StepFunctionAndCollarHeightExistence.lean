import MonopoleEquations.CollarDepthCharts.SmoothBumpPrimitive
import MonopoleEquations.CollarDepthCharts.ArctanSinh
open scoped ContDiff Topology Real
open Set Filter
noncomputable section
namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.SmoothBumpPrimitive

theorem stepFunctionPairExists_holds : StepFunctionPairExists := ⟨{
  nearIsometricStep := normalizedBumpPrimitive
  symmetricStep := reflectedCutoffSum
  contDiff_nearIsometricStep := contDiff_bumpPrimitive.div_const _
  nearIsometricStep_eq_zero_of_nonpos := fun t ht => by simp [normalizedBumpPrimitive, bumpPrimitive_of_nonpos ht]
  nearIsometricStep_eq_one_of_one_le := fun t ht => by simp [normalizedBumpPrimitive, bumpPrimitive_of_one_le ht, bumpPrimitive_one_pos.ne']
  deriv_nearIsometricStep_bounds := fun t => ⟨by rw [deriv_normalizedBumpPrimitive]; exact div_nonneg (unitIntervalBump_nonneg t) bumpPrimitive_one_pos.le, deriv_normalizedBumpPrimitive_le t⟩
  contDiff_symmetricStep := by
    unfold reflectedCutoffSum
    exact (contDiff_smoothlyVanishingIdentity.add (contDiff_const.sub contDiff_id)).sub (contDiff_smoothlyVanishingIdentity.comp (contDiff_const.sub contDiff_id))
  symmetricStep_eq_zero_of_le := fun t ht => by
    unfold reflectedCutoffSum
    rw [smoothlyVanishingIdentity_eq_zero_of_le (t := t) (by simpa [vanishingScale] using ht), smoothlyVanishingIdentity_eq_self_of_two_mul_le (t := 1 - t) (by norm_num [vanishingScale] at *; linarith)]
    ring
  symmetricStep_eq_self_of_mem := fun t h1 h2 => by
    unfold reflectedCutoffSum
    rw [smoothlyVanishingIdentity_eq_self_of_two_mul_le (t := t) (by norm_num [vanishingScale] at *; linarith),
      smoothlyVanishingIdentity_eq_self_of_two_mul_le (t := 1 - t) (by norm_num [vanishingScale] at *; linarith)]
    ring
  symmetricStep_add_symmetricStep_one_sub := fun t => by unfold reflectedCutoffSum; ring_nf
  deriv_symmetricStep_nonneg := fun t => reflectedCutoffSum_monotone.deriv_nonneg }⟩

instance instFactDeformationScheduleExists : Fact StepFunctionPairExists := ⟨stepFunctionPairExists_holds⟩

theorem collarHeightSpec_holds : CollarHeightSpec := by
  intro c L hA hL
  have hML : 0 < lengthScale c L := by unfold lengthScale; linarith
  have hk : 0 < lengthScale c L / π := div_pos hML Real.pi_pos
  have hHH : collarHeight c L = fun h => lengthScale c L / π * TubeModelGeometry.arctanSinh h := rfl
  refine ⟨?_, fun h => ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hHH]; exact contDiff_const.mul contDiff_arctanSinh
  · rw [hHH, ((hasDerivAt_arctanSinh h).const_mul (lengthScale c L / π)).deriv]
    exact mul_pos hk (one_div_one_add_sinh_sq_mul_cosh_pos h)
  · simp only [hHH, arctanSinh_neg]; ring
  · intro hh
    simp only [hHH]
    rw [abs_mul, abs_of_pos hk]
    have h1 := abs_arctanSinh_le_abs (TubeModelGeometry.invTubeRadius * h)
    have h2 : |TubeModelGeometry.invTubeRadius * h| < 1 / 1000 := by
      rw [abs_mul, TubeModelGeometry.invTubeRadius, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 1000)]
      nlinarith [abs_nonneg h]
    have h3 : lengthScale c L / π ≤ L := by
      rw [div_le_iff₀ Real.pi_pos]; unfold lengthScale; nlinarith [Real.pi_gt_three]
    calc lengthScale c L / π * |TubeModelGeometry.arctanSinh (TubeModelGeometry.invTubeRadius * h)| ≤ lengthScale c L / π * |TubeModelGeometry.invTubeRadius * h| :=
          mul_le_mul_of_nonneg_left h1 hk.le
      _ < lengthScale c L / π * (1 / 1000) := mul_lt_mul_of_pos_left h2 hk
      _ ≤ L / 1000 := by linarith
  · intro hh
    have : collarHeight c L h / lengthScale c L = TubeModelGeometry.arctanSinh h / π := by
      simp only [hHH]; field_simp
    rw [this, abs_div, abs_of_pos Real.pi_pos, div_le_iff₀ Real.pi_pos]
    have := abs_arctanSinh_le_of_abs_le_eleven hh
    linarith
  · intro hh
    have h1 := arctanSinh_le_of_lt_eleven hh
    have h2 : collarHeight c L h ≤ lengthScale c L / π * (π / 2 - π / 10 ^ 5) := by
      simp only [hHH]; exact mul_le_mul_of_nonneg_left h1 hk.le
    have h3 : lengthScale c L / π * (π / 2 - π / 10 ^ 5) = lengthScale c L * (1 / 2 - 1 / 10 ^ 5) := by
      field_simp
    rw [h3] at h2
    unfold lengthScale at h2
    nlinarith
  · intro a b hab
    simp only [hHH]
    exact mul_lt_mul_of_pos_left (arctanSinh_strictMono hab) hk

instance instFactHeightFunctionFacts : Fact CollarHeightSpec := ⟨collarHeightSpec_holds⟩

end MonopoleEquations.BubbleGluing
