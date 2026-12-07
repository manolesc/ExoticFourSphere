import MonopoleEquations.CuspNeckDensities.ModulusChangeOfProfileBubbleSide
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.RadialNeckRescaleTransplant
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

variable {G Gi : ℝ → ℝ}

section
variable (hN : NeckRescalingFamilyProperties) (hG : IsNeckCoordinate G Gi) (hA : TwoArtanhHalfProperties) (hD : SmoothDiffeoFamilyClosure) (hL : LatticeTransplantSmoothFamily)
variable {l l' : ℝ} (hl : 10 < l) (hl' : 10 < l')
include hN hG hA hD hL hl hl'

lemma modulusChangeOfProfile_mem_offPunctures_of_mem (hP : PunctureEstimatesHold) {z : ℂ} (h : z ∈ offPunctures l) : modulusChangeOfProfile G Gi l l' z ∈ offPunctures l' := by
  simp only [offPunctures, mem_ofPred_eq] at h ⊢
  rw [(latticeIndex_modulusChangeOfProfile hN hG hA hD hL hl hl' z).2.2]
  obtain ⟨h1, h2⟩ := h
  constructor
  · intro e
    apply h1
    have := congrArg (modulusChangeOfProfile G Gi l' l) e
    rwa [modulusChangeOfProfile_swap_apply_apply hN hG hA hD hL hl hl', modulusChangeOfProfile_puncturePos hN hG hA hD hL hl' hl hP] at this
  · intro e
    apply h2
    have := congrArg (modulusChangeOfProfile G Gi l' l) e
    rwa [modulusChangeOfProfile_swap_apply_apply hN hG hA hD hL hl hl', (modulusChangeOfProfile_neg_conj hN hG hA hD hL hl' hl _).2,
      modulusChangeOfProfile_puncturePos hN hG hA hD hL hl' hl hP] at this

lemma modulusChangeOfProfile_mem_offPunctures_iff (hP : PunctureEstimatesHold) (z : ℂ) : modulusChangeOfProfile G Gi l l' z ∈ offPunctures l' ↔ z ∈ offPunctures l := by
  refine ⟨fun h => ?_, modulusChangeOfProfile_mem_offPunctures_of_mem hN hG hA hD hL hl hl' hP⟩
  have := modulusChangeOfProfile_mem_offPunctures_of_mem hN hG hA hD hL hl' hl hP h
  rwa [modulusChangeOfProfile_swap_apply_apply hN hG hA hD hL hl hl'] at this

lemma modulusChangeOfProfile_eq_self_of_abs_re_le {z : ℂ} (h1 : |z.re| ≤ min l l' / 4) (h2 : |z.im| ≤ π)
    (h3 : ‖z‖ < 1 → Real.exp (-(min l l' / 2)) ≤ ‖localCoordAtOne (exp z)‖) : modulusChangeOfProfile G Gi l l' z = z := by
  have l0 : 0 < l := by linarith
  have l0' : 0 < l' := by linarith
  have hm : 10 < min l l' := lt_min hl hl'
  have hml : min l l' ≤ l := min_le_left l l'
  by_cases hz : ‖z‖ < 1
  · have hd := modulusChangeOfProfile_of_norm_sub_latticePoint_lt_one hN hG hA hD hL hl hl' (z := z) (j := 0) (k := 0) (by rwa [latticePoint_zero, sub_zero])
    simp only [latticePoint_zero, sub_zero, zero_add] at hd
    rw [hd.1, radialNeckRescale_eq_self_of_exp_le_norm hN hG l0 l0' (h3 hz), (hA.twoArtanhHalf_localCoord_exp z (by linarith)).1]
  · rw [modulusChangeOfProfile_apply, latticeTransplant_eq_self_of_forall_half_le_norm_sub, stripNeckRescale_eq_self_of_abs_re_le hN hG l0 l0' h1]
    intro j k
    by_cases hj : j = 0
    · by_cases hk : k = 0
      · subst hj hk; rw [latticePoint_zero, sub_zero]; linarith [not_lt.1 hz]
      · have hk1 : (1:ℝ) ≤ |(k:ℝ)| := by exact_mod_cast Int.one_le_abs hk
        have him : (z - rectangularLatticePoint l j k).im = z.im - k * (2 * π) := by simp [latticePoint_im]
        have h4 := Complex.abs_im_le_norm (z - rectangularLatticePoint l j k)
        rw [him] at h4
        have h5 : |(k:ℝ) * (2 * π)| - |z.im| ≤ |z.im - k * (2 * π)| := by
          rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
        rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * π)] at h5
        have h6 : 2 * π ≤ |(k:ℝ)| * (2 * π) := by nlinarith [Real.pi_pos]
        linarith [Real.pi_gt_three]
    · have hj1 : (1:ℝ) ≤ |(j:ℝ)| := by exact_mod_cast Int.one_le_abs hj
      have hre : (z - rectangularLatticePoint l j k).re = z.re - j * l := by simp [latticePoint_re]
      have h4 := Complex.abs_re_le_norm (z - rectangularLatticePoint l j k)
      rw [hre] at h4
      have h5 : |(j:ℝ) * l| - |z.re| ≤ |z.re - j * l| := by
        rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
      rw [abs_mul, abs_of_pos l0] at h5
      have h6 : l ≤ |(j:ℝ)| * l := by nlinarith
      linarith

lemma twistCoordOfLog_modulusChangeOfProfile {z : ℂ} (h1 : ‖z‖ < 1) (h2 : ‖localCoordAtOne (exp z)‖ ≤ Real.exp (-(2 * l) + min l l' / 2)) :
    twistCoordOfLog l' (modulusChangeOfProfile G Gi l l' z) = twistCoordOfLog l z := by
  have l0 : 0 < l := by linarith
  have l0' : 0 < l' := by linarith
  have hd := modulusChangeOfProfile_of_norm_sub_latticePoint_lt_one hN hG hA hD hL hl hl' (z := z) (j := 0) (k := 0) (by rwa [latticePoint_zero, sub_zero])
  simp only [latticePoint_zero, sub_zero, zero_add] at hd
  have e : Real.exp (2 * l) = Real.exp (2 * l') * Real.exp (2 * l - 2 * l') := by
    rw [← Real.exp_add]; ring_nf
  simp only [twistCoordOfLog]
  rw [hd.2.2, radialNeckRescale_eq_mul_exp_of_norm_le hN hG l0 l0' h2, e]
  congr 1; push_cast; ring

end

end MonopoleEquations.RadialNeckRescaleTransplant
