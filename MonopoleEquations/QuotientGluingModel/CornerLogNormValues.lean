import MonopoleEquations.QuotientGluingModel.NeighborTubeStandingAssumptions
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.NeighborTubeCompatibility
open MonopoleEquations.BubbleGluing

variable {g : GluingData}
namespace StandingAssumptions
variable (E : StandingAssumptions g)
include E
lemma sqrt_interpolatedNorm_le_one (f : ℂ) : Real.sqrt (g.params.interpolatedNorm f) ≤ 1 := by
  have := (E.basic_cutoff.interpolatedNorm_le g.params f E.cutoffRadius_pos (by linarith [E.cutoffRadius_lt])).1
  exact Real.sqrt_le_one.mpr (by linarith [E.cutoffRadius_lt])
lemma ne_zero_and_norm_lt_of_mem_verticalTubeDomain {P : ComplexTwoSpace} (h : P ∈ verticalTubeDomain g.params) : P.1 ≠ 0 ∧ ‖P.1‖ < tubeRadius g.params ∧ P.2 ≠ 0 ∧ P.2 ≠ 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, ?_, h3, h4⟩
  have := E.sqrt_interpolatedNorm_le_one P.2; have := E.tubeRadius_pos
  calc ‖P.1‖ < tubeRadius g.params * Real.sqrt (g.params.interpolatedNorm P.2) := h2
    _ ≤ tubeRadius g.params * 1 := by gcongr
    _ = tubeRadius g.params := mul_one _
lemma ne_zero_and_norm_lt_of_mem_horizontalTubeDomain {P : ComplexTwoSpace} (h : P ∈ horizontalTubeDomain g.params) :
    P.1 ≠ 0 ∧ ‖P.1‖ < tubeRadius g.params ∧ ‖P.1‖ * ‖P.2‖ < tubeRadius g.params ∧ P.2 ≠ 0 ∧ P.2 ≠ 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, ?_, ?_, h3, h4⟩
  · calc ‖P.1‖ = ‖P.1‖ * 1 := (mul_one _).symm
      _ ≤ ‖P.1‖ * max 1 ‖P.2‖ := by gcongr; exact le_max_left _ _
      _ < _ := h2
  · calc ‖P.1‖ * ‖P.2‖ ≤ ‖P.1‖ * max 1 ‖P.2‖ := by gcongr; exact le_max_right _ _
      _ < _ := h2

lemma logNorm_eq_of_isCornerZeroInfinity {P P' : ComplexTwoSpace} (hP : P ∈ horizontalTubeDomain g.params) (hP' : P' ∈ verticalTubeDomain g.params) (hc : IsCornerZeroInfinity P P') :
    transitionAtInfinity P'.2 ≠ 0 ∧ P.2 ≠ 0 ∧ ‖P.2‖ < tubeRadius g.params ∧ logNorm P.1 = logNorm (transitionAtInfinity P'.2) ∧ logNorm P.2 = logNorm P'.1 ∧
      neckProfileAtZero P'.2 = 0 ∧ neckProfileAtInfinity P'.2 = logNorm P.1 / 4 := by
  obtain ⟨a1, a2, -, a4, -⟩ := E.ne_zero_and_norm_lt_of_mem_horizontalTubeDomain hP
  obtain ⟨b1, b2, -, -⟩ := E.ne_zero_and_norm_lt_of_mem_verticalTubeDomain hP'
  obtain ⟨c1, c2⟩ := hc
  have hd := E.tubeRadius_lt_inv_ten_pow_twelve
  have hv0 : transitionAtInfinity P'.2 ≠ 0 := c1 ▸ a1
  have hv : ‖transitionAtInfinity P'.2‖ < 1 / 200 := by rw [← c1]; linarith
  have r := E.neckProfiles_eq_of_norm_transitionAtInfinity_lt hv0 hv
  refine ⟨hv0, a4, c2 ▸ b2, by rw [c1], by rw [c2], r.1, by rw [r.2, c1]⟩

lemma logNorm_eq_of_isCornerInfinityZero {P P' : ComplexTwoSpace} (hP : P ∈ horizontalTubeDomain g.params) (hP' : P' ∈ verticalTubeDomain g.params) (hc : IsCornerInfinityZero P P') :
    transitionAtZero P'.2 ≠ 0 ∧ P.2 ≠ 0 ∧ ‖P.2⁻¹‖ < tubeRadius g.params ∧ logNorm (transitionAtZero P'.2) = logNorm P.1 + logNorm P.2 ∧
      logNorm P'.1 = -logNorm P.2 ∧ neckProfileAtZero P'.2 = (logNorm P.1 + logNorm P.2) / 4 ∧ neckProfileAtInfinity P'.2 = 0 := by
  obtain ⟨a1, -, a3, a4, -⟩ := E.ne_zero_and_norm_lt_of_mem_horizontalTubeDomain hP
  obtain ⟨b1, b2, -, -⟩ := E.ne_zero_and_norm_lt_of_mem_verticalTubeDomain hP'
  obtain ⟨c1, c2⟩ := hc
  have hd := E.tubeRadius_lt_inv_ten_pow_twelve
  have hv0 : transitionAtZero P'.2 ≠ 0 := by rw [c2]; exact neg_ne_zero.mpr (mul_ne_zero a1 a4)
  have hv : ‖transitionAtZero P'.2‖ < 1 / 200 := by rw [c2, norm_neg, norm_mul]; linarith
  have r := E.neckProfiles_eq_of_norm_transitionAtZero_lt hv0 hv
  have e1 : logNorm (transitionAtZero P'.2) = logNorm P.1 + logNorm P.2 := by rw [c2, logNorm_neg, logNorm_mul a1 a4]
  refine ⟨hv0, a4, ?_, e1, by rw [c1, logNorm_neg, logNorm_inv], by rw [r.1, e1], r.2⟩
  rw [← norm_neg (P.2⁻¹), ← c1]; exact b2
end StandingAssumptions

namespace StandingAssumptions
variable (E : StandingAssumptions g)
include E
lemma logNorm_cutoffOneSub_eq_zero_of_norm_le {w : ℂ} (h0 : w ≠ 0) (h : ‖w‖ ≤ cutoffRadius) : logNorm (cutoffOneSubAtThreePoints w) = 0 := by
  rw [E.cutoff_profile.cutoffOneSub_eq_one_of_norm_le w h0 h]; simp [logNorm]
lemma logNorm_cutoffOneSub_eq_of_inv_le_norm {w : ℂ} (h : cutoffRadius⁻¹ ≤ ‖w‖) : logNorm (cutoffOneSubAtThreePoints w) = logNorm w := by
  rw [E.cutoff_profile.cutoffOneSub_eq_neg_of_le_norm w h, logNorm_neg]
lemma logNorm_cutoffOneSub_eq_of_norm_sub_one_le {w : ℂ} (h : ‖w - 1‖ ≤ cutoffRadius) : logNorm (cutoffOneSubAtThreePoints w) = logNorm (localCoordAtOne w) := by
  rw [E.cutoff_profile.cutoffOneSub_eq_neg_localCoordAtOne w h, logNorm_neg]
end StandingAssumptions
lemma logNorm_eq_of_norm_eq {a b : ℂ} (h : ‖a‖ = ‖b‖) : logNorm a = logNorm b := by unfold logNorm; rw [h]

end MonopoleEquations.NeighborTubeCompatibility
