import MonopoleEquations.QuotientGluingModel.NeighborCompatibility
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.NeighborTubeCompatibility
open MonopoleEquations.BubbleGluing

variable {g : GluingData}
lemma logNorm_zero : logNorm 0 = 0 := by simp [logNorm]
namespace StandingAssumptions
variable (E : StandingAssumptions g)
include E
lemma ne_zero_of_scaledLogNorm_lt {z : ℂ} {a : ℝ} (ha : a ≤ 0) (h : g.scaledLogNorm z < a) : z ≠ 0 := by
  intro e; rw [e, E.scaledLogNorm_eq, logNorm_zero] at h; simp at h; linarith
lemma norm_lt_exp_of_scaledLogNorm_lt {z : ℂ} {a : ℝ} (hz : z ≠ 0) (h : g.scaledLogNorm z < a) : ‖z‖ < Real.exp (a * g.depth / 1000) := by
  apply norm_lt_exp_of_logNorm_lt hz
  rw [E.scaledLogNorm_eq] at h; have := E.depth_pos
  rw [div_lt_iff₀ this] at h; linarith
lemma exp_neg_depth_div_five_lt_tubeRadius_mul_cutoffRadius : Real.exp (-g.depth / 5) < tubeRadius g.params * g.params.cutoffRadius := by
  have h1 := E.exp_neg_depth_div_lt_tubeRadius; have h2 := E.exp_neg_depth_div_lt_cutoffRadius; have := E.depth_pos
  calc Real.exp (-g.depth / 5) ≤ Real.exp (-g.depth / 1000) * Real.exp (-g.depth / 4000) := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; linarith
    _ < tubeRadius g.params * g.params.cutoffRadius := mul_lt_mul'' h1 h2 (Real.exp_pos _).le (Real.exp_pos _).le
lemma exp_neg_depth_div_two_lt_tubeRadius_sq : Real.exp (-g.depth / 2) < tubeRadius g.params ^ 2 := by
  have h1 := E.exp_neg_depth_div_lt_tubeRadius; have := E.depth_pos
  calc Real.exp (-g.depth / 2) ≤ Real.exp (-g.depth / 1000) ^ 2 := by
        rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr; push_cast; linarith
    _ < tubeRadius g.params ^ 2 := pow_lt_pow_left₀ h1 (Real.exp_pos _).le (by norm_num)
lemma tubeRadius_lt_cutoffRadius : tubeRadius g.params < g.params.cutoffRadius := by
  have h1 := E.tubeRadius_lt_cutoffRadius_pow_four; have h2 := E.cutoffRadius_pos; have h3 := E.cutoffRadius_lt
  have : g.params.cutoffRadius ^ 4 ≤ g.params.cutoffRadius := by
    calc g.params.cutoffRadius ^ 4 = g.params.cutoffRadius * g.params.cutoffRadius ^ 3 := by ring
      _ ≤ g.params.cutoffRadius * 1 := by gcongr; exact pow_le_one₀ h2.le (by linarith)
      _ = g.params.cutoffRadius := mul_one _
  linarith
lemma tubeRadius_lt_cutoffRadius_div_four : tubeRadius g.params < g.params.cutoffRadius / 4 := by
  have h1 := E.tubeRadius_lt_cutoffRadius_pow_four; have h2 := E.cutoffRadius_pos; have h3 := E.cutoffRadius_lt
  have : g.params.cutoffRadius ^ 4 ≤ g.params.cutoffRadius := by
    calc g.params.cutoffRadius ^ 4 = g.params.cutoffRadius * g.params.cutoffRadius ^ 3 := by ring
      _ ≤ g.params.cutoffRadius * 1 := by gcongr; exact pow_le_one₀ h2.le (by linarith)
      _ = g.params.cutoffRadius := mul_one _
  linarith
lemma exp_neg_depth_div_five_lt_tubeRadius : Real.exp (-g.depth / 5) < tubeRadius g.params := by
  have := E.exp_neg_depth_div_five_lt_tubeRadius_mul_cutoffRadius; have := E.cutoffRadius_lt; have := E.tubeRadius_pos; nlinarith

lemma mem_verticalTubeDomain_of_norm_lt_of_cutoffRadius_le {P : ComplexTwoSpace} (h1 : P.1 ≠ 0) (hs : ‖P.1‖ < Real.exp (-g.depth / 5)) (h0 : P.2 ≠ 0)
    (hf : g.params.cutoffRadius ≤ ‖P.2 - 1‖) : P ∈ verticalTubeDomain g.params := by
  have hc := E.cutoffRadius_pos; have hc' := E.cutoffRadius_lt
  refine ⟨h1, ?_, h0, ?_⟩
  · have hL := E.basic_cutoff.half_cutoffRadius_le_interpolatedNorm g.params P.2 hc (by linarith) hf
    have hs2 : g.params.cutoffRadius ≤ Real.sqrt (g.params.interpolatedNorm P.2) := by
      rw [Real.le_sqrt hc.le (by linarith)]; nlinarith
    calc ‖P.1‖ < tubeRadius g.params * g.params.cutoffRadius := lt_trans hs E.exp_neg_depth_div_five_lt_tubeRadius_mul_cutoffRadius
      _ ≤ tubeRadius g.params * Real.sqrt (g.params.interpolatedNorm P.2) := by gcongr; exact E.tubeRadius_pos.le
  · intro e; rw [e] at hf; simp at hf; linarith

lemma exists_isCornerZeroInfinity_of_mem_horizontalTubeDomain {P : ComplexTwoSpace} (hP : P ∈ horizontalTubeDomain g.params) (hs : ‖P.2‖ < Real.exp (-g.depth / 5)) :
    ∃ P' ∈ verticalTubeDomain g.params, IsCornerZeroInfinity P P' := by
  obtain ⟨a1, a2, -, a4, -⟩ := E.ne_zero_and_norm_lt_of_mem_horizontalTubeDomain hP
  have hd := E.tubeRadius_lt_inv_ten_pow_twelve
  refine ⟨(P.2, 1 / P.1 + 1 / 2), ?_, (transitionAtInfinity_one_div_add_half a1).symm, rfl⟩
  have hv := transitionAtInfinity_one_div_add_half a1
  have hf := norm_bounds_of_three_le_norm (three_le_norm_of_norm_transitionAtInfinity_lt (f := 1 / P.1 + 1 / 2) (by rw [hv]; exact a1) (by rw [hv]; linarith))
  apply E.mem_verticalTubeDomain_of_norm_lt_of_cutoffRadius_le a4 hs
  · intro e; simp only at e; rw [e] at hf; simp at hf
  · simp only; linarith [hf.2.2, E.cutoffRadius_lt]

lemma exists_isCornerInfinityZero_of_mem_horizontalTubeDomain {P : ComplexTwoSpace} (hP : P ∈ horizontalTubeDomain g.params) (hs : ‖P.2⁻¹‖ < Real.exp (-g.depth / 5)) :
    ∃ P' ∈ verticalTubeDomain g.params, IsCornerInfinityZero P P' := by
  obtain ⟨a1, a2, a3, a4, -⟩ := E.ne_zero_and_norm_lt_of_mem_horizontalTubeDomain hP
  have hd := E.tubeRadius_lt_inv_ten_pow_twelve
  set n : ℂ := -(P.1 * P.2) with hn
  have hn0 : n ≠ 0 := neg_ne_zero.mpr (mul_ne_zero a1 a4)
  have hnn : ‖n‖ < tubeRadius g.params := by rw [hn, norm_neg, norm_mul]; exact a3
  have h2n : 2 + n ≠ 0 := by
    intro e; rw [show n = -2 by linear_combination e] at hnn; norm_num at hnn; linarith
  have hv := transitionAtZero_two_mul_div_two_add h2n
  refine ⟨(-P.2⁻¹, 2 * n / (2 + n)), ?_, rfl, hv⟩
  have hf0 : 2 * n / (2 + n) ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero hn0) h2n
  have hs8 := norm_le_of_norm_transitionAtZero_lt (f := 2 * n / (2 + n)) (by rw [hv]; exact hn0) (by rw [hv]; linarith)
  have hf := norm_bounds_of_norm_le_quarter (le_trans hs8 (by norm_num))
  apply E.mem_verticalTubeDomain_of_norm_lt_of_cutoffRadius_le (neg_ne_zero.mpr (inv_ne_zero a4)) (by simpa using hs) hf0
  simp only; linarith [hf.2.2, E.cutoffRadius_lt]

lemma exists_isCornerZeroInfinity_of_mem_verticalTubeDomain {P : ComplexTwoSpace} (hP : P ∈ verticalTubeDomain g.params) (h0 : transitionAtInfinity P.2 ≠ 0) (hs : ‖transitionAtInfinity P.2‖ < Real.exp (-g.depth / 5)) :
    ∃ P' ∈ horizontalTubeDomain g.params, IsCornerZeroInfinity P' P := by
  obtain ⟨b1, b2, -, -⟩ := E.ne_zero_and_norm_lt_of_mem_verticalTubeDomain hP
  have hd := E.tubeRadius_lt_inv_ten_pow_twelve; have h5 := E.exp_neg_depth_div_five_lt_tubeRadius
  refine ⟨(transitionAtInfinity P.2, P.1), ⟨h0, ?_, b1, ?_⟩, rfl, rfl⟩
  · simp only
    rw [max_eq_left (by linarith), mul_one]; linarith
  · intro e; simp only at e; rw [e] at b2; simp at b2; linarith

lemma exists_isCornerInfinityZero_of_mem_verticalTubeDomain {P : ComplexTwoSpace} (hP : P ∈ verticalTubeDomain g.params) (h0 : transitionAtZero P.2 ≠ 0) (hs : ‖transitionAtZero P.2‖ < Real.exp (-g.depth / 5)) :
    ∃ P' ∈ horizontalTubeDomain g.params, IsCornerInfinityZero P' P := by
  obtain ⟨b1, b2, -, -⟩ := E.ne_zero_and_norm_lt_of_mem_verticalTubeDomain hP
  have hd := E.tubeRadius_lt_inv_ten_pow_twelve; have h5 := E.exp_neg_depth_div_five_lt_tubeRadius
  have hb : 0 < ‖P.1‖ := norm_pos_iff.mpr b1
  refine ⟨(transitionAtZero P.2 * P.1, -P.1⁻¹), ⟨mul_ne_zero h0 b1, ?_, neg_ne_zero.mpr (inv_ne_zero b1), ?_⟩, ?_, ?_⟩
  · simp only
    have hi : 1 ≤ ‖-P.1⁻¹‖ := by
      rw [norm_neg, norm_inv]; exact one_le_inv₀ hb |>.mpr (by linarith)
    rw [max_eq_right hi, norm_mul, norm_neg, norm_inv, mul_assoc, mul_inv_cancel₀ hb.ne', mul_one]
    linarith
  · intro e
    have : P.1 = -1 := by
      have e' : P.1⁻¹ = -1 := by linear_combination -e
      rw [← inv_inv P.1, e']; norm_num
    rw [this] at b2; simp at b2; linarith
  · simp
  · simp only; field_simp

lemma interpolatedNorm_eq_norm_localCoordAtOne {f : ℂ} (h : ‖f - 1‖ ≤ g.params.cutoffRadius) : g.params.interpolatedNorm f = ‖localCoordAtOne f‖ := by
  unfold Parameters.interpolatedNorm; rw [E.basic_cutoff.cutoffNearOne_eq_one g.params f E.cutoffRadius_pos h]; ring

lemma exists_isCornerIndexTwo_of_mem_verticalTubeDomain {P : ComplexTwoSpace} (hP : P ∈ verticalTubeDomain g.params) (h0 : localCoordAtOne P.2 ≠ 0) (hs : ‖localCoordAtOne P.2‖ < Real.exp (-g.depth / 2)) :
    ∃ P' ∈ verticalTubeDomain g.params, IsCornerIndexTwo g.params P P' ∧ IsCornerIndexTwo g.params P' P := by
  obtain ⟨a1, a2, a3, a4⟩ := hP
  have hd := E.tubeRadius_lt_inv_ten_pow_twelve; have hk2 := E.exp_neg_depth_div_two_lt_tubeRadius_sq; have hk3 := E.tubeRadius_lt_cutoffRadius; have hdp := E.tubeRadius_pos
  have hc := E.cutoffRadius_pos; have hc' := E.cutoffRadius_lt
  set X0 := localCoordAtOne P.2 with hX0
  have hX0p : 0 < ‖X0‖ := norm_pos_iff.mpr h0
  have hXd : ‖X0‖ < tubeRadius g.params ^ 2 := lt_trans hs hk2
  have hd2 : tubeRadius g.params ^ 2 ≤ tubeRadius g.params / 4 := by nlinarith
  have hk4 := E.tubeRadius_lt_cutoffRadius_div_four
  have hf1 : ‖P.2 - 1‖ < g.params.cutoffRadius := by
    have := norm_sub_one_le_of_norm_localCoordAtOne_le h0 (by linarith); rw [← hX0] at this; linarith
  rw [E.interpolatedNorm_eq_norm_localCoordAtOne hf1.le] at a2
  set X := P.1 ^ 2 / X0 with hX
  have hX0' : X ≠ 0 := div_ne_zero (pow_ne_zero 2 a1) h0
  have hnX : ‖X‖ = ‖P.1‖ ^ 2 / ‖X0‖ := by rw [hX, norm_div, norm_pow]
  have hs0 : Real.sqrt ‖X0‖ < tubeRadius g.params := by
    rw [Real.sqrt_lt' hdp]; exact hXd
  have hXs : ‖X‖ < tubeRadius g.params ^ 2 := by
    rw [hnX, div_lt_iff₀ hX0p]
    have : ‖P.1‖ ^ 2 < (tubeRadius g.params * Real.sqrt ‖X0‖) ^ 2 := pow_lt_pow_left₀ a2 (norm_nonneg _) (by norm_num)
    rw [mul_pow, Real.sq_sqrt hX0p.le] at this; nlinarith
  have h2X : (2 : ℂ) - X ≠ 0 := by
    intro e; rw [show X = 2 by linear_combination -e] at hXs; norm_num at hXs; nlinarith
  have hXX := localCoordAtOne_two_add_div_two_sub h2X
  set f' := (2 + X) / (2 - X) with hf'
  have hf'1 : ‖f' - 1‖ < g.params.cutoffRadius := by
    have := norm_sub_one_le_of_norm_localCoordAtOne_le (w := f') (by rw [hXX]; exact hX0') (by rw [hXX]; linarith); rw [hXX] at this; linarith
  have hprod : X0 * localCoordAtOne f' = P.1 ^ 2 := by rw [hXX, hX]; field_simp
  refine ⟨(P.1, f'), ⟨a1, ?_, ?_, ?_⟩, ⟨hf1, hf'1, rfl, hprod⟩, ⟨hf'1, hf1, rfl, by rw [mul_comm]; exact hprod⟩⟩
  · simp only
    rw [E.interpolatedNorm_eq_norm_localCoordAtOne hf'1.le, hXX, hnX, Real.sqrt_div' _ hX0p.le, Real.sqrt_sq (norm_nonneg _)]
    have hsp : 0 < Real.sqrt ‖X0‖ := Real.sqrt_pos.mpr hX0p
    rw [mul_div_assoc', lt_div_iff₀ hsp]
    have : 0 < ‖P.1‖ := norm_pos_iff.mpr a1
    nlinarith
  · simp only; intro e; rw [e] at hf'1; simp at hf'1; linarith
  · simp only; intro e; rw [e] at hXX; unfold localCoordAtOne at hXX; simp at hXX; exact hX0' hXX.symm

lemma exists_isNodeCorner_of_mem_horizontalTubeDomain {P : ComplexTwoSpace} (hP : P ∈ horizontalTubeDomain g.params) (h0 : localCoordAtOne P.2 ≠ 0) (hs : ‖localCoordAtOne P.2‖ < Real.exp (-g.depth / 2)) :
    ∃ P' ∈ horizontalTubeDomain g.params, IsNodeCorner g.params P P' ∧ IsNodeCorner g.params P' P := by
  obtain ⟨a1, a2, -, -, -⟩ := E.ne_zero_and_norm_lt_of_mem_horizontalTubeDomain hP
  have hd := E.tubeRadius_lt_inv_ten_pow_twelve; have hk2 := E.exp_neg_depth_div_two_lt_tubeRadius_sq; have hk3 := E.tubeRadius_lt_cutoffRadius; have hdp := E.tubeRadius_pos
  have hc := E.cutoffRadius_pos; have hc' := E.cutoffRadius_lt
  have hXd : ‖localCoordAtOne P.2‖ < tubeRadius g.params ^ 2 := lt_trans hs hk2
  have hd2 : tubeRadius g.params ^ 2 ≤ tubeRadius g.params / 4 := by nlinarith
  have hk4 := E.tubeRadius_lt_cutoffRadius_div_four
  have hf1 : ‖P.2 - 1‖ < g.params.cutoffRadius := by
    have := norm_sub_one_le_of_norm_localCoordAtOne_le h0 (by linarith); linarith
  have h2 : (2 : ℂ) - -P.1 ≠ 0 := by
    intro e; rw [show P.1 = -2 by linear_combination e] at a2; norm_num at a2; linarith
  have hXX := localCoordAtOne_two_add_div_two_sub h2
  set w' := (2 + -P.1) / (2 - -P.1) with hw'
  have hw1 : ‖w' - 1‖ < g.params.cutoffRadius := by
    have := norm_sub_one_le_of_norm_localCoordAtOne_le (w := w') (by rw [hXX]; exact neg_ne_zero.mpr a1) (by rw [hXX, norm_neg]; linarith)
    rw [hXX, norm_neg] at this; linarith
  have hN1 : IsNodeCorner g.params P (-localCoordAtOne P.2, w') := ⟨hf1, hw1, by simp only; rw [hXX, neg_neg], rfl⟩
  refine ⟨(-localCoordAtOne P.2, w'), ⟨neg_ne_zero.mpr h0, ?_, ?_, ?_⟩, hN1, ⟨hw1, hf1, rfl, hN1.2.2.1⟩⟩
  · simp only
    have : ‖w'‖ ≤ 2 := by
      have := norm_add_le (w' - 1) 1; simp at this; linarith
    have hm : max 1 ‖w'‖ ≤ 2 := max_le (by norm_num) this
    rw [norm_neg]
    calc ‖localCoordAtOne P.2‖ * max 1 ‖w'‖ ≤ ‖localCoordAtOne P.2‖ * 2 := by gcongr
      _ < tubeRadius g.params := by linarith
  · simp only; intro e; rw [e] at hw1; simp at hw1; linarith
  · simp only; intro e; rw [e] at hXX; unfold localCoordAtOne at hXX; simp at hXX; exact a1 hXX
end StandingAssumptions
end MonopoleEquations.NeighborTubeCompatibility
