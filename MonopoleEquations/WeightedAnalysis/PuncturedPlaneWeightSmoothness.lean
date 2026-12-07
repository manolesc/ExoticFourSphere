import MonopoleEquations.WeightedAnalysis.PuncturedPlaneWeightBounds
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace PuncturedPlaneRadialProfiles
open WeightedPuncturedPlane

theorem contDiff_cutoff : ContDiff ℝ ∞ diskCutoff := by
  rw [contDiff_iff_contDiffAt]; intro z
  rcases eq_or_ne z 0 with rfl | hz
  · have : diskCutoff =ᶠ[𝓝 0] fun _ => (1 : ℝ) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with w hw
      rw [Metric.mem_ball, dist_zero_right] at hw
      exact cutoff_eq_one_of_norm_le hw.le
    exact contDiffAt_const.congr_of_eventuallyEq this
  · have h1 : ContDiffAt ℝ ∞ (fun w : ℂ => 2 - 2 * ‖w‖) z :=
      contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_norm ℝ hz))
    exact Real.smoothTransition.contDiff.contDiffAt.comp z h1

theorem contDiffOn_log_norm : ContDiffOn ℝ ∞ (fun z : ℂ => Real.log ‖z‖) originComplement := fun z hz =>
  ((Real.contDiffAt_log.2 (norm_ne_zero_iff.2 hz)).comp z (contDiffAt_norm ℝ hz)).contDiffWithinAt

theorem contDiff_sqrt_one_add_norm_sq : ContDiff ℝ ∞ (fun z : ℂ => √(1 + ‖z‖ ^ 2)) :=
  (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun x => by positivity

theorem contDiffOn_lengthScale : ContDiffOn ℝ ∞ lengthScale originComplement :=
  (contDiff_cutoff.contDiffOn.mul contDiffOn_log_norm).exp

theorem contDiffOn_slowWeight : ContDiffOn ℝ ∞ slowWeight originComplement :=
  contDiff_sqrt_one_add_norm_sq.contDiffOn.sub (contDiff_cutoff.contDiffOn.mul contDiffOn_log_norm)

theorem isCompact_slowWeight_sublevel (R : ℝ) : IsCompact {z | z ∈ originComplement ∧ slowWeight z ≤ R} := by
  have hδ : 0 < min (1 / 2 : ℝ) (Real.exp (1 - R)) := lt_min (by norm_num) (Real.exp_pos _)
  set δ := min (1 / 2 : ℝ) (Real.exp (1 - R)) with hδdef
  set A := Metric.closedBall (0 : ℂ) (max R 0) ∩ (Metric.ball (0 : ℂ) δ)ᶜ
  have hA : IsCompact A := (isCompact_closedBall 0 _).inter_right Metric.isOpen_ball.isClosed_compl
  have hAO : A ⊆ originComplement := fun z hz => by
    rintro (rfl : z = 0); exact hz.2 (Metric.mem_ball_self hδ)
  have hc : ContinuousOn slowWeight A := contDiffOn_slowWeight.continuousOn.mono hAO
  have hcl : IsClosed (A ∩ slowWeight ⁻¹' Iic R) := hc.preimage_isClosed_of_isClosed hA.isClosed isClosed_Iic
  have : {z | z ∈ originComplement ∧ slowWeight z ≤ R} = A ∩ slowWeight ⁻¹' Iic R := by
    ext z; constructor
    · rintro ⟨hz, hr⟩
      refine ⟨⟨?_, ?_⟩, hr⟩
      · rw [Metric.mem_closedBall, dist_zero_right]
        exact ((norm_le_slowWeight z).trans hr).trans (le_max_left _ _)
      · rw [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt]
        by_contra hlt; push Not at hlt
        have h1 : ‖z‖ ≤ 1 / 2 := hlt.le.trans (min_le_left _ _)
        have h2 := one_sub_log_norm_le_slowWeight h1
        have h3 : Real.log ‖z‖ < 1 - R := by
          have := Real.log_lt_log (norm_pos_iff.2 hz) (hlt.trans_le (min_le_right _ _))
          rwa [Real.log_exp] at this
        have : slowWeight z ≤ R := hr
        linarith
    · rintro ⟨hA', hr⟩; exact ⟨hAO hA', hr⟩
  rw [this]; exact hA.of_isClosed_subset hcl inter_subset_left

theorem exists_rpow_norm_le_mul_slowWeight_rpow (a : ℝ) (ha : 0 < a) (p : ℝ) :
    ∃ C, ∀ z ∈ originComplement, ‖z‖ ≤ 1 → ‖z‖ ^ a ≤ C * slowWeight z ^ p := by
  obtain hp | hp := le_or_gt 0 p
  · exact ⟨1, fun z _ h1 => by
      rw [one_mul]
      exact (Real.rpow_le_one (norm_nonneg _) h1 ha.le).trans (Real.one_le_rpow (one_le_slowWeight z) hp)⟩
  · have hq : 0 < -p := by linarith
    have hε : 0 < a / -p := div_pos ha hq
    have hK : 0 < 2 + 1 / (a / -p) := by positivity
    refine ⟨(2 + 1 / (a / -p)) ^ (-p), fun z hz h1 => ?_⟩
    have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
    have hl : -Real.log ‖z‖ ≤ ‖z‖ ^ (-(a / -p)) / (a / -p) := by
      have := Real.log_le_rpow_div (inv_nonneg.2 hr.le) hε
      rwa [Real.log_inv, Real.inv_rpow hr.le, ← Real.rpow_neg hr.le] at this
    have hge : 1 ≤ ‖z‖ ^ (-(a / -p)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr h1 (by linarith)
    have hlog0 : 0 ≤ -Real.log ‖z‖ := by linarith [Real.log_nonpos hr.le h1]
    have hrho : slowWeight z ≤ (2 + 1 / (a / -p)) * ‖z‖ ^ (-(a / -p)) := by
      have h0 := slowWeight_le_normLogWeight z; unfold normLogWeight at h0; rw [max_eq_right hlog0] at h0
      have e : (2 + 1 / (a / -p)) * ‖z‖ ^ (-(a / -p)) =
          2 * ‖z‖ ^ (-(a / -p)) + ‖z‖ ^ (-(a / -p)) / (a / -p) := by ring
      rw [e]; linarith
    have h2 : slowWeight z ^ (-p) ≤ (2 + 1 / (a / -p)) ^ (-p) * ‖z‖ ^ (-a) := by
      calc slowWeight z ^ (-p) ≤ ((2 + 1 / (a / -p)) * ‖z‖ ^ (-(a / -p))) ^ (-p) :=
            Real.rpow_le_rpow (slowWeight_pos z).le hrho hq.le
        _ = (2 + 1 / (a / -p)) ^ (-p) * ‖z‖ ^ (-a) := by
          rw [Real.mul_rpow hK.le (by positivity), ← Real.rpow_mul hr.le]
          congr 2; field_simp; rw [div_self hp.ne]
    have e2 : slowWeight z ^ p = (slowWeight z ^ (-p))⁻¹ := by
      rw [Real.rpow_neg (slowWeight_pos z).le, inv_inv]
    rw [e2, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos (slowWeight_pos z) _)]
    calc ‖z‖ ^ a * slowWeight z ^ (-p) ≤ ‖z‖ ^ a * ((2 + 1 / (a / -p)) ^ (-p) * ‖z‖ ^ (-a)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (2 + 1 / (a / -p)) ^ (-p) := by
          rw [mul_left_comm, ← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero, mul_one]

end PuncturedPlaneRadialProfiles
end MonopoleEquations
