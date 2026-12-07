import MonopoleEquations.BubblingCompactness.LinearChangeOfVariables
open scoped ContDiff Topology
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.EllipsoidMeanDerivative

section
variable {u : RealFourSpace → ℝ} {x : RealFourSpace} {ρ r K₁ : ℝ} {Tq : RealFourSpace ≃L[ℝ] RealFourSpace}

def weightedEllipsoidMean (u : RealFourSpace → ℝ) (x : RealFourSpace) (Tq : RealFourSpace ≃L[ℝ] RealFourSpace) (t : ℝ) : ℝ := ∫ z, radialBumpWeight z * u (x + t • Tq z)

def weightedEllipsoidMeanDeriv (u : RealFourSpace → ℝ) (x : RealFourSpace) (Tq : RealFourSpace ≃L[ℝ] RealFourSpace) (t : ℝ) : ℝ :=
  ∫ z, radialBumpWeight z * fderiv ℝ u (x + t • Tq z) (Tq z)

theorem norm_smul_apply_le (hT : ‖(Tq : RealFourSpace →L[ℝ] RealFourSpace)‖ ≤ K₁) (s : ℝ) (z : RealFourSpace) :
    ‖s • (Tq : RealFourSpace →L[ℝ] RealFourSpace) z‖ ≤ |s| * (K₁ * ‖z‖) := by
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right hT (norm_nonneg _))) (abs_nonneg _)

variable (hρ : 0 < ρ) (hu : ContDiffOn ℝ ∞ u (ball x ρ)) (hT : ‖(Tq : RealFourSpace →L[ℝ] RealFourSpace)‖ ≤ K₁)
  (hr : 0 < r) (hrK : r * K₁ ≤ ρ / 4)
include hρ hu hT hr hrK

theorem mapsTo_add_smul_ball_two {s : ℝ} (hs : |s| < r) : MapsTo (fun z => x + s • Tq z) (ball 0 2) (ball x ρ) := by
  intro z hz
  have hz' : ‖z‖ < 2 := mem_ball_zero_iff.mp hz
  have hK1 : 0 ≤ K₁ := (norm_nonneg _).trans hT
  simp only [mem_ball, dist_self_add_left]
  calc ‖s • Tq z‖ = ‖s • (Tq : RealFourSpace →L[ℝ] RealFourSpace) z‖ := rfl
    _ ≤ |s| * (K₁ * ‖z‖) := norm_smul_apply_le hT s z
    _ ≤ r * (K₁ * 2) := by gcongr
    _ < ρ := by linarith

theorem mapsTo_add_smul_closedBall {s : ℝ} (hs : |s| < r) :
    MapsTo (fun z => x + s • Tq z) (closedBall 0 1) (closedBall x (ρ / 2)) := by
  intro z hz
  have hz' : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
  have hK1 : 0 ≤ K₁ := (norm_nonneg _).trans hT
  simp only [mem_closedBall, dist_self_add_left]
  calc ‖s • Tq z‖ = ‖s • (Tq : RealFourSpace →L[ℝ] RealFourSpace) z‖ := rfl
    _ ≤ |s| * (K₁ * ‖z‖) := norm_smul_apply_le hT s z
    _ ≤ r * (K₁ * 1) := by gcongr
    _ ≤ ρ / 2 := by linarith

theorem hasDerivAt_weightedEllipsoidMean {t : ℝ} (ht : |t| < r) : HasDerivAt (weightedEllipsoidMean u x Tq) (weightedEllipsoidMeanDeriv u x Tq t) t := by
  have hcont : ∀ s : ℝ, Continuous (fun z : RealFourSpace => x + s • Tq z) := fun s => by fun_prop
  have hfdu : ContinuousOn (fderiv ℝ u) (ball x ρ) := hu.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)
  obtain ⟨D0, hD0⟩ := (isCompact_closedBall x (ρ / 2)).exists_bound_of_continuousOn
    (hfdu.mono (closedBall_subset_ball (half_lt_self hρ)))
  have hK1 : 0 ≤ K₁ := (norm_nonneg _).trans hT
  have hFc : ∀ s, |s| < r → Continuous (fun z => radialBumpWeight z * u (x + s • Tq z)) := fun s hs =>
    continuous_of_continuousOn_of_zero_outside isOpen_ball_zero_two isClosed_closedBall closedBall_zero_one_subset_ball_zero_two
      (continuous_radialBumpWeight.continuousOn.mul (hu.continuousOn.comp (hcont s).continuousOn (mapsTo_add_smul_ball_two hρ hu hT hr hrK hs)))
      fun z hz => by simp [radialBumpWeight_eq_zero_of_not_mem_closedBall hz]
  have hF'c : ∀ s, |s| < r → Continuous (fun z => radialBumpWeight z * fderiv ℝ u (x + s • Tq z) (Tq z)) :=
    fun s hs => continuous_of_continuousOn_of_zero_outside isOpen_ball_zero_two isClosed_closedBall closedBall_zero_one_subset_ball_zero_two
      (continuous_radialBumpWeight.continuousOn.mul ((hfdu.comp (hcont s).continuousOn
        (mapsTo_add_smul_ball_two hρ hu hT hr hrK hs)).clm_apply Tq.continuous.continuousOn))
      fun z hz => by simp [radialBumpWeight_eq_zero_of_not_mem_closedBall hz]
  have hIoo : Ioo (-r) r ∈ 𝓝 t := Ioo_mem_nhds (by linarith [neg_abs_le t]) (by linarith [le_abs_self t])
  have habs : ∀ s ∈ Ioo (-r) r, |s| < r := fun s hs => abs_lt.mpr hs
  have hχi : Integrable radialBumpWeight := continuous_radialBumpWeight.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall 0 1) fun z hz => radialBumpWeight_eq_zero_of_not_mem_closedBall hz)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure RealFourSpace))
    (F := fun s z => radialBumpWeight z * u (x + s • Tq z)) (F' := fun s z => radialBumpWeight z * fderiv ℝ u (x + s • Tq z) (Tq z))
    (bound := fun z => |radialBumpWeight z| * (D0 * K₁))
    hIoo ?_ ?_ ?_ ?_ ?_ ?_).2
  · filter_upwards [hIoo] with s hs using (hFc s (habs s hs)).aestronglyMeasurable
  · exact (hFc t ht).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_closedBall 0 1) fun z hz => by simp [radialBumpWeight_eq_zero_of_not_mem_closedBall hz])
  · exact (hF'c t ht).aestronglyMeasurable
  · refine Eventually.of_forall fun z s hs => ?_
    by_cases hz : z ∈ closedBall (0 : RealFourSpace) 1
    · rw [norm_mul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hy := mapsTo_add_smul_closedBall hρ hu hT hr hrK (habs s hs) hz
      calc ‖fderiv ℝ u (x + s • Tq z) (Tq z)‖ ≤ ‖fderiv ℝ u (x + s • Tq z)‖ * ‖(Tq : RealFourSpace →L[ℝ] RealFourSpace) z‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ D0 * (K₁ * 1) := by
            refine mul_le_mul (hD0 _ hy) ((ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul hT (mem_closedBall_zero_iff.mp hz) (norm_nonneg _) hK1)) (norm_nonneg _)
              ((norm_nonneg _).trans (hD0 _ hy))
        _ = D0 * K₁ := by ring
    · simp [radialBumpWeight_eq_zero_of_not_mem_closedBall hz]
  · exact hχi.abs.mul_const _
  · refine Eventually.of_forall fun z s hs => ?_
    by_cases hz : z ∈ closedBall (0 : RealFourSpace) 1
    · have hy := mapsTo_add_smul_closedBall hρ hu hT hr hrK (habs s hs) hz
      have hd : DifferentiableAt ℝ u (x + s • Tq z) :=
        (hu.differentiableOn (by simp)).differentiableAt (isOpen_ball.mem_nhds
          (closedBall_subset_ball (half_lt_self hρ) hy))
      have ha : HasDerivAt (fun s : ℝ => x + s • Tq z) (Tq z) s := by
        simpa using ((hasDerivAt_id s).smul_const (Tq z)).const_add x
      exact (hd.hasFDerivAt.comp_hasDerivAt s ha).const_mul (radialBumpWeight z)
    · simp only [radialBumpWeight_eq_zero_of_not_mem_closedBall hz, zero_mul]; exact hasDerivAt_const _ _

end
end MonopoleEquations.EllipsoidMeanDerivative
