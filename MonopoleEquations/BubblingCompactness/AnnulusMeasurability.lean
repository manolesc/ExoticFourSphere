import MonopoleEquations.BubblingCompactness.CoupledFieldSystem
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace AnnulusIntegralEstimates

theorem isOpen_annulus (z : RealFourSpace) (c d : ℝ) : IsOpen (annulus z c d) :=
  isOpen_ball.sdiff isClosed_closedBall

theorem measurableSet_annulus (z : RealFourSpace) (c d : ℝ) : MeasurableSet (annulus z c d) :=
  measurableSet_ball.diff measurableSet_closedBall

theorem mem_annulus {z y : RealFourSpace} {c d : ℝ} : y ∈ annulus z c d ↔ c < ‖y - z‖ ∧ ‖y - z‖ < d := by
  simp only [annulus, Set.mem_sdiff, mem_ball, mem_closedBall, dist_eq_norm, not_le]; tauto

theorem annulus_subset_annulus {z : RealFourSpace} {c d c' d' : ℝ} (hc : c ≤ c') (hd : d' ≤ d) : annulus z c' d' ⊆ annulus z c d := by
  intro y hy; rw [mem_annulus] at hy ⊢; constructor <;> linarith [hy.1, hy.2]

theorem annulus_subset_ball {z : RealFourSpace} {c d d' : ℝ} (hd : d ≤ d') : annulus z c d ⊆ ball z d' := by
  intro y hy; rw [mem_annulus] at hy; rw [mem_ball, dist_eq_norm]; linarith [hy.2]

theorem ball_subset_annulus {x z : RealFourSpace} {ρ c d : ℝ} (hc : c ≤ ‖x - z‖ - ρ) (hd : ‖x - z‖ + ρ ≤ d) :
    ball x ρ ⊆ annulus z c d := by
  intro y hy
  rw [mem_ball, dist_eq_norm] at hy
  rw [mem_annulus]
  have t1 : ‖y - z‖ ≤ ‖y - x‖ + ‖x - z‖ := by
    calc ‖y - z‖ = ‖(y - x) + (x - z)‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
  have t2 : ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by
    calc ‖x - z‖ = ‖(x - y) + (y - z)‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
  rw [norm_sub_rev x y] at t2
  constructor <;> linarith

theorem integrableOn_annulus_of_continuousOn {F : Type} [NormedAddCommGroup F] {f : RealFourSpace → F} {z : RealFourSpace} {c d c' d' : ℝ}
    (hf : ContinuousOn f (annulus z c d)) (hc : c < c') (hd : d' < d) : IntegrableOn f (annulus z c' d') := by
  have hK : IsCompact (closedBall z d' \ ball z c') := (isCompact_closedBall z d').diff isOpen_ball
  have hKs : closedBall z d' \ ball z c' ⊆ annulus z c d := by
    intro y ⟨h1, h2⟩
    rw [mem_closedBall] at h1; rw [mem_ball, not_lt] at h2
    exact ⟨mem_ball.2 (by linarith), fun h => by rw [mem_closedBall] at h; linarith⟩
  refine ((hf.mono hKs).integrableOn_compact hK).mono_set ?_
  intro y ⟨h1, h2⟩
  rw [mem_ball] at h1; rw [mem_closedBall, not_le] at h2
  exact ⟨mem_closedBall.2 h1.le, fun h => by rw [mem_ball] at h; linarith⟩

def volumeUnitBall : ℝ := volume.real (ball (0 : RealFourSpace) 1)

theorem volumeUnitBall_pos : 0 < volumeUnitBall := by
  unfold volumeUnitBall; rw [measureReal_def]
  exact ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne

theorem volume_real_ball (x : RealFourSpace) {R : ℝ} (hR : 0 ≤ R) : volume.real (ball x R) = R ^ 4 * volumeUnitBall := by
  rw [volumeUnitBall, measureReal_def, measureReal_def, Measure.addHaar_ball volume x hR, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin]

theorem integral_annulus_norm_sub_rpow (z : RealFourSpace) {c d p : ℝ} (hc : 0 < c) (hcd : c ≤ d) (hp : p ≠ -4) :
    ∫ y in annulus z c d, ‖y - z‖ ^ p = 4 * volumeUnitBall * ((d ^ (p + 4) - c ^ (p + 4)) / (p + 4)) := by
  have h1 : ∫ y in annulus z c d, ‖y - z‖ ^ p =
      ∫ y, (Ioo c d).indicator (fun t : ℝ => t ^ p) ‖y - z‖ := by
    rw [← integral_indicator (measurableSet_annulus z c d)]
    congr 1; ext y
    by_cases h : y ∈ annulus z c d
    · have h' := mem_annulus.1 h
      rw [indicator_of_mem h, indicator_of_mem (show ‖y - z‖ ∈ Ioo c d from h')]
    · have h' : ‖y - z‖ ∉ Ioo c d := fun h2 => h (mem_annulus.2 h2)
      rw [indicator_of_notMem h, indicator_of_notMem h']
  rw [h1, integral_sub_right_eq_self (fun x : RealFourSpace => (Ioo c d).indicator (fun t : ℝ => t ^ p) ‖x‖) z,
    integral_fun_norm_addHaar volume (fun t => (Ioo c d).indicator (fun t : ℝ => t ^ p) t),
    finrank_euclideanSpace_fin]
  have h2 : ∫ y in Ioi (0 : ℝ), y ^ (4 - 1) • (Ioo c d).indicator (fun t : ℝ => t ^ p) y =
      ∫ y in Ioo c d, y ^ (p + 3) := by
    have e1 : (fun y : ℝ => y ^ (4 - 1) • (Ioo c d).indicator (fun t : ℝ => t ^ p) y) =
        (Ioo c d).indicator (fun t : ℝ => t ^ (p + 3)) := by
      ext y
      by_cases hy : y ∈ Ioo c d
      · rw [indicator_of_mem hy, indicator_of_mem hy, smul_eq_mul]
        have hy0 : 0 < y := hc.trans hy.1
        rw [Real.rpow_add hy0, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        norm_num; ring
      · rw [indicator_of_notMem hy, indicator_of_notMem hy, smul_zero]
    rw [e1, setIntegral_indicator measurableSet_Ioo]
    have e2 : Ioi (0 : ℝ) ∩ Ioo c d = Ioo c d := by
      ext y; simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
      constructor
      · rintro ⟨_, h⟩; exact h
      · rintro h; exact ⟨hc.trans h.1, h⟩
    rw [e2]
  rw [h2, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hcd,
    integral_rpow (Or.inr ⟨by intro h; apply hp; linarith, by
      rw [Set.uIcc_of_le hcd]; intro h; linarith [h.1]⟩)]
  rw [nsmul_eq_mul, smul_eq_mul, volumeUnitBall]
  have e3 : p + 3 + 1 = p + 4 := by ring
  rw [e3]; push_cast; ring

end AnnulusIntegralEstimates
end MonopoleEquations
