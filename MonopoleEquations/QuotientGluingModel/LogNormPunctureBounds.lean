import MonopoleEquations.QuotientGluingModel.NormalizedGluingMaps
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.TubeStripOpenness
open MonopoleEquations.BubbleGluing

theorem logNorm_zero : logNorm 0 = 0 := by simp [logNorm]

theorem continuousAt_logNorm {X : Type} [TopologicalSpace X] {f : X → ℂ} {x : X} (hf : ContinuousAt f x)
    (h : f x ≠ 0) : ContinuousAt (fun y => logNorm (f y)) x :=
  hf.norm.log (norm_ne_zero_iff.2 h)

theorem continuousAt_scaledLogNorm (g : GluingData) {X : Type} [TopologicalSpace X] {f : X → ℂ} {x : X}
    (hf : ContinuousAt f x) (h : f x ≠ 0) : ContinuousAt (fun y => g.scaledLogNorm (f y)) x :=
  (continuousAt_logNorm hf h).div_const _

theorem ne_zero_and_norm_lt_of_scaledLogNorm_lt (g : GluingData) (hr : 100 ≤ g.heightUnit) {z : ℂ} (h : g.scaledLogNorm z < -100) : z ≠ 0 ∧ ‖z‖ < 1 / 100 := by
  have hr0 : 0 < g.heightUnit := by linarith
  have h1 : logNorm z < -100 * g.heightUnit := by
    have := (div_lt_iff₀ hr0).1 h; linarith
  have hz : z ≠ 0 := by
    rintro rfl; rw [logNorm_zero] at h1; nlinarith
  refine ⟨hz, ?_⟩
  have hl : Real.log 100 ≤ 99 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 100 by norm_num); linarith
  have e : ‖z‖ = Real.exp (logNorm z) := (Real.exp_log (norm_pos_iff.2 hz)).symm
  rw [e, show (1:ℝ)/100 = Real.exp (-Real.log 100) by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num]
  exact Real.exp_lt_exp.2 (by nlinarith)

theorem lt_norm_of_lt_scaledLogNorm (g : GluingData) (hr : 100 ≤ g.heightUnit) {z : ℂ} (h : 100 < g.scaledLogNorm z) : 100 < ‖z‖ := by
  have hr0 : 0 < g.heightUnit := by linarith
  have h1 : 100 * g.heightUnit < logNorm z := by
    have := (lt_div_iff₀ hr0).1 h; linarith
  have hz : z ≠ 0 := by
    rintro rfl; rw [logNorm_zero] at h1; nlinarith
  have hl : Real.log 100 ≤ 99 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 100 by norm_num); linarith
  have e : ‖z‖ = Real.exp (logNorm z) := (Real.exp_log (norm_pos_iff.2 hz)).symm
  rw [e, show (100:ℝ) = Real.exp (Real.log 100) by rw [Real.exp_log (by norm_num)]]
  exact Real.exp_lt_exp.2 (by nlinarith)

theorem norm_lt_of_norm_transitionAtZero_lt {w : ℂ} (h0 : transitionAtZero w ≠ 0) (h1 : ‖transitionAtZero w‖ < 1 / 100) : ‖w‖ < 1 / 10 := by
  have hw : 2 - w ≠ 0 := by
    intro e; apply h0; simp [transitionAtZero, e]
  have e : 2 * w = transitionAtZero w * (2 - w) := by
    unfold transitionAtZero; field_simp
  have e2 : 2 * ‖w‖ ≤ ‖transitionAtZero w‖ * (2 + ‖w‖) := by
    have : ‖2 * w‖ = 2 * ‖w‖ := by simp
    rw [← this, e, norm_mul]
    gcongr
    simpa using norm_sub_le 2 w
  have := norm_nonneg w; have := norm_nonneg (transitionAtZero w)
  nlinarith

theorem lt_norm_of_norm_transitionAtInfinity_lt {w : ℂ} (h0 : transitionAtInfinity w ≠ 0) (h1 : ‖transitionAtInfinity w‖ < 1 / 100) : 10 < ‖w‖ := by
  have hw : 2 * w - 1 ≠ 0 := by
    intro e; apply h0; simp [transitionAtInfinity, e]
  have e : (2 : ℂ) = transitionAtInfinity w * (2 * w - 1) := by
    unfold transitionAtInfinity; field_simp
  have e2 : 2 ≤ ‖transitionAtInfinity w‖ * (2 * ‖w‖ + 1) := by
    have : 2 = ‖transitionAtInfinity w * (2 * w - 1)‖ := by rw [← e]; simp
    refine this.le.trans ?_
    rw [norm_mul]
    gcongr
    simpa using norm_sub_le (2 * w) 1
  have := norm_nonneg w; have := norm_nonneg (transitionAtInfinity w)
  nlinarith

theorem norm_sub_one_lt_of_norm_localCoordAtOne_lt {w : ℂ} (h0 : localCoordAtOne w ≠ 0) (h1 : ‖localCoordAtOne w‖ < 1 / 100) : ‖w - 1‖ < 1 / 10 := by
  have hw : w + 1 ≠ 0 := by
    intro e; apply h0; simp [localCoordAtOne, e]
  have e : 2 * (w - 1) = localCoordAtOne w * ((w - 1) + 2) := by
    unfold localCoordAtOne; field_simp; ring
  have e2 : 2 * ‖w - 1‖ ≤ ‖localCoordAtOne w‖ * (‖w - 1‖ + 2) := by
    have : ‖2 * (w - 1)‖ = 2 * ‖w - 1‖ := by simp
    rw [← this, e, norm_mul]
    gcongr
    simpa using norm_add_le (w - 1) 2
  have := norm_nonneg (w - 1); have := norm_nonneg (localCoordAtOne w)
  nlinarith

def IsNearPuncture (j : Fin 3) (w : ℂ) : Prop := ![‖w‖ < 1 / 10, 10 < ‖w‖, ‖w - 1‖ < 1 / 10] j

theorem isNearPuncture_of_neighborOffset_lt (g : GluingData) (hr : 100 ≤ g.heightUnit) (D : TubeFace) (j : Fin 3) (w : ℂ) (he : g.neighborOffset D j w < 100) :
    IsNearPuncture j w := by
  have s0 : g.scaledLogNorm (transitionAtZero w) < -100 → IsNearPuncture 0 w := fun h =>
    have := ne_zero_and_norm_lt_of_scaledLogNorm_lt g hr h; norm_lt_of_norm_transitionAtZero_lt this.1 this.2
  have si : g.scaledLogNorm (transitionAtInfinity w) < -100 → IsNearPuncture 1 w := fun h =>
    have := ne_zero_and_norm_lt_of_scaledLogNorm_lt g hr h; lt_norm_of_norm_transitionAtInfinity_lt this.1 this.2
  have sX : g.scaledLogNorm (localCoordAtOne w) < -100 → IsNearPuncture 2 w := fun h =>
    have := ne_zero_and_norm_lt_of_scaledLogNorm_lt g hr h; norm_sub_one_lt_of_norm_localCoordAtOne_lt this.1 this.2
  have sw : g.scaledLogNorm w < -100 → IsNearPuncture 0 w := fun h => by
    have := (ne_zero_and_norm_lt_of_scaledLogNorm_lt g hr h).2; show ‖w‖ < 1 / 10; linarith
  have bw : 100 < g.scaledLogNorm w → IsNearPuncture 1 w := fun h => by
    have := lt_norm_of_lt_scaledLogNorm g hr h; show 10 < ‖w‖; linarith
  cases D <;> fin_cases j <;> simp [GluingData.neighborOffset] at he <;>
    first
    | exact s0 (by linarith) | exact si (by linarith) | exact sX (by linarith)
    | exact sw (by linarith) | exact bw (by linarith)

theorem eq_of_neighborOffset_lt (g : GluingData) (hr : 100 ≤ g.heightUnit) (D : TubeFace) (i j : Fin 3) (w : ℂ)
    (hi : g.neighborOffset D i w < 100) (hj : g.neighborOffset D j w < 100) : i = j := by
  have a := isNearPuncture_of_neighborOffset_lt g hr D i w hi
  have b := isNearPuncture_of_neighborOffset_lt g hr D j w hj
  have h1 : ‖w‖ - 1 ≤ ‖w - 1‖ := by simpa using norm_sub_norm_le w 1
  have h2 : 1 - ‖w‖ ≤ ‖w - 1‖ := by
    rw [norm_sub_rev]; simpa using norm_sub_norm_le 1 w
  fin_cases i <;> fin_cases j <;> simp [IsNearPuncture] at a b ⊢ <;> linarith

end MonopoleEquations.TubeStripOpenness
