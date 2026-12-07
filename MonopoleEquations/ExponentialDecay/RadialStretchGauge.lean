import MonopoleEquations.ExponentialDecay.SmoothStepNormalizedInterpolation
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations
namespace GaugeCutoffExtension

def radialStretch (R L : ℝ) (z : ℂ) : ℂ := (1 + L * (1 - smoothStep (R + 3/8) (R + 1/2) ‖z‖) / ‖z‖) • z

theorem contDiffAt_radialStretch (R L : ℝ) {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ (radialStretch R L) z := by
  unfold radialStretch
  exact (contDiffAt_const.add ((contDiffAt_const.mul (contDiffAt_const.sub (contDiffAt_smoothStep_norm _ _ hz))).div
    (contDiffAt_norm ℝ hz) (norm_ne_zero_iff.2 hz))).smul contDiffAt_id

theorem norm_radialStretch (R : ℝ) {L : ℝ} (hL : 0 ≤ L) {z : ℂ} (hz : z ≠ 0) :
    ‖radialStretch R L z‖ = ‖z‖ + L * (1 - smoothStep (R + 3/8) (R + 1/2) ‖z‖) := by
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  have h1 : 0 ≤ L * (1 - smoothStep (R + 3/8) (R + 1/2) ‖z‖) :=
    mul_nonneg hL (by linarith [smoothStep_le_one (R + 3/8) (R + 1/2) ‖z‖])
  have h2 : 0 ≤ L * (1 - smoothStep (R + 3/8) (R + 1/2) ‖z‖) / ‖z‖ := div_nonneg h1 hn.le
  unfold radialStretch
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
  field_simp

theorem radialStretch_neg (R L : ℝ) (z : ℂ) : radialStretch R L (-z) = -radialStretch R L z := by
  simp [radialStretch, norm_neg]

theorem radialStretch_eq_self_of_le_norm (R L : ℝ) {z : ℂ} (hz : R + 1/2 ≤ ‖z‖) : radialStretch R L z = z := by
  unfold radialStretch
  rw [smoothStep_eq_one_of_le (by linarith : R + 3/8 < R + 1/2) hz, sub_self, mul_zero, zero_div, add_zero, one_smul]

theorem isOpen_openExterior (R : ℝ) : IsOpen (openExterior R) := isOpen_lt continuous_const continuous_norm

variable [hN : Fact FactorwiseNormalizeIsSmoothRetraction] [hA : Fact FrameChangeActionProperties]

def cutoffStretchedGauge (R L : ℝ) (g : ℂ → GaugeAmbientAlgebra 2 2) (z : ℂ) : GaugeAmbientAlgebra 2 2 :=
  normalizedInterpolation (smoothStep (R + 5/16) (R + 3/8) ‖z‖) (g (radialStretch R L z))
def truncatedStretchedGauge (R L : ℝ) (g : ℂ → GaugeAmbientAlgebra 2 2) (z : ℂ) : GaugeAmbientAlgebra 2 2 := if ‖z‖ ≤ R + 1/4 then 1 else cutoffStretchedGauge R L g z

section
variable {R M : ℝ} {g : ℂ → GaugeAmbientAlgebra 2 2} (hR : 0 < R) (hg : IsSmoothUnitaryGauge (openExterior R) g) (he : IsNegationEquivariantOn (openExterior R) g)
  (hM : ∀ w : ℂ, M ≤ ‖w‖ → ‖g w - 1‖ < 1 / 2)
include hR

theorem ne_zero_of_lt_norm {z : ℂ} (hz : R + 1/4 < ‖z‖) : z ≠ 0 := by
  intro h; rw [h, norm_zero] at hz; linarith

theorem radialStretch_mem_openExterior {z : ℂ} (hz : R + 1/4 < ‖z‖) : radialStretch R |M| z ∈ openExterior R := by
  show R < ‖radialStretch R |M| z‖
  rw [norm_radialStretch R (abs_nonneg M) (ne_zero_of_lt_norm hR hz)]
  nlinarith [smoothStep_le_one (R + 3/8) (R + 1/2) ‖z‖, abs_nonneg M]

include hg hM in
theorem one_add_smoothStep_smul_mem_unitaryThickening {z : ℂ} (hz : R + 1/4 < ‖z‖) :
    1 + smoothStep (R + 5/16) (R + 3/8) ‖z‖ • (g (radialStretch R |M| z) - 1) ∈ GaugeAmbientAlgebra.unitaryThickening 2 2 1 := by
  rcases lt_or_ge ‖z‖ (R + 3/8) with h | h
  · apply one_add_smul_sub_one_mem_unitaryThickening (smoothStep_nonneg _ _ _) (smoothStep_le_one _ _ _)
    have hb : smoothStep (R + 3/8) (R + 1/2) ‖z‖ = 0 := smoothStep_eq_zero_of_le (by linarith) h.le
    have := hM (radialStretch R |M| z) (by
      rw [norm_radialStretch R (abs_nonneg M) (ne_zero_of_lt_norm hR hz), hb]
      have := le_abs_self M
      have := norm_nonneg z
      linarith)
    linarith
  · rw [smoothStep_eq_one_of_le (by linarith) h, one_smul, add_sub_cancel]
    exact mem_unitaryThickening_of_mem_unitary (hg.mem_unitary _ (radialStretch_mem_openExterior hR hz))

include hg hM in
theorem contDiffAt_cutoffStretchedGauge_of_lt_norm {z : ℂ} (hz : R + 1/4 < ‖z‖) : ContDiffAt ℝ ∞ (cutoffStretchedGauge R |M| g) z := by
  have h0 := ne_zero_of_lt_norm hR hz
  have hgp : ContDiffAt ℝ ∞ (fun z => g (radialStretch R |M| z)) z :=
    (hg.contDiffOn.contDiffAt ((isOpen_openExterior R).mem_nhds (radialStretch_mem_openExterior hR hz))).comp z (contDiffAt_radialStretch R |M| h0)
  exact (contDiffAt_factorwiseNormalize (one_add_smoothStep_smul_mem_unitaryThickening hR hg hM hz)).comp z
    (contDiffAt_const.add ((contDiffAt_smoothStep_norm _ _ h0).smul (hgp.sub contDiffAt_const)))

include hg hM in
theorem isSmoothUnitaryGauge_truncatedStretchedGauge : IsSmoothUnitaryGauge Set.univ (truncatedStretchedGauge R |M| g) := by
  refine ⟨?_, fun z _ => ?_⟩
  · refine contDiffOn_of_eq_one_or_eq_smooth (U₁ := {z | ‖z‖ < R + 5/16}) (U₂ := {z | R + 1/4 < ‖z‖}) (F := cutoffStretchedGauge R |M| g)
      (isOpen_lt continuous_norm continuous_const) (isOpen_lt continuous_const continuous_norm)
      (fun z _ => ?_) (fun z hz => ?_) (fun z hz => ?_) (fun z hz => contDiffAt_cutoffStretchedGauge_of_lt_norm hR hg hM hz)
    · rcases lt_or_ge ‖z‖ (R + 5/16) with h | h
      · exact Or.inl h
      · exact Or.inr (by show R + 1/4 < ‖z‖; linarith)
    · unfold truncatedStretchedGauge
      split_ifs
      · rfl
      · simp only [cutoffStretchedGauge]; rw [smoothStep_eq_zero_of_le (by linarith) (le_of_lt hz), normalizedInterpolation_zero]
    · have hz' : R + 1/4 < ‖z‖ := hz
      unfold truncatedStretchedGauge; rw [if_neg (by linarith)]
  · unfold truncatedStretchedGauge
    split_ifs with h
    · exact one_mem _
    · exact factorwiseNormalize_mem_unitary (one_add_smoothStep_smul_mem_unitaryThickening hR hg hM (by linarith))

include he in
theorem isNegationEquivariant_truncatedStretchedGauge : IsNegationEquivariantOn Set.univ (truncatedStretchedGauge R |M| g) := by
  intro z _
  unfold truncatedStretchedGauge
  rw [norm_neg]
  split_ifs with h
  · rw [one_mul, mul_one]
  · unfold cutoffStretchedGauge
    rw [norm_neg, radialStretch_neg]
    exact normalizedInterpolation_mul_imaginaryUnitGauge (he _ (radialStretch_mem_openExterior hR (by linarith))) _

include hg in
theorem truncatedStretchedGauge_eq_of_mem_closedExterior {z : ℂ} (hz : z ∈ closedExterior (R + 1/2)) : truncatedStretchedGauge R |M| g z = g z := by
  have hz' : R + 1/2 ≤ ‖z‖ := hz
  unfold truncatedStretchedGauge cutoffStretchedGauge
  rw [if_neg (by linarith), smoothStep_eq_one_of_le (by linarith) (by linarith), radialStretch_eq_self_of_le_norm R _ hz',
    normalizedInterpolation_one (hg.mem_unitary z (show R < ‖z‖ by linarith))]

end
end GaugeCutoffExtension
end MonopoleEquations
