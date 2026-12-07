import MonopoleEquations.QuotientGluingModel.SectorGluingNormalizedTube
open scoped Manifold ContDiff Topology
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing
namespace SectorGluing
variable {g : GluingData}

def sectorEndNumerator : Fin 6 → ℂ → ℂ := ![fun w => 2 * (w - 1), fun w => 2 * w, fun w => 2 * w,
  fun w => 2 * (w - 1), fun w => 2 * w, fun _ => 2]
def sectorEndDenominator : Fin 6 → ℂ → ℂ := ![fun w => w + 1, fun w => 2 - w, fun w => 2 - w,
  fun w => w + 1, fun w => 2 - w, fun w => 2 * w - 1]

lemma neighborOffset_sectorEnd (i : Fin 6) (w : ℂ) : g.neighborOffset (sectorVerticalFace i) (sectorEnd i) w = g.scaledLogNorm (sectorEndNumerator i w / sectorEndDenominator i w) + 2000 / 3 := by
  fin_cases i <;> rfl

lemma continuous_sectorEndNumerator (i : Fin 6) : Continuous (sectorEndNumerator i) := by
  fin_cases i
  exacts [show Continuous (fun w : ℂ => 2 * (w - 1)) by fun_prop, show Continuous (fun w : ℂ => 2 * w) by fun_prop,
    show Continuous (fun w : ℂ => 2 * w) by fun_prop, show Continuous (fun w : ℂ => 2 * (w - 1)) by fun_prop,
    show Continuous (fun w : ℂ => 2 * w) by fun_prop, show Continuous (fun _ : ℂ => (2 : ℂ)) by fun_prop]
lemma continuous_sectorEndDenominator (i : Fin 6) : Continuous (sectorEndDenominator i) := by
  fin_cases i
  exacts [show Continuous (fun w : ℂ => w + 1) by fun_prop, show Continuous (fun w : ℂ => 2 - w) by fun_prop,
    show Continuous (fun w : ℂ => 2 - w) by fun_prop, show Continuous (fun w : ℂ => w + 1) by fun_prop,
    show Continuous (fun w : ℂ => 2 - w) by fun_prop, show Continuous (fun w : ℂ => 2 * w - 1) by fun_prop]

lemma sectorEndNumerator_ne_zero (i : Fin 6) {w : ℂ} (h0 : w ≠ 0) (h1 : w ≠ 1) : sectorEndNumerator i w ≠ 0 := by
  have h1' : w - 1 ≠ 0 := sub_ne_zero.mpr h1
  fin_cases i <;> simp [sectorEndNumerator, h0, h1']

lemma heightUnit_pos (hP : g.CutoffProfileProperties) : 0 < g.heightUnit := by
  unfold GluingData.heightUnit; have := hP.depth_ge; positivity

lemma continuousAt_scaledLogNorm {z : ℂ} (hz : z ≠ 0) : ContinuousAt g.scaledLogNorm z := by
  unfold GluingData.scaledLogNorm logNorm
  exact (continuous_norm.continuousAt.log (norm_ne_zero_iff.mpr hz)).div_const _

lemma continuousAt_scaledLogNorm_sectorEnd_div (i : Fin 6) {w : ℂ} (h : sectorEndNumerator i w / sectorEndDenominator i w ≠ 0) :
    ContinuousAt (fun w => g.scaledLogNorm (sectorEndNumerator i w / sectorEndDenominator i w)) w := by
  have hd : sectorEndDenominator i w ≠ 0 := fun h' => h (by rw [h', div_zero])
  have hq : ContinuousAt (fun w => sectorEndNumerator i w / sectorEndDenominator i w) w :=
    ((continuous_sectorEndNumerator i).continuousAt).div ((continuous_sectorEndDenominator i).continuousAt) hd
  exact ContinuousAt.comp (g := g.scaledLogNorm) (continuousAt_scaledLogNorm h) hq

lemma scaledLogNorm_div_le_of_mem_closure (hr : 0 < g.heightUnit) {n d : ℂ → ℂ} (hn : Continuous n) (hd : Continuous d) {b : ℝ}
    (hb : b < 0) {S : Set ℂ} (hS : ∀ w ∈ S, g.scaledLogNorm (n w / d w) ≤ b) {w0 : ℂ} (h0 : w0 ∈ closure S)
    (hn0 : n w0 ≠ 0) : g.scaledLogNorm (n w0 / d w0) ≤ b := by
  set c := Real.exp (b * g.heightUnit)
  have key : S ⊆ {w | ‖n w‖ ≤ c * ‖d w‖} := by
    intro w hw
    have h := hS w hw
    unfold GluingData.scaledLogNorm logNorm at h
    rw [div_le_iff₀ hr] at h
    have hz : n w / d w ≠ 0 := by
      intro hz; rw [hz, norm_zero, Real.log_zero] at h; nlinarith
    have hdw : d w ≠ 0 := fun h' => hz (by rw [h', div_zero])
    rw [Real.log_le_iff_le_exp (norm_pos_iff.mpr hz), norm_div,
      div_le_iff₀ (norm_pos_iff.mpr hdw)] at h
    exact h
  have hc : IsClosed {w | ‖n w‖ ≤ c * ‖d w‖} :=
    isClosed_le hn.norm (continuous_const.mul hd.norm)
  have hw0 : ‖n w0‖ ≤ c * ‖d w0‖ := closure_minimal key hc h0
  have hd0 : d w0 ≠ 0 := by
    intro h'; rw [h', norm_zero, mul_zero] at hw0
    exact hn0 (norm_le_zero_iff.mp hw0)
  unfold GluingData.scaledLogNorm logNorm
  rw [div_le_iff₀ hr, Real.log_le_iff_le_exp (norm_pos_iff.mpr (div_ne_zero hn0 hd0)), norm_div,
    div_le_iff₀ (norm_pos_iff.mpr hd0)]
  exact hw0

lemma continuous_norm_logCellCoords (i : Fin 6) : Continuous (fun r : ℝ × ℝ => ‖logCellCoords (sectorVerticalFace i) (sectorEnd i) r.1 r.2‖) := by
  fin_cases i <;> simp only [logCellCoords, sectorVerticalFace, sectorEnd] <;> simp <;> fun_prop

lemma le_of_norm_logCellCoords_le (i : Fin 6) {ρ e t : ℝ} (hρ : -1 < ρ) (h : ‖logCellCoords (sectorVerticalFace i) (sectorEnd i) ρ e‖ ≤ t) :
    ρ ≤ 5 / 4 * t ∧ e ≤ 2 * t + 4 := by
  fin_cases i <;> simp [logCellCoords, sectorVerticalFace, sectorEnd, Prod.norm_def, abs_le] at h <;>
    obtain ⟨⟨a1, a2⟩, b1, b2⟩ := h <;> constructor <;> linarith

end SectorGluing
end MonopoleEquations.BubbleGluing
