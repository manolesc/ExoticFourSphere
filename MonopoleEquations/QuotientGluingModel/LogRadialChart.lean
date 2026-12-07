import MonopoleEquations.QuotientGluingModel.FiniteHomologyLogPolar

open scoped Topology
open Set Filter

noncomputable section
namespace MonopoleEquations
namespace RadialRegionHomology
open FourManifoldQuotient

structure LinearFractionalCoordChange where
  numLinear : ℂ
  numConst : ℂ
  denLinear : ℂ
  denConst : ℂ
  logScale : ℝ
  logShift : ℝ

namespace LinearFractionalCoordChange
variable (m : LinearFractionalCoordChange)

def map (w : ℂ) : ℂ := (m.numLinear * w + m.numConst) / (m.denLinear * w + m.denConst)
def invMap (z : ℂ) : ℂ := (m.denConst * z - m.numConst) / (m.numLinear - m.denLinear * z)

structure IsLogRadialChart (pt : ℂ) (er : ℂ → ℝ) : Prop where
  logScale_pos : 0 < m.logScale
  ninety_le_logShift : 90 ≤ m.logShift
  radial_eq : ∀ w, er w = m.logScale * logNorm (m.map w) + m.logShift
  det_ne_zero : m.numLinear * m.denConst - m.numConst * m.denLinear ≠ 0
  eq_zero_or_eq_of_num_eq_zero : ∀ w, m.numLinear * w + m.numConst = 0 → w = 0 ∨ w = pt
  inv_denoms_ne_zero_of_mem_punctured_ball : ∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 → m.numLinear - m.denLinear * z ≠ 0 ∧ m.denConst * z - m.numConst ≠ 0 ∧
    m.denConst * z - m.numConst - pt * (m.numLinear - m.denLinear * z) ≠ 0

variable {m}

theorem map_invMap (hd : m.numLinear * m.denConst - m.numConst * m.denLinear ≠ 0) {z : ℂ} (h : m.numLinear - m.denLinear * z ≠ 0) : m.map (m.invMap z) = z := by
  unfold map invMap
  have h1 : m.numLinear * ((m.denConst * z - m.numConst) / (m.numLinear - m.denLinear * z)) + m.numConst =
      (m.numLinear * m.denConst - m.numConst * m.denLinear) * z / (m.numLinear - m.denLinear * z) := by
    rw [← mul_div_assoc, eq_div_iff h, add_mul, div_mul_cancel₀ _ h]; ring
  have h2 : m.denLinear * ((m.denConst * z - m.numConst) / (m.numLinear - m.denLinear * z)) + m.denConst =
      (m.numLinear * m.denConst - m.numConst * m.denLinear) / (m.numLinear - m.denLinear * z) := by field_simp; ring
  rw [h1, h2]; field_simp

theorem invMap_map (hd : m.numLinear * m.denConst - m.numConst * m.denLinear ≠ 0) {w : ℂ} (h : m.denLinear * w + m.denConst ≠ 0) : m.invMap (m.map w) = w := by
  unfold map invMap
  have h1 : m.denConst * ((m.numLinear * w + m.numConst) / (m.denLinear * w + m.denConst)) - m.numConst =
      (m.numLinear * m.denConst - m.numConst * m.denLinear) * w / (m.denLinear * w + m.denConst) := by
    rw [← mul_div_assoc, eq_div_iff h, sub_mul, div_mul_cancel₀ _ h]; ring
  have h2 : m.numLinear - m.denLinear * ((m.numLinear * w + m.numConst) / (m.denLinear * w + m.denConst)) =
      (m.numLinear * m.denConst - m.numConst * m.denLinear) / (m.denLinear * w + m.denConst) := by field_simp; ring
  rw [h1, h2]; field_simp

theorem continuousAt_map {w : ℂ} (h : m.denLinear * w + m.denConst ≠ 0) : ContinuousAt m.map w := by
  unfold map
  exact ((continuous_const.mul continuous_id).add continuous_const).continuousAt.div
    ((continuous_const.mul continuous_id).add continuous_const).continuousAt h

theorem denominator_ne_zero_of_map_ne_zero {w : ℂ} (h : m.map w ≠ 0) : m.denLinear * w + m.denConst ≠ 0 := by
  intro h0; apply h; simp [map, h0]

variable {pt : ℂ} {er : ℂ → ℝ}

theorem IsLogRadialChart.radial_eq_fun (hm : m.IsLogRadialChart pt er) : er = fun w => m.logScale * logNorm (m.map w) + m.logShift := funext hm.radial_eq

theorem IsLogRadialChart.continuousAt_radial (hm : m.IsLogRadialChart pt er) {w : ℂ} (h : m.map w ≠ 0) : ContinuousAt er w := by
  rw [hm.radial_eq_fun]
  exact (continuous_const.continuousAt.mul ((continuousAt_logNorm h).comp (continuousAt_map (denominator_ne_zero_of_map_ne_zero h)))).add
    continuousAt_const

theorem IsLogRadialChart.map_ne_zero_of_radial_lt (hm : m.IsLogRadialChart pt er) {w : ℂ} (h : er w < 90) : m.map w ≠ 0 := by
  intro h0
  rw [hm.radial_eq, h0, logNorm_zero, mul_zero, zero_add] at h
  linarith [hm.ninety_le_logShift]

theorem IsLogRadialChart.invMap_ne_zero_and_ne_puncture (hm : m.IsLogRadialChart pt er) {z : ℂ} (hz : z ≠ 0) (h1 : ‖z‖ < 1) :
    m.invMap z ≠ 0 ∧ m.invMap z ≠ pt := by
  obtain ⟨a1, a2, a3⟩ := hm.inv_denoms_ne_zero_of_mem_punctured_ball z hz h1
  refine ⟨div_ne_zero a2 a1, fun h => a3 ?_⟩
  unfold invMap at h
  rw [div_eq_iff a1] at h
  rw [h]; ring

theorem IsLogRadialChart.eventually_le_radial_near_pole (hm : m.IsLogRadialChart pt er) {w : ℂ} (hw : w ≠ 0 ∧ w ≠ pt) (hp : m.denLinear * w + m.denConst = 0) :
    ∀ᶠ v in 𝓝 w, 90 ≤ er v := by
  have hn : m.numLinear * w + m.numConst ≠ 0 := fun h => by
    rcases hm.eq_zero_or_eq_of_num_eq_zero w h with h' | h'
    · exact hw.1 h'
    · exact hw.2 h'
  have hc : 0 < ‖m.numLinear * w + m.numConst‖ / 2 := by positivity
  have t1 : Tendsto (fun v => ‖m.numLinear * v + m.numConst‖) (𝓝 w) (𝓝 ‖m.numLinear * w + m.numConst‖) :=
    (((continuous_const.mul continuous_id).add continuous_const).norm).tendsto w
  have t2 : Tendsto (fun v => ‖m.denLinear * v + m.denConst‖) (𝓝 w) (𝓝 ‖m.denLinear * w + m.denConst‖) :=
    (((continuous_const.mul continuous_id).add continuous_const).norm).tendsto w
  rw [hp, norm_zero] at t2
  have e1 := t1.eventually (lt_mem_nhds (show ‖m.numLinear * w + m.numConst‖ / 2 < ‖m.numLinear * w + m.numConst‖ by linarith))
  have e2 := t2.eventually (gt_mem_nhds hc)
  filter_upwards [e1, e2] with v h1 h2
  rw [hm.radial_eq]
  have : 0 ≤ logNorm (m.map v) := by
    unfold logNorm map
    by_cases h0 : m.denLinear * v + m.denConst = 0
    · simp [h0]
    · apply Real.log_nonneg
      rw [norm_div, le_div_iff₀ (norm_pos_iff.2 h0)]
      linarith
  nlinarith [hm.logScale_pos, hm.ninety_le_logShift]

theorem IsLogRadialChart.continuousOn_min_radial (hm : m.IsLogRadialChart pt er) :
    ContinuousOn (fun w => min (er w) 90) {w | w ≠ 0 ∧ w ≠ pt} := by
  intro w hw
  apply ContinuousAt.continuousWithinAt
  by_cases hp : m.denLinear * w + m.denConst = 0
  · have e := hm.eventually_le_radial_near_pole hw hp
    refine (continuousAt_const (y := (90 : ℝ))).congr ?_
    filter_upwards [e] with v hv
    exact (min_eq_right hv).symm
  · have hf : m.map w ≠ 0 := by
      unfold map
      refine div_ne_zero (fun h => ?_) hp
      rcases hm.eq_zero_or_eq_of_num_eq_zero w h with h' | h'
      · exact hw.1 h'
      · exact hw.2 h'
    exact (hm.continuousAt_radial hf).min continuousAt_const

end LinearFractionalCoordChange
end RadialRegionHomology
end MonopoleEquations
