import MonopoleEquations.ExponentialDecay.RadialStretchGauge
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations
namespace GaugeCutoffExtension

variable [hN : Fact FactorwiseNormalizeIsSmoothRetraction] [hA : Fact FrameChangeActionProperties]

def cutoffScaledGauge (ρ : ℝ) (g : ℂ → GaugeAmbientAlgebra 2 2) (z : ℂ) : GaugeAmbientAlgebra 2 2 := normalizedInterpolation (1 - smoothStep ρ (3 * ρ / 2) ‖z‖) (g z)
def cutoffGaugeExtension (ρ : ℝ) (g : ℂ → GaugeAmbientAlgebra 2 2) (z : ℂ) : GaugeAmbientAlgebra 2 2 := if ‖z‖ < 2 * ρ then cutoffScaledGauge ρ g z else 1

theorem mem_puncturedPlane {z : ℂ} : z ∈ puncturedPlane ↔ z ≠ 0 := Set.mem_compl_singleton_iff

section
variable {R ρ : ℝ} {g : ℂ → GaugeAmbientAlgebra 2 2} (hρ : 0 < ρ) (hρR : 2 * ρ < R) (hg : IsSmoothUnitaryGauge (puncturedPlane ∩ ball 0 R) g)
  (he : IsNegationEquivariantOn (puncturedPlane ∩ ball 0 R) g) (hδ : ∀ z : ℂ, z ≠ 0 → ‖z‖ < 2 * ρ → ‖g z - 1‖ < 1 / 2)
include hρ hρR

theorem mem_puncturedPlane_inter_ball {z : ℂ} (hz : z ≠ 0) (h : ‖z‖ < 2 * ρ) : z ∈ puncturedPlane ∩ ball 0 R :=
  ⟨mem_puncturedPlane.2 hz, mem_ball_zero_iff.2 (by linarith)⟩

include hg hδ in
theorem contDiffAt_cutoffScaledGauge {z : ℂ} (hz : z ≠ 0) (h : ‖z‖ < 2 * ρ) : ContDiffAt ℝ ∞ (cutoffScaledGauge ρ g) z := by
  have hO : IsOpen (puncturedPlane ∩ ball (0 : ℂ) R) := isOpen_compl_singleton.inter isOpen_ball
  have hgz : ContDiffAt ℝ ∞ g z := hg.contDiffOn.contDiffAt (hO.mem_nhds (mem_puncturedPlane_inter_ball hρ hρR hz h))
  have harg : 1 + (1 - smoothStep ρ (3 * ρ / 2) ‖z‖) • (g z - 1) ∈ GaugeAmbientAlgebra.unitaryThickening 2 2 1 :=
    one_add_smul_sub_one_mem_unitaryThickening (by linarith [smoothStep_le_one ρ (3 * ρ / 2) ‖z‖]) (by linarith [smoothStep_nonneg ρ (3 * ρ / 2) ‖z‖])
      (by linarith [hδ z hz h])
  exact (contDiffAt_factorwiseNormalize harg).comp z
    (contDiffAt_const.add ((contDiffAt_const.sub (contDiffAt_smoothStep_norm _ _ hz)).smul (hgz.sub contDiffAt_const)))

include hg hδ in
theorem cutoffGaugeExtension_isSmoothUnitaryGauge : IsSmoothUnitaryGauge puncturedPlane (cutoffGaugeExtension ρ g) := by
  refine ⟨?_, fun z hz => ?_⟩
  · refine contDiffOn_of_eq_one_or_eq_smooth (U₁ := {z | 3 * ρ / 2 < ‖z‖}) (U₂ := puncturedPlane ∩ ball 0 (2 * ρ)) (F := cutoffScaledGauge ρ g)
      (isOpen_lt continuous_const continuous_norm) (isOpen_compl_singleton.inter isOpen_ball)
      (fun z hz => ?_) (fun z hz => ?_) (fun z hz => ?_) (fun z hz => ?_)
    · rcases lt_or_ge ‖z‖ (2 * ρ) with h | h
      · exact Or.inr ⟨hz, mem_ball_zero_iff.2 h⟩
      · exact Or.inl (by show 3 * ρ / 2 < ‖z‖; linarith)
    · have hz' : 3 * ρ / 2 < ‖z‖ := hz
      unfold cutoffGaugeExtension
      split_ifs
      · simp only [cutoffScaledGauge]; rw [smoothStep_eq_one_of_le (by linarith) hz'.le, sub_self, normalizedInterpolation_zero]
      · rfl
    · unfold cutoffGaugeExtension; rw [if_pos (mem_ball_zero_iff.1 hz.2)]
    · exact contDiffAt_cutoffScaledGauge hρ hρR hg hδ (mem_puncturedPlane.1 hz.1) (mem_ball_zero_iff.1 hz.2)
  · have hz0 := mem_puncturedPlane.1 hz
    unfold cutoffGaugeExtension
    split_ifs with h
    · exact factorwiseNormalize_mem_unitary (one_add_smul_sub_one_mem_unitaryThickening (by linarith [smoothStep_le_one ρ (3 * ρ / 2) ‖z‖])
        (by linarith [smoothStep_nonneg ρ (3 * ρ / 2) ‖z‖]) (by linarith [hδ z hz0 h]))
    · exact one_mem _

include he in
theorem cutoffGaugeExtension_isNegationEquivariant : IsNegationEquivariantOn puncturedPlane (cutoffGaugeExtension ρ g) := by
  intro z hz
  unfold cutoffGaugeExtension
  rw [norm_neg]
  split_ifs with h
  · unfold cutoffScaledGauge
    rw [norm_neg]
    exact normalizedInterpolation_mul_imaginaryUnitGauge (he z (mem_puncturedPlane_inter_ball hρ hρR (mem_puncturedPlane.1 hz) h)) _
  · rw [one_mul, mul_one]

include hg in
theorem cutoffGaugeExtension_eq_of_norm_le {z : ℂ} (hz : z ∈ puncturedPlane) (h : ‖z‖ ≤ ρ) : cutoffGaugeExtension ρ g z = g z := by
  unfold cutoffGaugeExtension cutoffScaledGauge
  rw [if_pos (by linarith), smoothStep_eq_zero_of_le (by linarith) h, sub_zero,
    normalizedInterpolation_one (hg.mem_unitary z (mem_puncturedPlane_inter_ball hρ hρR (mem_puncturedPlane.1 hz) (by linarith)))]

theorem cutoffGaugeExtension_eq_one_of_mem_closedExterior {z : ℂ} (hz : z ∈ closedExterior (2 * ρ)) : cutoffGaugeExtension ρ g z = 1 := by
  have hz' : 2 * ρ ≤ ‖z‖ := hz
  unfold cutoffGaugeExtension
  rw [if_neg (by linarith)]

end

theorem exists_gauge_eq_one_near_origin_of_tendsto_cocompact : ∀ (R : ℝ) (g : ℂ → GaugeAmbientAlgebra 2 2), 0 < R → IsSmoothUnitaryGauge (openExterior R) g → IsNegationEquivariantOn (openExterior R) g →
    Tendsto g (cocompact ℂ) (𝓝 1) →
    ∃ G, IsSmoothUnitaryGauge Set.univ G ∧ IsNegationEquivariantOn Set.univ G ∧ (∀ z ∈ closedExterior (R + 1 / 2), G z = g z) ∧
      ∀ z : ℂ, ‖z‖ ≤ R + 1 / 4 → G z = 1 := by
  intro R g hR hg he ht
  obtain ⟨M, hM⟩ := exists_norm_sub_one_lt_of_tendsto_cocompact ht
  refine ⟨truncatedStretchedGauge R |M| g, isSmoothUnitaryGauge_truncatedStretchedGauge hR hg hM, isNegationEquivariant_truncatedStretchedGauge hR he, fun z hz => truncatedStretchedGauge_eq_of_mem_closedExterior hR hg hz, fun z hz => ?_⟩
  unfold truncatedStretchedGauge; rw [if_pos hz]

theorem exists_gauge_eq_one_far_of_tendsto_punctured : ∀ (R : ℝ) (g : ℂ → GaugeAmbientAlgebra 2 2), 0 < R → IsSmoothUnitaryGauge (puncturedPlane ∩ ball 0 R) g →
    IsNegationEquivariantOn (puncturedPlane ∩ ball 0 R) g → Tendsto g (𝓝[≠] 0) (𝓝 1) → ∃ ρ > 0, ∃ G, 2 * ρ < R ∧ IsSmoothUnitaryGauge puncturedPlane G ∧
      IsNegationEquivariantOn puncturedPlane G ∧ (∀ z ∈ puncturedPlane, ‖z‖ ≤ ρ → G z = g z) ∧ ∀ z ∈ closedExterior (2 * ρ), G z = 1 := by
  intro R g hR hg he ht
  obtain ⟨δ, hδ, hδg⟩ := Metric.tendsto_nhdsWithin_nhds.1 ht (1 / 2) (by norm_num)
  set ρ := min δ R / 3 with hρdef
  have hρ : 0 < ρ := by positivity
  have h1 : min δ R ≤ δ := min_le_left _ _
  have h2 : min δ R ≤ R := min_le_right _ _
  have hρR : 2 * ρ < R := by rw [hρdef]; linarith
  have hδ' : ∀ z : ℂ, z ≠ 0 → ‖z‖ < 2 * ρ → ‖g z - 1‖ < 1 / 2 := fun z hz h => by
    have := hδg (Set.mem_compl_singleton_iff.2 hz) (by rw [dist_zero_right]; rw [hρdef] at h; linarith)
    rwa [dist_eq_norm] at this
  exact ⟨ρ, hρ, cutoffGaugeExtension ρ g, hρR, cutoffGaugeExtension_isSmoothUnitaryGauge hρ hρR hg hδ', cutoffGaugeExtension_isNegationEquivariant hρ hρR he, fun z hz h => cutoffGaugeExtension_eq_of_norm_le hρ hρR hg hz h,
    fun z hz => cutoffGaugeExtension_eq_one_of_mem_closedExterior hρ hρR hz⟩

end GaugeCutoffExtension

theorem gaugeExtensionByCutoff_holds [Fact FactorwiseNormalizeIsSmoothRetraction] [Fact FrameChangeActionProperties] : GaugeExtensionByCutoff :=
  ⟨GaugeCutoffExtension.exists_gauge_eq_one_near_origin_of_tendsto_cocompact, GaugeCutoffExtension.exists_gauge_eq_one_far_of_tendsto_punctured⟩

instance instFactGaugeExtensionByCutoff [Fact FactorwiseNormalizeIsSmoothRetraction] [Fact FrameChangeActionProperties] : Fact GaugeExtensionByCutoff :=
  ⟨gaugeExtensionByCutoff_holds⟩

end MonopoleEquations
