import MonopoleEquations.QuotientGluingModel.TubeAtlas
import FourManifoldQuotient.TubeShearCutoffs.VerticalHorizontalTubeCorners
import FourManifoldQuotient.TubeShearCutoffs.VerticalTubeLocation
open scoped Manifold ContDiff Topology
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations
namespace ZeroCornerTubeCharts
open MonopoleEquations.BubbleGluing

structure ZeroCornerEstimates (k : Parameters) : Prop where
  cutoffRadius_pos : 0 < k.cutoffRadius
  cutoffRadius_lt : k.cutoffRadius < 1 / 100
  tubeRadius_lt : tubeRadius k < 1 / 100 * k.cutoffRadius ^ 4
  horizontalTubeChart_bounds : ∀ p ∈ horizontalTubeDomain k, horizontalTubeChart k p ∈ genericLocus ∧ horizontalZCoord k p ≠ 0 ∧ ‖horizontalZCoord k p‖ < 1 / 100 * k.cutoffRadius ^ 2 ∧
    ‖p.1 * horizontalCoefficient k p.2‖ < 1 / 100 ∧ ‖horizontalZCoord k p - 2 * p.2 * p.1‖ ≤ 1 / 100 * ‖p.2 * p.1‖ ∧
    1 < ‖secondFibration (horizontalTubeChart k p)‖
  verticalTube_bounds : ∀ p ∈ TubeFace.chartDomain .vertical, k.verticalTube p ∈ genericLocus ∧ ‖(k.verticalTube p).1‖ < 1 / 100 * k.cutoffRadius ^ 2 ∧
    rulingCoordinate (k.verticalTube p) = k.tubeShear (k.verticalTube p).1 p.2 ∧ ‖rulingCoordinate (deckInvolution (k.verticalTube p)) - 1‖ < 1 / 100 * k.cutoffRadius
  norm_tubeShear_sub_le : ∀ x f, ‖x‖ < k.cutoffRadius ^ 2 → ‖k.tubeShear x f - f‖ ≤ 2 * ‖x‖
  verticalTubeEqRescaledChart : VerticalTubeEqRescaledChart
  basicCutoffProperties : BasicCutoffProperties
  isOrderFourSymmetry : IsOrderFourSymmetry

theorem eventually_zeroCornerEstimates (hB : BasicCutoffProperties) (hsv : VerticalShearEstimates) (hlv : VerticalTubeLocation) (hlh : HorizontalTubeEstimates) (hv : VerticalTubeEqRescaledChart)
    (hs : IsOrderFourSymmetry) : ∀ᶠ k in smallRadiusThenLargeLength, ZeroCornerEstimates k := by
  filter_upwards [hB.eventually_isSmall (1 / 100) (by norm_num), hlv (1 / 100) (by norm_num),
    hlh (1 / 100) (by norm_num), hsv] with k h1 h2 h3 h4
  exact ⟨h1.1, h1.2.1, h1.2.2.2, h3, h2, fun x f hx => (h4.2 x f hx).1, hv, hB, hs⟩

theorem verticalTubeChart_mem_genericLocus_and_estimates {k : Parameters} (hk : ZeroCornerEstimates k) {p : ComplexTwoSpace} (hp : p ∈ verticalTubeDomain k) :
    verticalTubeChart k p ∈ genericLocus ∧ ‖(verticalTubeChart k p).1‖ < 1 / 100 * k.cutoffRadius ^ 2 ∧ rulingCoordinate (verticalTubeChart k p) = k.tubeShear (verticalTubeChart k p).1 p.2 ∧
    ‖rulingCoordinate (deckInvolution (verticalTubeChart k p)) - 1‖ < 1 / 100 * k.cutoffRadius := by
  have h1 : p.2 ≠ 1 := hp.2.2.2
  obtain ⟨e, hd⟩ := hk.verticalTubeEqRescaledChart k hk.cutoffRadius_pos (by linarith [hk.cutoffRadius_lt]) p h1
  rw [e]
  exact hk.verticalTube_bounds _ (hd.1 hp)

theorem norm_fst_lt_of_mem_horizontalTubeDomain {k : Parameters} (hk : ZeroCornerEstimates k) {p : ComplexTwoSpace} (hp : p ∈ horizontalTubeDomain k) : ‖p.1‖ < 1 / 100 := by
  have hc := hk.cutoffRadius_pos
  have hc1 := hk.cutoffRadius_lt
  have hc4 : k.cutoffRadius ^ 4 < 1 := pow_lt_one₀ hc.le (by linarith) (by norm_num)
  have h1 : ‖p.1‖ ≤ ‖p.1‖ * max 1 ‖p.2‖ := le_mul_of_one_le_right (norm_nonneg _) (le_max_left _ _)
  have h2 := hp.2.1
  have h3 := hk.tubeRadius_lt
  nlinarith

theorem horizontalTubeChart_eq_of_norm_snd_lt {k : Parameters} (hk : ZeroCornerEstimates k) {p : ComplexTwoSpace} (hp : p ∈ horizontalTubeDomain k) (hw : ‖p.2‖ < 1 / 100) :
    k.cutoffNearOne p.2 = 0 ∧ horizontalTubeChart k p = (p.2, 2 / (2 - 4 * p.2 * p.1 / (2 - p.1))) ∧ p.2 ≠ 0 ∧
      p.1 ≠ 0 ∧ ‖p.1‖ < 1 / 100 := by
  have hc := hk.cutoffRadius_pos
  have hc1 := hk.cutoffRadius_lt
  have hw0 : p.2 ≠ 0 := hp.2.2.1
  have hchi : k.cutoffNearOne p.2 = 0 := by
    apply hk.basicCutoffProperties.cutoffNearOne_eq_zero k _ hc
    have := norm_sub_norm_le (1 : ℂ) p.2
    rw [norm_sub_rev, norm_one] at this
    linarith
  have hp0 : cutoffOneSub p.2 = 1 := hk.basicCutoffProperties.cutoffOneSub_eq_one_of_norm_le _ hw0 (by linarith)
  refine ⟨hchi, ?_, hw0, hp.1, norm_fst_lt_of_mem_horizontalTubeDomain hk hp⟩
  simp [horizontalTubeChart, horizontalZCoord, horizontalCoefficient, hchi, hp0]

theorem horizontalTubeChart_eq_of_norm_fst_horizontalTubeChart_lt {k : Parameters} (hk : ZeroCornerEstimates k) {p : ComplexTwoSpace} (hp : p ∈ horizontalTubeDomain k)
    (hx : ‖(horizontalTubeChart k p).1‖ < 1 / 100 * k.cutoffRadius ^ 2) :
    k.cutoffNearOne p.2 = 0 ∧ horizontalTubeChart k p = (p.2, 2 / (2 - 4 * p.2 * p.1 / (2 - p.1))) ∧ p.2 ≠ 0 ∧
      ‖p.2‖ < 1 / 50 * k.cutoffRadius ^ 2 ∧ ‖p.2‖ < 1 / 100 ∧ p.1 ≠ 0 ∧ ‖p.1‖ < 1 / 100 := by
  have hc := hk.cutoffRadius_pos
  have hc1 := hk.cutoffRadius_lt
  obtain ⟨-, -, hz, -⟩ := hk.horizontalTubeChart_bounds p hp
  obtain ⟨h0, h1⟩ := hk.basicCutoffProperties.smoothCutoff_mem_unitInterval (normSq (p.2 - 1) / k.cutoffRadius ^ 2)
  have hcz : ‖(k.cutoffNearOne p.2 : ℂ) * horizontalZCoord k p / 2‖ ≤ ‖horizontalZCoord k p‖ / 2 := by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have a0 : 0 ≤ k.cutoffNearOne p.2 := h0
    have a1 : k.cutoffNearOne p.2 ≤ 1 := h1
    rw [abs_of_nonneg a0]
    norm_num
    nlinarith [norm_nonneg (horizontalZCoord k p)]
  have hfst : (horizontalTubeChart k p).1 = p.2 * (1 - (k.cutoffNearOne p.2 : ℂ) * horizontalZCoord k p / 2) := rfl
  have hlow : 1 / 2 ≤ ‖1 - (k.cutoffNearOne p.2 : ℂ) * horizontalZCoord k p / 2‖ := by
    have := norm_sub_norm_le (1 : ℂ) ((k.cutoffNearOne p.2 : ℂ) * horizontalZCoord k p / 2)
    rw [norm_one] at this
    nlinarith
  have hw2 : ‖p.2‖ ≤ 2 * ‖(horizontalTubeChart k p).1‖ := by
    rw [hfst, norm_mul]
    nlinarith [norm_nonneg p.2]
  have hw3 : ‖p.2‖ < 1 / 50 * k.cutoffRadius ^ 2 := by linarith
  have hw4 : ‖p.2‖ < 1 / 100 := by nlinarith
  obtain ⟨a, b, c, d, e⟩ := horizontalTubeChart_eq_of_norm_snd_lt hk hp hw4
  exact ⟨a, b, c, hw3, hw4, d, e⟩

theorem verticalTubeChart_of_cutoffNearOne_eq_zero {k : Parameters} {p : ComplexTwoSpace} (hchi : k.cutoffNearOne p.2 = 0) :
    verticalTubeChart k p = (p.1, (p.2 - 1) / (p.1 * p.2)) := by
  simp only [verticalTubeChart, hchi, Complex.ofReal_zero, zero_mul, sub_zero, add_zero]
  congr 1
  rw [show -2 * (2 * (1 - p.2)) = 4 * (p.2 - 1) by ring,
    show p.1 * (4 * p.2) = 4 * (p.1 * p.2) by ring]
  exact mul_div_mul_left _ _ (by norm_num)

end ZeroCornerTubeCharts
end MonopoleEquations
