import MonopoleEquations.QuasiCharts.AdaptedTubeCharts
import MonopoleEquations.NeckMetricEstimates.ChartAndCurvatureHypotheses
open scoped ContDiff Topology Real
open Set Filter Metric
noncomputable section
namespace MonopoleEquations
namespace WarpedModelCoordinates
open TubeModelGeometry

theorem warpedMetric_zero_logConformalFactor : (PlanarFieldEquations.warpedMetric 0).logConformalFactor = logConformalFactor := by
  funext z
  simp only [PlanarFieldEquations.warpedMetric, logConformalFactor, PlanarFieldEquations.coneExponent, PlanarFieldEquations.radialCutoff, radialCutoff]
  norm_num

theorem warpedMetric_zero_firstFiberWarp : (PlanarFieldEquations.warpedMetric 0).firstFiberWarp = coshReWeight := by
  funext z
  simp [PlanarFieldEquations.warpedMetric, coshReWeight, PlanarFieldEquations.radialCutoff, radialCutoff]

theorem warpedMetric_zero_secondFiberWarp : (PlanarFieldEquations.warpedMetric 0).secondFiberWarp = coshImWeight := by
  funext z
  simp [PlanarFieldEquations.warpedMetric, coshImWeight, PlanarFieldEquations.radialCutoff, radialCutoff]

theorem warpedMetric_zero_orthonormalFrame : (PlanarFieldEquations.warpedMetric 0).orthonormalFrame = scaledModelFrame 1 1 := by
  funext x
  simp only [PlanarFieldEquations.WarpedMetric.orthonormalFrame, scaledModelFrame, PlanarFieldEquations.WarpedMetric.frameScales, warpedMetric_zero_logConformalFactor, warpedMetric_zero_firstFiberWarp, warpedMetric_zero_secondFiberWarp, one_mul]
  rfl

section
variable (hZ : IsRadialChange)
include hZ

theorem modelCoordinateInv_ne_zero_and_rightInverse {w : ℂ} (hw : w ≠ 0) : modelCoordinateInv w ≠ 0 ∧ modelCoordinate (modelCoordinateInv w) = w := by
  have h : ∃ a ∈ ({0}ᶜ : Set ℂ), modelCoordinate a = w := hZ.bijOn_compl_zero.surjOn (show w ∈ ({0}ᶜ : Set ℂ) from hw)
  exact ⟨Function.invFunOn_mem h, Function.invFunOn_eq h⟩

theorem modelCoordinateInv_modelCoordinate {w : ℂ} (hw : w ≠ 0) : modelCoordinateInv (modelCoordinate w) = w := by
  have h0 : modelCoordinate w ≠ 0 := (hZ.smooth_of_ne_zero w hw).2.2.2.2.1
  have h1 := modelCoordinateInv_ne_zero_and_rightInverse hZ h0
  exact hZ.bijOn_compl_zero.injOn (show modelCoordinateInv (modelCoordinate w) ∈ ({0}ᶜ : Set ℂ) from h1.1) (show w ∈ ({0}ᶜ : Set ℂ) from hw) h1.2

theorem isSmoothNear_modelCoordinateInv {w : ℂ} (hw : w ≠ 0) : IsSmoothNear modelCoordinateInv w := by
  obtain ⟨g, hg, -⟩ := hZ.exists_smooth_inverse
  have heq : ∀ v, v ≠ 0 → modelCoordinateInv v = g v := by
    intro v hv
    obtain ⟨h1, h2, h3, -⟩ := hg v hv
    rw [← h2, modelCoordinateInv_modelCoordinate hZ h3, h2]
  filter_upwards [(hg w hw).2.2.2, isOpen_compl_singleton.mem_nhds hw] with y hy hy0
  apply hy.congr_of_eventuallyEq
  filter_upwards [isOpen_compl_singleton.mem_nhds hy0] with v hv using heq v hv

theorem modelCoordinateInv_neg {w : ℂ} (hw : w ≠ 0) : modelCoordinateInv (-w) = -modelCoordinateInv w := by
  obtain ⟨h1, h2⟩ := modelCoordinateInv_ne_zero_and_rightInverse hZ hw
  have h3 : modelCoordinate (-modelCoordinateInv w) = -w := by rw [(hZ.neg_eq _).1, h2]
  rw [← h3, modelCoordinateInv_modelCoordinate hZ (neg_ne_zero.mpr h1)]

theorem modelCoordinateInv_eq_self_of_le_norm {w : ℂ} (hw : w ≠ 0) (h : 1 / 4 ≤ ‖w‖) : modelCoordinateInv w = w := by
  conv_lhs => rw [← hZ.eq_self_of_le_norm w h]
  exact modelCoordinateInv_modelCoordinate hZ hw

theorem norm_modelCoordinateInv_lt_of_norm_lt {w : ℂ} (hw : w ≠ 0) (h : ‖w‖ < 1 / 4) : ‖modelCoordinateInv w‖ < 1 / 4 := by
  by_contra hc'
  have hc := not_lt.mp hc'
  obtain ⟨h1, h2⟩ := modelCoordinateInv_ne_zero_and_rightInverse hZ hw
  have : modelCoordinateInv w = w := by rw [← hZ.eq_self_of_le_norm _ hc]; exact h2
  rw [this] at hc
  linarith

theorem modelCoordinateInv_spec : ∀ w, w ≠ 0 → modelCoordinateInv (modelCoordinate w) = w ∧ modelCoordinate (modelCoordinateInv w) = w ∧ modelCoordinateInv w ≠ 0 ∧ IsSmoothNear modelCoordinateInv w ∧
    modelCoordinateInv (-w) = -modelCoordinateInv w ∧ (1 / 4 ≤ ‖w‖ → modelCoordinateInv w = w) ∧ (‖w‖ < 1 / 4 → ‖modelCoordinateInv w‖ < 1 / 4) := fun w hw =>
  ⟨modelCoordinateInv_modelCoordinate hZ hw, (modelCoordinateInv_ne_zero_and_rightInverse hZ hw).2, (modelCoordinateInv_ne_zero_and_rightInverse hZ hw).1, isSmoothNear_modelCoordinateInv hZ hw, modelCoordinateInv_neg hZ hw,
    modelCoordinateInv_eq_self_of_le_norm hZ hw, norm_modelCoordinateInv_lt_of_norm_lt hZ hw⟩
end

theorem exists_deckLattice_area_mesh (k : ℤ) (l ε : ℝ) (hk : k = 1 ∨ k = -1) (hl : 0 < l) (hε : 0 < ε) :
    ∃ L : DeckPeriodicTubeSolutions.DeckLattice, IsDeckLattice k l ε L ∧ L.area = 4 * π ^ 2 * l * ε / 3 ∧ L.mesh ≤ 2 * π * max l ε := by
  have hk' : |(k : ℝ)| = 1 := by rcases hk with rfl | rfl <;> simp
  have habs : |-(2 * π * k * l / 3)| = 2 * π * l / 3 := by
    rw [abs_neg, show 2 * π * (k : ℝ) * l / 3 = (k : ℝ) * (2 * π * l / 3) by ring, abs_mul, hk',
      abs_of_pos (by positivity)]
    ring
  have hsh : -(2 * π * k * l / 3) ≠ 0 := by
    intro h; rw [h, abs_zero] at habs; have : 0 < 2 * π * l / 3 := by positivity
    linarith
  refine ⟨⟨-(2 * π * k * l / 3), 2 * π * ε, hsh, by positivity⟩, ⟨rfl, rfl⟩, ?_, ?_⟩
  · simp only [DeckPeriodicTubeSolutions.DeckLattice.area]; rw [habs]; ring
  · simp only [DeckPeriodicTubeSolutions.DeckLattice.mesh]; rw [habs]
    have hp := Real.pi_pos
    apply max_le
    · nlinarith [le_max_left l ε]
    · nlinarith [le_max_right l ε]

end WarpedModelCoordinates
end MonopoleEquations
