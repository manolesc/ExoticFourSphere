import MonopoleEquations.QuotientGluingModel.HorizontalMidRegionCoords
open scoped ComplexConjugate Real Topology
open Set Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.HorizontalMidRegion
open MonopoleEquations.BubbleGluing

theorem bounds_of_isAdmissible {g : GluingData} (hg : g.IsAdmissible) :
    0 < g.params.cutoffRadius ∧ g.params.cutoffRadius < 1 / 1000 ∧ 0 < g.expNegDepth ∧ g.expNegDepth ≤ 1 / 1000 ∧ 100 ≤ g.heightUnit := by
  obtain ⟨hc0, hc1, -, hE⟩ := hg.1.isSmall
  have hL : tubeRadialLength = 100 := rfl
  have hc4 : 1 / 1000 * g.params.cutoffRadius ^ 4 < 1 := by
    have : g.params.cutoffRadius ^ 4 ≤ 1 := pow_le_one₀ hc0.le (by linarith)
    linarith
  have hT : 100 < g.params.neckLength := by
    have h := (hE.trans hc4)
    rw [← Real.exp_zero, Real.exp_lt_exp, hL] at h; linarith
  have hLL : 100000 < g.depth := by linarith [hg.2]
  have hq : g.expNegDepth ≤ 1 / 1000 := by
    have h1 := Real.add_one_le_exp g.depth
    have h2 : g.expNegDepth * Real.exp g.depth = 1 := by
      simp only [GluingData.expNegDepth]; rw [← Real.exp_add]; simp
    have h3 : 0 < g.expNegDepth := Real.exp_pos _
    nlinarith
  refine ⟨hc0, hc1, Real.exp_pos _, hq, ?_⟩
  simp only [GluingData.heightUnit]; linarith

theorem norm_bounds_of_mem_midAnnularRegion {x : ℂ} (hx : x ∈ midAnnularRegion) :
    x ≠ 0 ∧ x ≠ 1 ∧ 1 / 4 ≤ ‖x‖ ∧ ‖x‖ ≤ 4 ∧ 1 / 2 ≤ ‖x - 1‖ ∧ 1 / 2 ≤ ‖x + 1‖ := by
  simp only [midAnnularRegion, mem_setOf_eq] at hx
  obtain ⟨h1, h2, h3, h4⟩ := hx
  refine ⟨?_, ?_, h1, h2, h3, h4⟩
  · rintro rfl; simp at h1; norm_num at h1
  · rintro rfl; simp at h3; norm_num at h3

theorem norm_conj_sub_one (x : ℂ) : ‖conj x - 1‖ = ‖x - 1‖ := by
  rw [← Complex.norm_conj (x - 1), map_sub, map_one]

variable [Fact BasicCutoffProperties]

theorem cutoffNearOne_eq_zero_of_mem_midAnnularRegion {g : GluingData} (hg : g.IsAdmissible) {x : ℂ} (hx : x ∈ midAnnularRegion) :
    g.params.cutoffNearOne x = 0 ∧ g.params.cutoffNearOne (conj x) = 0 := by
  obtain ⟨hc0, hc1, -⟩ := bounds_of_isAdmissible hg
  obtain ⟨-, -, -, -, h3, -⟩ := norm_bounds_of_mem_midAnnularRegion hx
  have B := (Fact.out : BasicCutoffProperties)
  exact ⟨B.cutoffNearOne_eq_zero g.params x hc0 (by linarith),
    B.cutoffNearOne_eq_zero g.params _ hc0 (by rw [norm_conj_sub_one]; linarith)⟩

theorem horizontalTubeChart_of_cutoffNearOne_eq_zero (k : Parameters) (ν w : ℂ) (h : k.cutoffNearOne w = 0) :
    horizontalTubeChart k (ν, w) = (w, 2 / (2 - horizontalZCoord k (ν, w))) := by
  simp [horizontalTubeChart, h]

variable {g : GluingData}

theorem tubeZCoord_div_eq {x : ℂ} (ϑ : Circle) (hx : x ≠ 0) :
    tubeZCoord g (x, ϑ) / ϑ = ((4 * g.expNegDepth * ‖x‖ : ℝ) : ℂ) / (2 - normalizedTubeCoord x ϑ * g.expNegDepth * horizontalCoefficient g.params x) := by
  have hϑ : (ϑ : ℂ) ≠ 0 := Circle.coe_ne_zero ϑ
  have key : 4 * x * ((ϑ : ℂ) * conj (unitVector x) * g.expNegDepth) / ϑ = ((4 * g.expNegDepth * ‖x‖ : ℝ) : ℂ) := by
    rw [show 4 * x * ((ϑ : ℂ) * conj (unitVector x) * g.expNegDepth) = ϑ * (4 * g.expNegDepth * (x * conj (unitVector x))) by ring,
      mul_conj_unitVector hx, mul_div_cancel_left₀ _ hϑ]
    push_cast; ring
  simp only [tubeZCoord, horizontalZCoord, normalizedTubeCoord]
  rw [div_right_comm, key]

theorem reflectedTubeZCoord_mul_div_eq {x : ℂ} (ϑ : Circle) (hx : x ≠ 0) :
    reflectedTubeZCoord g (x, ϑ) * x / ϑ = -((4 * g.expNegDepth * ‖x‖ : ℝ) : ℂ) / (2 - -normalizedTubeCoord x ϑ * g.expNegDepth * horizontalCoefficient g.params (conj x)) := by
  have hϑ : (ϑ : ℂ) ≠ 0 := Circle.coe_ne_zero ϑ
  have hcx : conj x ≠ 0 := (map_ne_zero _).2 hx
  have hN := inv_conj_eq_self_of_norm_eq_one (norm_normalizedTubeCoord hx ϑ)
  simp only [reflectedTubeZCoord, horizontalZCoord, hN]
  have key : 4 * conj x * (-normalizedTubeCoord x ϑ * g.expNegDepth) / conj x * x / ϑ = -((4 * g.expNegDepth * ‖x‖ : ℝ) : ℂ) := by
    rw [show 4 * conj x * (-normalizedTubeCoord x ϑ * g.expNegDepth) / conj x * x / ϑ =
      -(4 * g.expNegDepth * (x * conj (unitVector x))) * (ϑ / ϑ) * (conj x / conj x) by simp only [normalizedTubeCoord]; ring,
      div_self hϑ, div_self hcx, mul_conj_unitVector hx]
    push_cast; ring
  rw [← key]; ring

theorem norm_tubeZCoord_lt_and_re_pos (hg : g.IsAdmissible) {x : ℂ} (hx : x ∈ midAnnularRegion) (ϑ : Circle) :
    ‖tubeZCoord g (x, ϑ)‖ < 1 / 4 ∧ 0 < (tubeZCoord g (x, ϑ) / ϑ).re := by
  obtain ⟨-, -, hq0, hq, -⟩ := bounds_of_isAdmissible hg
  obtain ⟨hx0, -, hx1, hx4, -⟩ := norm_bounds_of_mem_midAnnularRegion hx
  have hν : ‖normalizedTubeCoord x ϑ * (g.expNegDepth : ℂ)‖ ≤ g.expNegDepth := by
    rw [norm_mul, norm_normalizedTubeCoord hx0, Complex.norm_real, Real.norm_of_nonneg hq0.le, one_mul]
  refine ⟨?_, ?_⟩
  · have := norm_horizontalZCoord_le g.params hν hq hx4
    simp only [tubeZCoord]; linarith
  · rw [tubeZCoord_div_eq ϑ hx0]
    refine re_ofReal_div_two_sub_pos (by have := norm_pos_iff.2 hx0; positivity) ?_
    have := norm_mul_horizontalCoefficient_le g.params hν hq hx4
    linarith

theorem norm_reflectedTubeZCoord_lt_and_re_neg (hg : g.IsAdmissible) {x : ℂ} (hx : x ∈ midAnnularRegion) (ϑ : Circle) :
    ‖reflectedTubeZCoord g (x, ϑ)‖ < 1 / 4 ∧ (reflectedTubeZCoord g (x, ϑ) * x / ϑ).re < 0 := by
  obtain ⟨-, -, hq0, hq, -⟩ := bounds_of_isAdmissible hg
  obtain ⟨hx0, -, hx1, hx4, -⟩ := norm_bounds_of_mem_midAnnularRegion hx
  have hN := inv_conj_eq_self_of_norm_eq_one (norm_normalizedTubeCoord hx0 ϑ)
  have hν : ‖-normalizedTubeCoord x ϑ * (g.expNegDepth : ℂ)‖ ≤ g.expNegDepth := by
    rw [norm_mul, norm_neg, norm_normalizedTubeCoord hx0, Complex.norm_real, Real.norm_of_nonneg hq0.le, one_mul]
  have hx4' : ‖conj x‖ ≤ 4 := by rwa [Complex.norm_conj]
  refine ⟨?_, ?_⟩
  · have h := norm_horizontalZCoord_le g.params hν hq hx4'
    simp only [reflectedTubeZCoord, hN]
    rw [norm_div, Complex.norm_conj, div_lt_iff₀ (by linarith)]
    nlinarith
  · rw [reflectedTubeZCoord_mul_div_eq ϑ hx0, neg_div, neg_re, neg_lt_zero]
    refine re_ofReal_div_two_sub_pos (by have := norm_pos_iff.2 hx0; positivity) ?_
    have := norm_mul_horizontalCoefficient_le g.params hν hq hx4'
    linarith

end MonopoleEquations.HorizontalMidRegion
