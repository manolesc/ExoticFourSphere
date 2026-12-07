import MonopoleEquations.QuotientGluingModel.HorizontalTubeSmoothness

open scoped Manifold ContDiff Topology
open Set Metric Complex Filter FourManifoldQuotient

noncomputable section
namespace MonopoleEquations
namespace HorizontalTubeChart
open MonopoleEquations.BubbleGluing

variable {k : Parameters} {g : ComplexTwoSpace → ℂ}

def truncatedTubeDefiningFunction (k : Parameters) (g : ComplexTwoSpace → ℂ) (m : ℝ) (v : ComplexTwoSpace) : ℝ :=
  2 * ‖zCoordOfSnd v‖ * max 1 ‖wCoordOfShearInverse g v‖ - m * ‖shearDenominator k (wCoordOfShearInverse g v) (zCoordOfSnd v)‖

lemma snd_ne_zero_and_norm_zCoordOfSnd_lt (c : ℝ) (hc : 0 < c) (hc1 : c < 1) (u : ComplexTwoSpace) (hs : ‖u.2 - 1‖ ≤ c ^ 2 / 8) :
    u.2 ≠ 0 ∧ ‖zCoordOfSnd u‖ < c ^ 2 := by
  have hc2 : c ^ 2 < 1 := by nlinarith
  have hs1 : 1 / 2 ≤ ‖u.2‖ := by
    have := norm_sub_norm_le (1 : ℂ) (1 - u.2)
    rw [norm_sub_rev (1 : ℂ) u.2] at this
    simp only [norm_one, sub_sub_cancel] at this
    linarith
  have hs0 : u.2 ≠ 0 := by intro h; rw [h, norm_zero] at hs1; norm_num at hs1
  refine ⟨hs0, ?_⟩
  have e : zCoordOfSnd u = 2 * (u.2 - 1) / u.2 := by
    simp only [zCoordOfSnd]; field_simp
  rw [e, norm_div, norm_mul, Complex.norm_ofNat, div_lt_iff₀ (by linarith)]
  nlinarith [norm_nonneg (u.2 - 1)]

lemma wCoordOfShearInverse_ne_zero_and_ne_one (hB : BasicCutoffProperties) (hc : 0 < k.cutoffRadius) (hc8 : k.cutoffRadius < 1 / 8)
    (hg : k.IsShearInverse (fun z w => w * (1 - k.cutoffNearOne w * z / 2)) g) (u : ComplexTwoSpace) (hu : u ∈ genericLocus)
    (hs : ‖u.2 - 1‖ ≤ k.cutoffRadius ^ 2 / 8) : wCoordOfShearInverse g u ≠ 0 ∧ wCoordOfShearInverse g u ≠ 1 := by
  obtain ⟨hs0, hz⟩ := snd_ne_zero_and_norm_zCoordOfSnd_lt k.cutoffRadius hc (by linarith) u hs
  have hx : g (zCoordOfSnd u, u.1) * (1 - k.cutoffNearOne (g (zCoordOfSnd u, u.1)) * zCoordOfSnd u / 2) = u.1 := (hg (zCoordOfSnd u) u.1 hz).2.1
  constructor
  · intro h0
    apply hu.1
    rw [← hx, show g (zCoordOfSnd u, u.1) = 0 from h0]
    ring
  · intro h1
    have h1' : g (zCoordOfSnd u, u.1) = 1 := h1
    have hchi : k.cutoffNearOne 1 = 1 := hB.cutoffNearOne_eq_one k 1 hc (by simp; linarith)
    apply hu.2.2.1
    rw [← hx, h1', hchi, zCoordOfSnd]
    push_cast
    field_simp
    ring

lemma norm_sub_one_le_and_truncatedTubeDefiningFunction_nonpos (G : HorizontalShearHypotheses k g) (hz8 : ∀ p ∈ horizontalTubeDomain k, ‖horizontalZCoord k p‖ < 1 / 8 * k.cutoffRadius ^ 2) (m : ℝ) (p : ComplexTwoSpace)
    (hp : p ∈ horizontalTubeDomain k) (hpm : relativeNormalSize k .horizontal p ≤ m) :
    ‖(horizontalTubeChart k p).2 - 1‖ ≤ k.cutoffRadius ^ 2 / 8 ∧ truncatedTubeDefiningFunction k g m (horizontalTubeChart k p) ≤ 0 := by
  have hz := hz8 p hp
  have hc2 : k.cutoffRadius ^ 2 < 1 := by nlinarith [G.cutoffRadius_pos, G.cutoffRadius_lt_quarter]
  have h2z : 1 ≤ ‖2 - horizontalZCoord k p‖ := by
    have := norm_sub_norm_le (2 : ℂ) (horizontalZCoord k p)
    rw [Complex.norm_ofNat] at this
    linarith
  have h2 := two_sub_horizontalZCoord_ne_zero G hp
  constructor
  · show ‖2 / (2 - horizontalZCoord k p) - 1‖ ≤ _
    have e : 2 / (2 - horizontalZCoord k p) - 1 = horizontalZCoord k p / (2 - horizontalZCoord k p) := by field_simp; ring
    rw [e, norm_div, div_le_iff₀ (by linarith)]
    nlinarith [norm_nonneg (horizontalZCoord k p)]
  · have hrel : ‖p.1‖ * max 1 ‖p.2‖ ≤ m := hpm
    unfold truncatedTubeDefiningFunction
    rw [zCoordOfSnd_horizontalTubeChart G hp, wCoordOfShearInverse_horizontalTubeChart G hp, shearDenominator_horizontalZCoord G hp, norm_div, norm_mul, Complex.norm_ofNat]
    have hn : 0 < ‖p.1‖ := norm_pos_iff.2 hp.1
    have hzn : 0 ≤ ‖horizontalZCoord k p‖ := norm_nonneg _
    have e : ‖p.1‖ * max 1 ‖p.2‖ * (2 * ‖horizontalZCoord k p‖ / ‖p.1‖) = 2 * ‖horizontalZCoord k p‖ * max 1 ‖p.2‖ := by
      field_simp
    have := mul_le_mul_of_nonneg_right hrel (by positivity : 0 ≤ 2 * ‖horizontalZCoord k p‖ / ‖p.1‖)
    linarith

lemma mem_image_horizontalTubeChart_of_definingFunction_nonpos (hB : BasicCutoffProperties) (hc : 0 < k.cutoffRadius) (hc8 : k.cutoffRadius < 1 / 8)
    (hg : k.IsShearInverse (fun z w => w * (1 - k.cutoffNearOne w * z / 2)) g) (m : ℝ) (hm : m < tubeRadius k) (u : ComplexTwoSpace)
    (hu : u ∈ genericLocus) (hs : ‖u.2 - 1‖ ≤ k.cutoffRadius ^ 2 / 8) (hF : truncatedTubeDefiningFunction k g m u ≤ 0) :
    u ∈ horizontalTubeChart k '' {p | p ∈ horizontalTubeDomain k ∧ relativeNormalSize k .horizontal p ≤ m} := by
  obtain ⟨hs0, hz⟩ := snd_ne_zero_and_norm_zCoordOfSnd_lt k.cutoffRadius hc (by linarith) u hs
  obtain ⟨hw0, hw1⟩ := wCoordOfShearInverse_ne_zero_and_ne_one hB hc hc8 hg u hu hs
  unfold truncatedTubeDefiningFunction at hF
  set z := zCoordOfSnd u with hzd
  set w := wCoordOfShearInverse g u with hwd
  have hz0 : z ≠ 0 := by
    intro h
    apply hu.2.1
    rw [hzd, zCoordOfSnd] at h
    have h' : 2 / u.2 = 2 := by linear_combination -h
    rw [div_eq_iff hs0] at h'
    linear_combination -h' / 2
  have hM : 1 ≤ max 1 ‖w‖ := le_max_left _ _
  have hzp : 0 < ‖z‖ := norm_pos_iff.2 hz0
  set D := shearDenominator k w z with hDd
  have hD : D ≠ 0 := by
    intro h
    rw [h, norm_zero, mul_zero, sub_zero] at hF
    nlinarith
  have hDp : 0 < ‖D‖ := norm_pos_iff.2 hD
  set ν : ℂ := 2 * z / D with hνd
  have hν0 : ν ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero hz0) hD
  have hrel : ‖ν‖ * max 1 ‖w‖ ≤ m := by
    rw [hνd, norm_div, norm_mul, Complex.norm_ofNat, div_mul_eq_mul_div, div_le_iff₀ hDp]
    linarith
  have hp : ((ν, w) : ComplexTwoSpace) ∈ horizontalTubeDomain k := ⟨hν0, lt_of_le_of_lt hrel hm, hw0, hw1⟩
  have e : 2 - ν * horizontalCoefficient k w = 8 * w / D := by
    rw [eq_div_iff hD, hνd]
    field_simp
    rw [hDd, shearDenominator]
    ring
  have hzH : horizontalZCoord k (ν, w) = z := by
    show 4 * w * ν / (2 - ν * horizontalCoefficient k w) = z
    rw [e, hνd]
    field_simp
    ring
  refine ⟨(ν, w), ⟨hp, hrel⟩, ?_⟩
  rw [horizontalTubeChart_eq, hzH]
  refine Prod.ext ?_ ?_
  · exact (hg z u.1 hz).2.1
  · show 2 / (2 - z) = u.2
    rw [hzd, zCoordOfSnd, sub_sub_cancel]
    field_simp

lemma continuousAt_truncatedTubeDefiningFunction (G : HorizontalShearHypotheses k g) (m : ℝ) (u : ComplexTwoSpace) (hs0 : u.2 ≠ 0)
    (hz : ‖zCoordOfSnd u‖ < k.cutoffRadius ^ 2) (hw0 : wCoordOfShearInverse g u ≠ 0) : ContinuousAt (truncatedTubeDefiningFunction k g m) u := by
  have h1 : ContinuousAt (fun v : ComplexTwoSpace => zCoordOfSnd v) u := (contDiffAt_zCoordOfSnd hs0).continuousAt
  have h3 : ContinuousAt (fun v : ComplexTwoSpace => wCoordOfShearInverse g v) u :=
    ContinuousAt.comp (f := fun v : ComplexTwoSpace => (zCoordOfSnd v, v.1)) (G.isShearInverse (zCoordOfSnd u) u.1 hz).2.2.1.continuousAt
      (h1.prodMk continuousAt_fst)
  have hBc : ContinuousAt (fun v : ComplexTwoSpace => horizontalCoefficient k (wCoordOfShearInverse g v)) u :=
    ContinuousAt.comp (f := fun v : ComplexTwoSpace => wCoordOfShearInverse g v) (G.contDiffAt_horizontalCoefficient _ hw0).continuousAt h3
  unfold truncatedTubeDefiningFunction
  exact ((continuousAt_const.mul h1.norm).mul (continuousAt_const.max h3.norm)).sub
    (continuousAt_const.mul ((continuousAt_const.mul h3).add (h1.mul hBc)).norm)

end HorizontalTubeChart

namespace BubbleGluing
open HorizontalTubeChart

theorem horizontalTubeIsChart [Fact HorizontalTubeEstimates] [Fact HorizontalShearInvertible] : HorizontalTubeIsChart := by
  have hB : BasicCutoffProperties := Fact.out
  have hLH : HorizontalTubeEstimates := Fact.out
  have hSH : HorizontalShearInvertible := Fact.out
  filter_upwards [hB.eventually_isSmall (1 / 8) (by norm_num), hSH, hLH (1 / 8) (by norm_num)] with k hs hsh hl
  obtain ⟨g, hg⟩ := hsh
  have G : HorizontalShearHypotheses k g :=
    { cutoffRadius_pos := hs.1
      cutoffRadius_lt_quarter := by linarith [hs.2.1]
      isShearInverse := hg
      norm_lt_on_horizontalTubeDomain := fun p hp => ⟨by have := (hl p hp).2.2.1; nlinarith [hs.1], by
        have := (hl p hp).2.2.2.1; linarith⟩
      contDiffAt_horizontalCoefficient := fun w hw => contDiffAt_horizontalCoefficient hB k hw }
  exact ⟨isOpen_horizontalTubeDomain k, fun p hp => (hl p hp).1, injOn_horizontalTubeChart G, fun p hp => isSmoothLocalDiffeomorphAt_horizontalTubeChart Fact.out G hp⟩

instance instFactHorizontalTubeIsChart [Fact HorizontalTubeEstimates] [Fact HorizontalShearInvertible] : Fact HorizontalTubeIsChart := ⟨horizontalTubeIsChart⟩

theorem smallHorizontalTubesClosed [Fact HorizontalTubeEstimates] [Fact HorizontalShearInvertible] : SmallHorizontalTubesClosed := by
  have hB : BasicCutoffProperties := Fact.out
  have hLH : HorizontalTubeEstimates := Fact.out
  have hSH : HorizontalShearInvertible := Fact.out
  filter_upwards [hB.eventually_isSmall (1 / 8) (by norm_num), hSH, hLH (1 / 8) (by norm_num)] with k hs hsh hl
    m hm u hu hnot
  obtain ⟨g, hg⟩ := hsh
  have hc := hs.1
  have hc8 := hs.2.1
  have G : HorizontalShearHypotheses k g :=
    { cutoffRadius_pos := hs.1
      cutoffRadius_lt_quarter := by linarith [hs.2.1]
      isShearInverse := hg
      norm_lt_on_horizontalTubeDomain := fun p hp => ⟨by have := (hl p hp).2.2.1; nlinarith [hs.1], by
        have := (hl p hp).2.2.2.1; linarith⟩
      contDiffAt_horizontalCoefficient := fun w hw => contDiffAt_horizontalCoefficient hB k hw }
  have hz8 : ∀ p ∈ horizontalTubeDomain k, ‖horizontalZCoord k p‖ < 1 / 8 * k.cutoffRadius ^ 2 := fun p hp => (hl p hp).2.2.1
  by_cases hsu : ‖u.2 - 1‖ ≤ k.cutoffRadius ^ 2 / 8
  · obtain ⟨hs0, hz⟩ := snd_ne_zero_and_norm_zCoordOfSnd_lt k.cutoffRadius hc (by linarith) u hsu
    obtain ⟨hw0, -⟩ := wCoordOfShearInverse_ne_zero_and_ne_one hB hc hc8 hg u hu hsu
    have hpos : 0 < truncatedTubeDefiningFunction k g m u := by
      by_contra h
      exact hnot (mem_image_horizontalTubeChart_of_definingFunction_nonpos hB hc hc8 hg m hm u hu hsu (not_lt.1 h))
    filter_upwards [(continuousAt_truncatedTubeDefiningFunction G m u hs0 hz hw0).eventually (lt_mem_nhds hpos)] with v hv
    rintro ⟨p, ⟨hp, hpm⟩, rfl⟩
    have := (norm_sub_one_le_and_truncatedTubeDefiningFunction_nonpos G hz8 m p hp hpm).2
    linarith
  · have hs' : k.cutoffRadius ^ 2 / 8 < ‖u.2 - 1‖ := not_le.1 hsu
    have hct : Continuous (fun v : ComplexTwoSpace => ‖v.2 - 1‖) :=
      (continuous_snd.sub continuous_const).norm
    filter_upwards [hct.continuousAt.eventually (lt_mem_nhds hs')] with v hv
    rintro ⟨p, ⟨hp, hpm⟩, rfl⟩
    have := (norm_sub_one_le_and_truncatedTubeDefiningFunction_nonpos G hz8 m p hp hpm).1
    linarith

instance instFactSmallHorizontalTubesClosed [Fact HorizontalTubeEstimates] [Fact HorizontalShearInvertible] : Fact SmallHorizontalTubesClosed :=
  ⟨smallHorizontalTubesClosed⟩

end BubbleGluing
end MonopoleEquations
