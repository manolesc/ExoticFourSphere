import MonopoleEquations.QuotientGluingModel.ZeroCornerEstimates
open scoped Manifold ContDiff Topology
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations
namespace ZeroCornerTubeCharts
open MonopoleEquations.BubbleGluing FourManifoldQuotient.VerticalHorizontalTubeCorners

theorem tubeShear_of_cutoffNearOne_eq_zero {k : Parameters} {x f : ℂ} (hchi : k.cutoffNearOne f = 0) : k.tubeShear x f = f := by
  simp [Parameters.tubeShear, hchi]

theorem horizontalTubeChart_ne_verticalTubeChart {k : Parameters} (hk : ZeroCornerEstimates k) {p p' : ComplexTwoSpace} (hp : p ∈ horizontalTubeDomain k) (hp' : p' ∈ verticalTubeDomain k)
    (h : horizontalTubeChart k p = verticalTubeChart k p') : False := by
  obtain ⟨-, hx, -, hd⟩ := verticalTubeChart_mem_genericLocus_and_estimates hk hp'
  rw [← h] at hx hd
  obtain ⟨-, htub, hw0, -, hw1, hn0, hn1⟩ := horizontalTubeChart_eq_of_norm_fst_horizontalTubeChart_lt hk hp hx
  rw [htub, deckInvolution_mk_two_div_eq hw0 hn1 hw1, rulingCoordinate_mk_div_eq hw0 hn0 hn1] at hd
  exact false_of_norm_two_add_div_sub_one_lt_one hn0 hn1 (by linarith [hk.cutoffRadius_lt])

theorem horizontalTubeChart_eq_deckInvolution_verticalTubeChart_iff {k : Parameters} (hk : ZeroCornerEstimates k) {p p' : ComplexTwoSpace} (hp : p ∈ horizontalTubeDomain k) (hp' : p' ∈ verticalTubeDomain k) :
    horizontalTubeChart k p = deckInvolution (verticalTubeChart k p') ↔ (p.1 = transitionAtInfinity p'.2 ∧ p.2 = p'.1) := by
  have hc := hk.cutoffRadius_pos
  have hc1 := hk.cutoffRadius_lt
  obtain ⟨hmem, hx, hG, -⟩ := verticalTubeChart_mem_genericLocus_and_estimates hk hp'
  constructor
  · intro h
    have e : (horizontalTubeChart k p).1 = (verticalTubeChart k p').1 := by rw [h]; rfl
    rw [← e] at hx
    obtain ⟨-, htub, hw0, hw2, hw1, hn0, hn1⟩ := horizontalTubeChart_eq_of_norm_fst_horizontalTubeChart_lt hk hp hx
    have h' : verticalTubeChart k p' = deckInvolution (horizontalTubeChart k p) := by rw [h, ((hk.isOrderFourSymmetry.sq_eq_deckInvolution _ hmem).2.2)]
    rw [htub, deckInvolution_mk_two_div_eq hw0 hn1 hw1] at h'
    have hF : k.tubeShear p.2 p'.2 = (2 + p.1) / (2 * p.1) := by
      have := hG; rw [h'] at this; rw [← rulingCoordinate_mk_div_eq hw0 hn0 hn1]; exact this.symm
    have hsh := hk.norm_tubeShear_sub_le p.2 p'.2 (by nlinarith)
    have hchif : k.cutoffNearOne p'.2 = 0 := by
      apply hk.basicCutoffProperties.cutoffNearOne_eq_zero k _ hc
      by_contra hlt; push Not at hlt
      apply false_of_norm_two_add_div_sub_one_lt_one hn0 hn1
      rw [← hF]
      calc _ ≤ ‖k.tubeShear p.2 p'.2 - p'.2‖ + ‖p'.2 - 1‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ < 1 := by nlinarith
    rw [tubeShear_of_cutoffNearOne_eq_zero hchif] at hF
    rw [htub] at e
    exact ⟨((transitionAtInfinity_eq_iff hn0 hn1).2 hF).symm, e⟩
  · rintro ⟨h1, h2⟩
    have hw : ‖p.2‖ < 1 / 100 := by
      rw [h2]; have : (verticalTubeChart k p').1 = p'.1 := rfl; rw [← this]; nlinarith
    obtain ⟨-, htub, hw0, hn0, hn1⟩ := horizontalTubeChart_eq_of_norm_snd_lt hk hp hw
    have hf : p'.2 = (2 + p.1) / (2 * p.1) := (transitionAtInfinity_eq_iff hn0 hn1).1 h1.symm
    have hchif : k.cutoffNearOne p'.2 = 0 := by
      apply hk.basicCutoffProperties.cutoffNearOne_eq_zero k _ hc
      by_contra hlt; push Not at hlt
      exact false_of_norm_two_add_div_sub_one_lt_one hn0 hn1 (by rw [← hf]; linarith)
    have h2n := two_add_ne_zero_of_norm_lt hn1
    have hd : deckInvolution (horizontalTubeChart k p) = verticalTubeChart k p' := by
      rw [verticalTubeChart_of_cutoffNearOne_eq_zero hchif, htub, deckInvolution_mk_two_div_eq hw0 hn1 hw]
      refine Prod.ext h2 ?_
      simp only
      rw [hf, ← h2]
      generalize p.1 = n at hn0 h2n ⊢
      field_simp
      ring
    rw [← hd, ((hk.isOrderFourSymmetry.sq_eq_deckInvolution _ (hk.horizontalTubeChart_bounds p hp).1).2.2)]

end ZeroCornerTubeCharts

namespace BubbleGluing
open ZeroCornerTubeCharts in
theorem mixedCornerOverlapsAtZero_of_estimates [Fact HorizontalTubeEstimates] [Fact VerticalTubeEqRescaledChart] [Fact IsOrderFourSymmetry] [Fact BasicCutoffProperties] [Fact VerticalShearEstimates]
    [Fact VerticalTubeLocation] : MixedCornerOverlapsAtZero := by
  filter_upwards [eventually_zeroCornerEstimates Fact.out Fact.out Fact.out Fact.out Fact.out Fact.out] with k hk
  refine ⟨?_, ?_⟩
  · intro p hp p' hp'
    show horizontalTubeChart k p = deckInvolution (verticalTubeChart k p') ↔ IsCornerZeroInfinity p p' ∨ False
    rw [or_false]
    exact horizontalTubeChart_eq_deckInvolution_verticalTubeChart_iff hk hp hp'
  · intro p hp p' hp'
    show horizontalTubeChart k p = verticalTubeChart k p' ↔ False ∨ False
    rw [or_false]
    exact ⟨fun h => horizontalTubeChart_ne_verticalTubeChart hk hp hp' h, False.elim⟩

instance instFactMixedCornerOverlapsAtZero
    [Fact HorizontalTubeEstimates] [Fact VerticalTubeEqRescaledChart] [Fact IsOrderFourSymmetry] [Fact BasicCutoffProperties] [Fact VerticalShearEstimates] [Fact VerticalTubeLocation] :
    Fact MixedCornerOverlapsAtZero := ⟨mixedCornerOverlapsAtZero_of_estimates⟩

end BubbleGluing
end MonopoleEquations
