import FourManifoldQuotient.TubeShearCutoffs.TubeShearDisplacementBounds

open scoped Manifold ContDiff Topology
open Set Metric Complex

noncomputable section
namespace FourManifoldQuotient

open TubeShear in
theorem verticalShearEstimates_holds [Fact BasicCutoffProperties] [Fact ContractiveShearHasSmoothInverse] : VerticalShearEstimates := by
  have hB : BasicCutoffProperties := Fact.out
  have hS : ContractiveShearHasSmoothInverse := Fact.out
  obtain ⟨C, hC0, hC⟩ := hB.exists_abs_cutoffNearOne_sub_le
  have ha : (0 : ℝ) < 1 / (100 * (C + 1)) := by positivity
  filter_upwards [hB.eventually_isSmall _ ha] with k hk
  obtain ⟨hc, hca, -, -⟩ := hk
  have hC1 : 0 < 100 * (C + 1) := by positivity
  have hcC : k.cutoffRadius * (100 * (C + 1)) < 1 := by
    rwa [lt_div_iff₀ hC1] at hca
  have hc1 : k.cutoffRadius < 1 / 100 := by nlinarith
  have hCc : C * k.cutoffRadius < 1 / 100 := by nlinarith
  have hCk := hC k hc
  refine ⟨?_, fun x f hx => ⟨?_, four_sub_cutoffShearTerm_ne_zero k hB hc hc1 hx f, fun hf => four_mul_add_cutoffShearTerm_ne_zero k hB hc hc1 hx hf⟩⟩
  · have hsm : ∀ z w : ℂ, ‖z‖ < k.cutoffRadius ^ 2 → ContDiffAt ℝ ∞ (fun p : ComplexTwoSpace => k.tubeShear p.1 p.2) (z, w) :=
      fun z w hz => contDiffAt_tubeShear k hB (z, w) (four_sub_cutoffShearTerm_ne_zero k hB hc hc1 hz w)
    obtain ⟨g, hg⟩ := hS k.tubeShear (k.cutoffRadius ^ 2) hsm
      (fun z hz w w' => norm_tubeShear_sub_sub_le k hB hc hc1 hC0 hCk hCc hz w w')
    exact ⟨g, fun z w hz => ⟨(hg z w hz).1, (hg z w hz).2.1, (hg z w hz).2.2, hsm z w hz⟩⟩
  · have h := norm_tubeShear_sub_self_le k hB hc hc1 hx f
    have ht := cutoffNearOne_nonneg_and_le_one k hB f
    have : k.cutoffNearOne f * ‖x‖ ≤ ‖x‖ := mul_le_of_le_one_left (norm_nonneg x) ht.2
    nlinarith

instance instFactVerticalShearEstimates [Fact BasicCutoffProperties] [Fact ContractiveShearHasSmoothInverse] : Fact VerticalShearEstimates :=
  ⟨verticalShearEstimates_holds⟩

end FourManifoldQuotient
