import MonopoleEquations.NeckMetricEstimates.ChartFibreMultiplicity
import MonopoleEquations.NeckMetricEstimates.StripCoordinateSmoothness
open scoped ContDiff Topology Real RealInnerProductSpace ENNReal ComplexConjugate
open Set Metric Filter MeasureTheory FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing

theorem chartMultiplicityBounds : ChartMultiplicityBounds := by
  intro κ A CB hCB
  have hε : 0 < min 1 (Real.exp (-CB) / 10 ^ 6) := by positivity
  filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hε), self_mem_nhdsWithin] with r hr1 hr0
  have hr0' : 0 < r := hr0
  have hr1' : r ≤ 1 := hr1.le.trans (min_le_left _ _)
  have hrC : r * Real.exp CB ≤ 1 / 10 ^ 6 := by
    have := hr1.le.trans (min_le_right _ _)
    calc r * Real.exp CB ≤ Real.exp (-CB) / 10 ^ 6 * Real.exp CB :=
          mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
      _ = 1 / 10 ^ 6 := by rw [div_mul_eq_mul_div, ← Real.exp_add]; simp
  refine ⟨fun I => ?_, fun I D hD hd x hx j k hs => ?_⟩
  · obtain ⟨⟨hnum, -, -, hrr⟩, hch, -, -, hctr, -⟩ := I.2
    have hL : 0 < I.1.bubblingData.gluing.depth := by
      have h5 := hnum.2.2.2.2
      by_contra hL
      rw [Real.sqrt_eq_zero'.2 (not_lt.1 hL)] at h5
      linarith
    have ha : 0 < I.1.centerHeight := lt_of_lt_of_le (mul_pos two_pos (Real.rpow_pos_of_pos hL _)) hctr.1
    exact ChartMultiplicity.exists_multiplicityLe_chartMap I.1 (by rw [hrr]; exact hr0') (by rw [hrr]; exact hr1') ha hch.card_lattice_preimage_le
  · obtain ⟨⟨-, -, -, hrr⟩, hch, hmem, -⟩ := I.2
    exact ChartMultiplicity.stripCoord_comp_chartMap_isSmoothNear_and_fderiv_le I.1 CB (by rw [hrr]; exact hr0') (by rw [hrr]; exact hr1')
      (by rw [hrr]; exact hrC) hch hmem D hD hd x hx j k hs

instance instFactChartMultiplicityBound : Fact ChartMultiplicityBounds := ⟨chartMultiplicityBounds⟩

end MonopoleEquations.BubbleGluing
