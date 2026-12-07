import MonopoleEquations.ExponentialDecay.GluedGauge
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace GaugeGluing
open PlanarFieldEquations

lemma weightedGauge_gluedGauge [Fact CylinderChartProperties] (y : Fin 4 → ℝ) {R : ℝ} (hR : 2 ≤ R) {k gi go : ℂ → GaugeAmbientAlgebra 2 2} {ρ : ℝ}
    (hρ : 0 < ρ) (hgi : IsSmoothUnitaryGauge (puncturedPlane ∩ ball 0 (R + 3)) gi) (hgie : IsNegationEquivariantOn (puncturedPlane ∩ ball 0 (R + 3)) gi)
    (hgit : ∀ j, ∃ C', ScaledDerivBoundNearOrigin (1 / 10) j C' fun z => gi z - 1)
    (hgo : IsSmoothUnitaryGauge (openExterior R) go) (hgoe : IsNegationEquivariantOn (openExterior R) go)
    (hgof : ∀ j, ∃ C', ExpWeightedDerivL2BoundOutsideBall (R + 1) 0 j C' fun z => go z - 1)
    (hk : IsSmoothUnitaryGauge (ball 0 (R + 3 / 2)) k) (hke : IsNegationEquivariantOn (ball 0 (R + 3 / 2)) k)
    (hk1 : ∀ z : ℂ, ‖z‖ ≤ ρ → k z = 1)
    (hkg : ∀ z ∈ closedExterior (R + 1) ∩ ball 0 (R + 3 / 2), k z = go z * star (gi z)) :
    WeightedGauge y (gluedGauge R k gi go) := by
  have hR0 : (0 : ℝ) ≤ R := by linarith
  have hG := isSmoothUnitaryGauge_gluedGauge hR0 hgi hgo hk hkg
  have hsm := hG.contDiffOn
  have hsub : ContDiffOn ℝ ∞ (fun z => gluedGauge R k gi go z - 1) puncturedPlane := hsm.sub contDiffOn_const
  have htip1 : ∀ j, ∃ C, ScaledDerivBoundNearOrigin (1 / 10) j C (fun z => gluedGauge R k gi go z - 1) := by
    refine scaledDerivBoundNearOrigin_of_eqOn_ball hsub (min ρ (R + 3 / 2)) (lt_min hρ (by linarith)) (fun z hz => ?_) hgit
    rw [gluedGauge_of_norm_lt (lt_of_lt_of_le hz (min_le_right _ _)),
      hk1 z (le_of_lt (lt_of_lt_of_le hz (min_le_left _ _))), one_mul]
  have hnab := scaledDerivBoundNearOrigin_scaledCovariantDeriv y _ hsm htip1
  have h0 := scaledDerivBoundNearOrigin_zero_of_sub_const (by norm_num : (0 : ℝ) ≤ 1 / 10) hsm 1 htip1
  refine ⟨⟨hsm, gluedGauge_mul_imaginaryUnitGauge hR0 hgie hgoe hke, fun j => ?_, fun j => ?_⟩, hG.mem_unitary⟩
  · obtain ⟨C1, h1⟩ := hnab j
    obtain ⟨C2, h2⟩ := h0 j
    exact ⟨max C1 C2, scaledDerivBoundNearOrigin_mono h1 le_rfl (le_max_left _ _), scaledDerivBoundNearOrigin_mono h2 le_rfl (le_max_right _ _)⟩
  · obtain ⟨C', hC'⟩ := hgof j
    obtain ⟨B, -, hB⟩ := exists_upper_bound_on_annulus (continuousOn_iteratedFDerivNorm hsub j) (1 / 2) (R + 1) (by norm_num)
    exact ⟨_, weightedL2BoundAwayFromOrigin_of_eq_outside_ball hsub (by linarith) le_rfl hB
      (fun z hz => by rw [gluedGauge_of_lt_norm hR0 hgi hkg hz]) hC'⟩

end GaugeGluing
end MonopoleEquations
