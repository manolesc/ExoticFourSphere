import MonopoleEquations.ThinTubeGluing.FundamentalCellCoordinates
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace FundamentalCellBoxIntegral

theorem volume_setOf_div_mem_Ico (s : ℝ) (hs : s ≠ 0) : volume {δ : ℝ | δ / s ∈ Ico (0 : ℝ) 1} = ENNReal.ofReal |s| := by
  rcases lt_or_gt_of_ne hs with hs | hs
  · have : {δ : ℝ | δ / s ∈ Ico (0 : ℝ) 1} = Ioc s 0 := by
      ext δ
      simp only [mem_ofPred_eq, mem_Ico, mem_Ioc, le_div_iff_of_neg hs, div_lt_iff_of_neg hs, zero_mul, one_mul]
      tauto
    rw [this, Real.volume_Ioc, abs_of_neg hs, zero_sub]
  · have : {δ : ℝ | δ / s ∈ Ico (0 : ℝ) 1} = Ico 0 s := by
      ext δ
      simp only [mem_ofPred_eq, mem_Ico, le_div_iff₀ hs, div_lt_iff₀ hs, zero_mul, one_mul]
    rw [this, Real.volume_Ico, abs_of_pos hs, sub_zero]

theorem normalizedIntegral_eq_integral_of_eq_comp_complexCoord (h : CoverCoordinateDeckProperties) (L : DeckLattice) (ρ : ℝ) (u : RealFourSpace → ℝ) (ρ₁ ρ₂ : ℝ) (hρ : ρ₂ < ρ) (w : ℂ → ℝ)
    (hw : ∀ x ∈ tube ρ, u x = w (planeComplexCoord x)) :
    L.normalizedIntegral ρ₁ ρ₂ u = ∫ z in {z : ℂ | ρ₁ ≤ ‖threeHalvesPow z‖ ∧ ‖threeHalvesPow z‖ < ρ₂}, w z * branchedCoverMetric.volumeDensity z := by
  set Z := {z : ℂ | ρ₁ ≤ ‖threeHalvesPow z‖ ∧ ‖threeHalvesPow z‖ < ρ₂} with hZ
  set A := {δ : ℝ | δ / L.screwShift ∈ Ico (0 : ℝ) 1} with hA
  set B := {μ : ℝ | μ / L.translationPeriod ∈ Ico (0 : ℝ) 1} with hB
  have hS : L.fundamentalCell ∩ {x | ρ₁ ≤ threeHalvesRadius x ∧ threeHalvesRadius x < ρ₂} = toCoords ⁻¹' (Z ×ˢ (A ×ˢ B)) := by
    ext x
    simp only [DeckLattice.fundamentalCell, toCoords, threeHalvesRadius, hZ, hA, hB, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_prod]
    tauto
  have hmS : MeasurableSet (L.fundamentalCell ∩ {x | ρ₁ ≤ threeHalvesRadius x ∧ threeHalvesRadius x < ρ₂}) :=
    (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 L).2.2.2.2.2.2.2.2.1.inter (measurableSet_threeHalvesRadius_Ico h _ _)
  have e1 : (∫ x in L.fundamentalCell ∩ {x | ρ₁ ≤ threeHalvesRadius x ∧ threeHalvesRadius x < ρ₂}, u x * branchedCoverMetric.volumeDensity (planeComplexCoord x)) =
      ∫ x in toCoords ⁻¹' (Z ×ˢ (A ×ˢ B)), (fun p : ℂ × ℝ × ℝ => w p.1 * branchedCoverMetric.volumeDensity p.1) (toCoords x) := by
    rw [← hS]
    refine setIntegral_congr_fun hmS (fun x hx => ?_)
    simp only [toCoords]
    rw [hw x (lt_trans hx.2.2 hρ)]
  have e1b := measurePreserving_toCoords.setIntegral_preimage_emb measurableEmbedding_toCoords (fun p : ℂ × ℝ × ℝ => w p.1 * branchedCoverMetric.volumeDensity p.1) (Z ×ˢ (A ×ˢ B))
  rw [e1b, Measure.volume_eq_prod, ← Measure.prod_restrict] at e1
  have e2 := integral_prod_mul (μ := volume.restrict Z) (ν := (volume : Measure (ℝ × ℝ)).restrict (A ×ˢ B))
    (fun z => w z * branchedCoverMetric.volumeDensity z) (fun _ => (1 : ℝ))
  simp only [mul_one] at e2
  rw [e2] at e1
  have e3 : (∫ _ in A ×ˢ B, (1 : ℝ)) = |L.screwShift| * L.translationPeriod := by
    rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Measure.volume_eq_prod, Measure.prod_prod,
      volume_setOf_div_mem_Ico _ L.screwShift_ne_zero, volume_setOf_div_mem_Ico _ L.translationPeriod_pos.ne', abs_of_pos L.translationPeriod_pos, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_ofReal L.translationPeriod_pos.le]
  unfold DeckLattice.normalizedIntegral
  rw [e1, e3]
  have ha : L.area = |L.screwShift| * L.translationPeriod := rfl
  have hpos : 0 < |L.screwShift| * L.translationPeriod := mul_pos (abs_pos.2 L.screwShift_ne_zero) L.translationPeriod_pos
  rw [ha]
  field_simp
  exact mul_div_cancel_left₀ _ hpos.ne'

end FundamentalCellBoxIntegral
end MonopoleEquations
