import MonopoleEquations.ThinTubeGluing.DeformationOperatorProperties
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace FundamentalCellBoxIntegral

def toCoords (x : RealFourSpace) : ℂ × ℝ × ℝ := (planeComplexCoord x, x 1, x 3)

def coordIndexSplit : Fin 4 ≃ Fin 2 ⊕ Fin 2 where
  toFun := ![.inl 0, .inr 0, .inl 1, .inr 1]
  invFun := fun s => Sum.elim ![0, 2] ![1, 3] s
  left_inv := by decide
  right_inv := by decide

def measurableEquivCoords : RealFourSpace ≃ᵐ ℂ × ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm.trans ((MeasurableEquiv.arrowCongr' coordIndexSplit (MeasurableEquiv.refl ℝ)).trans
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2 => ℝ)).trans
      (MeasurableEquiv.prodCongr Complex.measurableEquivPi.symm MeasurableEquiv.finTwoArrow)))

theorem coe_measurableEquivCoords : (measurableEquivCoords : RealFourSpace → ℂ × ℝ × ℝ) = toCoords := by
  funext x
  simp [measurableEquivCoords, toCoords, planeComplexCoord, coordIndexSplit, MeasurableEquiv.arrowCongr', Equiv.arrowCongr', MeasurableEquiv.finTwoArrow,
    MeasurableEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi]
  simp [MeasurableEquiv.prodCongr, MeasurableEquiv.piFinTwo, piFinTwoEquiv, Equiv.prodCongr, Complex.ext_iff]

theorem measurePreserving_measurableEquivCoords : MeasurePreserving measurableEquivCoords volume volume := by
  have h1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 4)
  have h2 := volume_preserving_arrowCongr' coordIndexSplit (MeasurableEquiv.refl ℝ) (MeasurePreserving.id volume)
  have h3 := volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2 => ℝ)
  have h4 := (MeasurePreserving.symm _ Complex.volume_preserving_equiv_pi).prod (volume_preserving_finTwoArrow ℝ)
  exact h4.comp (h3.comp (h2.comp h1))

theorem measurePreserving_toCoords : MeasurePreserving toCoords volume volume := coe_measurableEquivCoords ▸ measurePreserving_measurableEquivCoords
theorem measurableEmbedding_toCoords : MeasurableEmbedding toCoords := coe_measurableEquivCoords ▸ measurableEquivCoords.measurableEmbedding

theorem volumeDensity_complexCoord_pos (h : CoverCoordinateDeckProperties) (x : RealFourSpace) : 0 < branchedCoverMetric.volumeDensity (planeComplexCoord x) := (h.2.1 x).2
theorem continuous_threeHalvesRadius (h : CoverCoordinateDeckProperties) : Continuous threeHalvesRadius := h.2.2.2.1

theorem integrableOn_mul_volumeDensity (h : CoverCoordinateDeckProperties) {u : RealFourSpace → ℝ} {ρ ρ₂ A : ℝ} {s : Set RealFourSpace} (hu : ContinuousOn u (tube ρ)) (hρ : ρ₂ < ρ)
    (hs : s ⊆ box A ρ₂) : IntegrableOn (fun x => u x * branchedCoverMetric.volumeDensity (planeComplexCoord x)) s := by
  obtain ⟨-, -, hvc, -, -, -, -, -, -, -, -, hbox, -⟩ := h
  have hsub : box A ρ₂ ⊆ tube ρ := fun x hx => lt_of_le_of_lt hx.2.2 hρ
  have hc : ContinuousOn (fun x => u x * branchedCoverMetric.volumeDensity (planeComplexCoord x)) (box A ρ₂) := (hu.mono hsub).mul hvc.continuousOn
  exact (hc.integrableOn_compact (hbox A ρ₂).1).mono_set hs

theorem fundamentalCell_inter_radius_subset_box (h : CoverCoordinateDeckProperties) (L : DeckLattice) (ρ₁ ρ₂ : ℝ) :
    L.fundamentalCell ∩ {x | ρ₁ ≤ threeHalvesRadius x ∧ threeHalvesRadius x < ρ₂} ⊆ box L.mesh ρ₂ := by
  intro x hx
  have hb := ((h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 L).2.2.2.2.2.2.2.2.2 x hx.1)
  exact ⟨hb.1, hb.2, hx.2.2.le⟩

theorem measurableSet_threeHalvesRadius_Ico (h : CoverCoordinateDeckProperties) (ρ₁ ρ₂ : ℝ) : MeasurableSet {x : RealFourSpace | ρ₁ ≤ threeHalvesRadius x ∧ threeHalvesRadius x < ρ₂} :=
  (measurableSet_le measurable_const (continuous_threeHalvesRadius h).measurable).inter
    (measurableSet_lt (continuous_threeHalvesRadius h).measurable measurable_const)

theorem measurableSet_threeHalvesRadius_Icc (h : CoverCoordinateDeckProperties) (ρ₁ ρ₂ : ℝ) : MeasurableSet {x : RealFourSpace | ρ₁ ≤ threeHalvesRadius x ∧ threeHalvesRadius x ≤ ρ₂} :=
  (measurableSet_le measurable_const (continuous_threeHalvesRadius h).measurable).inter
    (measurableSet_le (continuous_threeHalvesRadius h).measurable measurable_const)

theorem volume_threeHalvesRadius_level_eq_zero (h : CoverCoordinateDeckProperties) (c : ℝ) : volume {x : RealFourSpace | threeHalvesRadius x = c} = 0 := by
  have hsub : {x : RealFourSpace | threeHalvesRadius x = c} ⊆ toCoords ⁻¹' (sphere (0 : ℂ) (c ^ ((3 / 2 : ℝ)⁻¹)) ×ˢ univ) := by
    intro x hx
    simp only [mem_preimage, mem_prod, mem_univ, and_true, toCoords, mem_sphere_zero_iff_norm]
    have e := (h.2.2.2.2.2.1 x).1
    rw [← hx, e, Real.rpow_rpow_inv (norm_nonneg _) (by norm_num)]
  refine measure_mono_null hsub ?_
  rw [measurePreserving_toCoords.measure_preimage_emb measurableEmbedding_toCoords, Measure.volume_eq_prod, Measure.prod_prod,
    Measure.addHaar_sphere, zero_mul]

theorem mul_volumeDensity_nonneg (h : CoverCoordinateDeckProperties) {u : RealFourSpace → ℝ} {ρ : ℝ} (hu0 : ∀ x ∈ tube ρ, 0 ≤ u x) {x : RealFourSpace} (hx : x ∈ tube ρ) :
    0 ≤ u x * branchedCoverMetric.volumeDensity (planeComplexCoord x) := mul_nonneg (hu0 x hx) (volumeDensity_complexCoord_pos h x).le

theorem setIntegral_inter_closedShell_eq_Ico (h : CoverCoordinateDeckProperties) (s : Set RealFourSpace) (g : RealFourSpace → ℝ) (ρ₁ ρ₂ : ℝ) :
    (∫ x in s ∩ {x | ρ₁ ≤ threeHalvesRadius x ∧ threeHalvesRadius x ≤ ρ₂}, g x) = ∫ x in s ∩ {x | ρ₁ ≤ threeHalvesRadius x ∧ threeHalvesRadius x < ρ₂}, g x := by
  apply setIntegral_congr_set
  refine (ae_eq_set).2 ⟨measure_mono_null ?_ (volume_threeHalvesRadius_level_eq_zero h ρ₂), measure_mono_null ?_ (volume_threeHalvesRadius_level_eq_zero h ρ₂)⟩
  · intro x hx
    simp only [Set.mem_diff, mem_inter_iff, mem_ofPred_eq, not_and, not_lt] at hx ⊢
    exact le_antisymm hx.1.2.2 (hx.2 hx.1.1 hx.1.2.1)
  · intro x hx
    simp only [Set.mem_diff, mem_inter_iff, mem_ofPred_eq, not_and, not_le] at hx
    exact absurd hx.1.2.2.le (not_le.2 (hx.2 hx.1.1 hx.1.2.1))

end FundamentalCellBoxIntegral
end MonopoleEquations
