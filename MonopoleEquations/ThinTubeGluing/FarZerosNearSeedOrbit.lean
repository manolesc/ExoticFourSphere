import MonopoleEquations.ThinTubeGluing.CutoffEnergyIntegral
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions CutoffEnergyDensity

theorem farZerosNearSeedOrbit_of_properties [Fact FarZoneBoundedGeometryCharts] [Fact SmallEnergyNearBasePoint] [Fact NormalizedIntegralProperties] [Fact DeformationOperatorDeckEquivariance] [Fact OrthonormalFrameIsTubeBackground] [Fact RightHandSideProperties]
    [Fact DeformationOperatorCalculus] [Fact CoverCoordinateDeckProperties] : FarZerosNearSeedOrbit := by
  intro K δ hδ
  obtain ⟨K', hK'⟩ := (Fact.out : FarZoneBoundedGeometryCharts) K
  obtain ⟨η, hη, hE⟩ := (Fact.out : SmallEnergyNearBasePoint) K' δ hδ
  have hM : 0 < max K 0 + 1 := by positivity
  refine ⟨max 3 (8 * (max K 0 + 1) / η), min 1 (η / (24 * (max K 0 + 1))), lt_min one_pos (by positivity), ?_⟩
  intro L ρ R₁ R₂ R₃ Nz c h hh hR₁ hR₃ hZ hZB hm hsol heq hbd hnI x hx0 hx3 hxρ
  have hs3 : 3 ≤ threeHalvesRadius x := le_trans (le_max_left _ _) hx0
  obtain ⟨D, NF, ND, χ, p, q, hU, hPS, hχ0, hp, hq, hpq, hpt, hint⟩ :=
    hK' ρ R₁ R₂ Nz c x hR₁ hZ hZB hsol hbd hs3 hxρ
  have hcont := continuousOn_cutoffEnergyDensity (ρ := ρ) hsol.1
  have hPB := (Fact.out : NormalizedIntegralProperties) L ρ (cutoffEnergyDensity c) hcont (fun y _ => cutoffEnergyDensity_nonneg c y)
  set N := L.normalizedIntegral (threeHalvesRadius x - 1) (threeHalvesRadius x + 1) (cutoffEnergyDensity c) with hNdef
  have hN0 : 0 ≤ N := (hPB (threeHalvesRadius x - 1) (threeHalvesRadius x + 1) hxρ).1
  have hNK : N ≤ K := by
    have hadd := (hPB R₃ (threeHalvesRadius x + 1) hxρ).2.2.1 (threeHalvesRadius x - 1) (by linarith) (by linarith)
    have hpos := (hPB R₃ (threeHalvesRadius x - 1) (by linarith)).1
    have hK := hnI (threeHalvesRadius x + 1) hxρ
    rw [← normalizedIntegral_cutoffEnergyDensity_eq L c hR₃] at hK
    linarith
  have hmesh0 : 0 ≤ L.mesh := le_trans (abs_nonneg _) (le_max_left _ _)
  have hbox := (hPB (threeHalvesRadius x - 1) (threeHalvesRadius x + 1) hxρ).2.2.2.2.2.2.2 (cutoffEnergyDensity_isDeckInvariant hh hsol.1 heq) (x 1) (x 3) (1 / p) (1 / q)
    (by positivity) (by positivity)
  have hfin : 4 * (1 / p + L.mesh) * (1 / q + L.mesh) * N ≤ η :=
    four_mul_inv_add_mul_inv_add_mul_le hp hq hmesh0 hm (min_le_left _ _) (min_le_right _ _) hM hη
      (le_max_right _ _) hx0 hpq hN0 (hNK.trans (by linarith [le_max_left K 0]))
  have key : distSeedOrbit (D.spinor 0) < δ := by
    refine hE D NF ND hU hPS fun r hr => ?_
    obtain ⟨hI, hle⟩ := hint (defectAddSqDistSeedOrbit c) (continuousOn_defectAddSqDistSeedOrbit hsol.1) (defectAddSqDistSeedOrbit_nonneg c) r hr
    calc _ ≤ _ := integral_energy_le_integral_defectAddSqDistSeedOrbit D c χ hpt hr hI
      _ ≤ _ := hle
      _ = _ := setIntegral_defectAddSqDistSeedOrbit_eq_cutoff c x p q hs3
      _ ≤ _ := hbox
      _ ≤ η := hfin
  rw [(hpt 0 (mem_ball_self one_pos)).1, hχ0] at key
  exact key

instance instFactFarZoneCloseToSeed
    [Fact FarZoneBoundedGeometryCharts] [Fact SmallEnergyNearBasePoint] [Fact NormalizedIntegralProperties] [Fact DeformationOperatorDeckEquivariance] [Fact OrthonormalFrameIsTubeBackground] [Fact RightHandSideProperties]
    [Fact DeformationOperatorCalculus] [Fact CoverCoordinateDeckProperties] : Fact FarZerosNearSeedOrbit := ⟨farZerosNearSeedOrbit_of_properties⟩

end MonopoleEquations
