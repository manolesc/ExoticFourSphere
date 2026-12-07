import MonopoleEquations.ThinTubeGluing.SliceCorrectionGaugeTransformEstimates
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions TruncatedGaugeCorrection

set_option maxHeartbeats 1600000 in
theorem unitarySliceBound [Fact SliceComponentEstimates] [Fact GaugeActionExpansionBound] [Fact ParametricVanishingCompositionBound] [Fact RotatingSeedSliceProperties] [Fact NormalizedOneAddIsGaugeChart] [Fact DeformationOperatorCalculus]
    [Fact DeformationOperatorDeckEquivariance] [Fact EquivariantJetBoxComparison] [Fact CoverCoordinateDeckProperties] [Fact FlatPointwiseJetBound] [Fact LocalJetEstimates] [Fact FrameChangeActionProperties] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] :
    ExistsGaugeQuadraticImprovement := by
  obtain ⟨δ₁, hδ₁, K, hK, hUA⟩ := exists_uniformSliceRadius_bound
  obtain ⟨δU, hδU, hUP⟩ := (Fact.out : SliceComponentEstimates)
  have htK := farZoneThreshold_pos hδ₁ hK
  have htK4 : farZoneThreshold δ₁ K ≤ 1 / 4 := (farZoneThreshold_le hδ₁ hK).trans (min_le_right _ _)
  refine ⟨min δU (farZoneThreshold δ₁ K / 2), lt_min hδU (by linarith), ?_⟩
  intro δ hδ y R z N₀ hMod
  obtain ⟨Ze, hA⟩ := hUA y hMod.mem_positiveClassTypes
  obtain ⟨εU, hεU, CU, hCU, hU⟩ := hUP δ (hδ.trans (min_le_left _ _)) y R z N₀ hMod
  obtain ⟨εF, hεF, CF, hCF, hF⟩ := exists_sliceCorrection_gaugeTransform_estimates hMod hεU hCU hA.typeIsotropy_mem_unitary hU
  obtain ⟨εG, hεG, CG, hCG, hG⟩ := exists_integralJetNormSq_spinorCorrection_le hA hδ₁ hK (hδ.trans (min_le_right _ _)) hMod
  obtain ⟨Cp, hCp, hp⟩ := sq_norm_le_integralJetNormSq_of_equivariant GaugeAlgebra R
  obtain ⟨Cq, hCq, hq⟩ := sq_norm_le_integralJetNormSq_of_equivariant MatterSpace R
  obtain ⟨η₀, hη₀, CH, hCH, hH⟩ := exists_mixedIntegralJetNormSq_fieldGaugeTransform_le hMod
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 1 + CF + Cp * CF + Cq * CF + CG * CF + 100 * CF := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = min (1 / 16) (min ((farZoneThreshold δ₁ K / 2) ^ 2) (min εG η₀)) := ⟨_, rfl⟩
  have hB1 : 1 ≤ B := by rw [hB]; linarith [mul_nonneg hCp hCF, mul_nonneg hCq hCF, mul_nonneg hCG hCF]
  have hs0 : 0 < s := by rw [hs]; exact lt_min (by norm_num) (lt_min (by positivity) (lt_min hεG hη₀))
  have hs1 : s ≤ 1 / 16 := by rw [hs]; exact min_le_left _ _
  have hs2 : s ≤ (farZoneThreshold δ₁ K / 2) ^ 2 := by rw [hs]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hs3 : s ≤ εG := by rw [hs]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hs4 : s ≤ η₀ := by rw [hs]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = min (min εF 1) (min (1 / 10) (s / (4 * B))) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by
    rw [hε]; exact lt_min (lt_min hεF one_pos) (lt_min (by norm_num) (by positivity))
  have hεF' : ε ≤ εF := by rw [hε]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hε1 : ε ≤ 1 := by rw [hε]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hε10 : ε ≤ 1 / 10 := by rw [hε]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hεs : ε ≤ s / (4 * B) := by rw [hε]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hBε : B * ε ≤ s / 4 := by
    have h1 := mul_le_mul_of_nonneg_left hεs (by linarith : (0 : ℝ) ≤ B)
    have h2 : B * (s / (4 * B)) = s / 4 := by field_simp
    linarith
  have hs4B : s / (4 * B) ≤ s := div_le_self hs0.le (by linarith)
  have hεG' : ε ≤ εG := by linarith
  refine ⟨ε, hε0, CH * (CG + 100) * CF, mul_nonneg (mul_nonneg hCH (by linarith)) hCF, ?_⟩
  intro L ρ e N c v hRef hPP hmix hjet κ ξ hκ hSlc
  have hN0 := mixedIntegralJetNormSq_nonneg (box 1 (R + 3)) 8 v
  have hκ0 : 0 ≤ κ := nonneg_of_slice hSlc
  have hRρ : R + 6 < ρ := hRef.add_six_lt_radius
  have hR2 : 2 ≤ R := hMod.two_le_radius
  have hm : L.mesh ≤ 1 / 10 := hRef.isCloseToModel.mesh_le.trans hε10
  obtain ⟨hF1, hF2, hF3, hF4⟩ := hF L ρ e N c v κ ξ (isExactZeroNearModel_mono hRef hεF') hPP (hmix.trans hεF')
    (fun x hx j hj => (hjet x hx j hj).trans hεF') (hκ.trans hεF') hSlc
  obtain ⟨dv, hv1⟩ : ∃ dv, dv = fieldGaugeTransform e (normalizedOneAdd ∘ (-ξ)) (c + v) - c := ⟨_, rfl⟩
  rw [← hv1] at hF1 hF3 hF4
  have hsq : mixedIntegralJetNormSq (box 1 (R + 3)) 8 v ^ 2 ≤ ε := by nlinarith
  have hsum : κ + mixedIntegralJetNormSq (box 1 (R + 3)) 8 v ^ 2 ≤ 2 * ε := by linarith
  have hsum' : κ + mixedIntegralJetNormSq (box 1 (R + 3)) 8 v ≤ 2 * ε := by linarith
  have hmv1 : mixedIntegralJetNormSq (box 1 (R + 4)) 8 dv ≤ CF * (2 * ε) :=
    hF1.trans (mul_le_mul_of_nonneg_left hsum hCF)
  have hfΦ : integralJetNormSq (box 1 (R + 4)) 9 (spinorPart dv) ≤ CF * (2 * ε) :=
    (integralJetNormSq_spinorPart_le_mixed _ 8 _).trans hmv1
  have hfξ : integralJetNormSq (box 1 (R + 4)) 9 ξ ≤ CF * (2 * ε) := hF2.trans (mul_le_mul_of_nonneg_left hsum' hCF)
  have hXB : ∀ X : ℝ, 0 ≤ X → X ≤ B → X * (2 * ε) ≤ s / 2 := fun X _ hX => by
    have := mul_le_mul_of_nonneg_right hX (by linarith : (0 : ℝ) ≤ 2 * ε); linarith
  have hCF' : CF ≤ B := by rw [hB]; linarith [mul_nonneg hCp hCF, mul_nonneg hCq hCF, mul_nonneg hCG hCF]
  have hξpt : ∀ x ∈ tube (R + 15 / 4), ‖ξ x‖ ≤ 1 / 4 := by
    intro x hx
    have h1 := hp L ρ (InfinitesimalGaugeAlgebra.adjointAction (typeIsotropy y)) ξ (InfinitesimalGaugeAlgebra.norm_adjointAction_of_mem_unitary hA.typeIsotropy_mem_unitary) hSlc.contDiffOn hSlc.isDeckEquivariantGaugeAlgebra (by linarith) hm x hx
    have h2 : Cp * integralJetNormSq (box 1 (R + 4)) 9 ξ ≤ Cp * CF * (2 * ε) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hfξ hCp
    have h3 := hXB (Cp * CF) (mul_nonneg hCp hCF) (by rw [hB]; linarith [mul_nonneg hCq hCF, mul_nonneg hCG hCF])
    have h5 : ‖ξ x‖ ^ 2 ≤ (1 / 4) ^ 2 := by linarith
    nlinarith [norm_nonneg (ξ x)]
  have hv1pt : ∀ x ∈ tube (R + 15 / 4), ‖(dv x).snd‖ < farZoneThreshold δ₁ K / 2 := by
    intro x hx
    have hk := rotationLift_mem_unitary hA.typeIsotropy_mem_unitary thirdTurnAngle
    have h1 := hq L ρ (bifundamentalDoubletFirstRep.positiveAction (rotationLift thirdTurnAngle (typeIsotropy y))) (spinorPart dv) (norm_positiveAction_of_mem_unitary hk)
      (contDiffOn_spinorPart hF3) (spinorPart_equivariant_of_isDeckEquivariantField hF4) (by linarith) hm x hx
    have h2 : Cq * integralJetNormSq (box 1 (R + 4)) 9 (spinorPart dv) ≤ Cq * CF * (2 * ε) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hfΦ hCq
    have h3 := hXB (Cq * CF) (mul_nonneg hCq hCF) (by rw [hB]; linarith [mul_nonneg hCp hCF, mul_nonneg hCG hCF])
    have h4 : ‖(dv x).snd‖ ^ 2 < (farZoneThreshold δ₁ K / 2) ^ 2 := by
      show ‖spinorPart dv x‖ ^ 2 < _; linarith
    exact lt_of_pow_lt_pow_left₀ 2 (by linarith) h4
  obtain ⟨hGs, hGe, hGfn⟩ := hG L ρ e N c dv (isExactZeroNearModel_mono hRef hεG') hF3 hF4 hv1pt
    (hfΦ.trans ((hXB CF hCF hCF').trans (by linarith)))
  obtain ⟨eta, heta⟩ : ∃ eta, eta = spinorCorrection Ze y R (spinorPart (c + dv)) := ⟨_, rfl⟩
  rw [← heta] at hGs hGe hGfn
  have hfar : ∀ x ∈ tube (R + 15 / 4), R + 2 ≤ threeHalvesRadius x → normalizedOneAdd (eta x) * normalizedOneAdd (-ξ x) = 1 := by
    intro x hx hs2
    have hpz : planeComplexCoord x ≠ 0 := complexCoord_ne_zero (by linarith)
    have hxl : threeHalvesRadius x ≤ R + 6 := by have : threeHalvesRadius x < R + 15 / 4 := hx; linarith
    have hU0 := (hA.isUnitaryGauge_iff δ x _).1 (hPP.isUnitaryGauge_add x hs2 hxl)
    have hδδ : δ < δ₁ := by
      have := (farZoneThreshold_le hδ₁ hK).trans (min_le_left _ _)
      have := hδ.trans (min_le_right _ _); linarith
    have hU1 : IsUnitaryGaugeOfType y δ₁ x ((c + v) x).snd := (hA.isUnitaryGauge_iff δ₁ x _).2 ⟨hU0.1, hU0.2.trans hδδ⟩
    have hΨ : bifundamentalDoubletFirstRep.groupAction (normalizedOneAdd (-ξ x)) ((c + v) x).snd = spinorPart (c + dv) x := by
      rw [hv1]; show _ = (c x + (fieldGaugeTransform e (normalizedOneAdd ∘ (-ξ)) (c + v) x - c x)).snd
      rw [add_sub_cancel]; rfl
    have hcx : ‖(c x).snd - rotatingSeedOfType y x‖ < δ :=
      ((hA.isUnitaryGauge_iff δ x _).1 (hRef.isUnitaryGauge x (by linarith) hxl)).2
    have hw : ‖spinorPart (c + dv) x - rotatingSeedOfType y x‖ < farZoneThreshold δ₁ K := by
      have e1 : spinorPart (c + dv) x - rotatingSeedOfType y x = ((c x).snd - rotatingSeedOfType y x) + (dv x).snd := by
        show (c x + dv x).snd - _ = _; rw [WithLp.add_snd]; abel
      rw [e1]
      have := norm_add_le ((c x).snd - rotatingSeedOfType y x) (dv x).snd
      have := hv1pt x hx
      have := hδ.trans (min_le_right _ _)
      linarith
    have hx' : R < threeHalvesRadius x := by linarith
    have hze : shiftedRadialCutoff R x = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    have he : eta x = Ze (x, spinorPart (c + dv) x - rotatingSeedOfType y x) := by
      rw [heta, spinorCorrection, if_pos hx', hze, one_smul]
    rw [he, ← hΨ]
    exact normalizedOneAdd_mul_eq_one_of_isUnitaryGauge hA hδ₁ hK hpz hU1 (hΨ ▸ hw) (by rw [norm_neg]; exact hξpt x hx)
  obtain ⟨hgE, hgEq⟩ := isEquivariantGaugeTrivialFar_truncatedGaugeMap hA.typeIsotropy_mem_unitary (by linarith) hSlc.contDiffOn hSlc.isDeckEquivariantGaugeAlgebra hGs hGe hfar
  refine ⟨truncatedGaugeMap R ξ eta, hgE, ?_⟩
  rw [mixedIntegralJetNormSq_fieldGaugeTransform_eq_comp hRef.frame_isSmoothOn hRef.isTubeBackground.contDiffOn_rhs hRef.isTubeBackground.map_groupAction hPP.solvesOn_add.1 (by linarith) hSlc.contDiffOn hGs hgEq, ← hv1]
  have hcpt := isCompact_box 1 (R + 4)
  have hmv1b2 : mixedIntegralJetNormSq (box 2 (R + 7 / 2)) 8 dv ≤ 100 * mixedIntegralJetNormSq (box 1 (R + 4)) 8 dv := by
    have h1 := (box_norms_le_of_isDeckEquivariantField hA.typeIsotropy_mem_unitary hF3 hF4 hm (ρ₂ := R + 7 / 2) (a := 2) (by linarith) (by norm_num) (by norm_num) 8).1
    have h2 := mixedIntegralJetNormSq_mono_set (L := box 1 (R + 7 / 2)) hcpt (isOpen_tube ρ) (box_subset_tube (by linarith))
      (fun x hx => by
        simp only [box, mem_setOf_eq] at hx ⊢; exact ⟨hx.1, hx.2.1, by linarith [hx.2.2]⟩) 8 hF3
    linarith
  have hfnη : integralJetNormSq (box 2 (R + 7 / 2)) 9 eta ≤ CG * (CF * (2 * ε)) :=
    hGfn.trans (mul_le_mul_of_nonneg_left hfΦ hCG)
  have hCG' : CG * CF ≤ B := by rw [hB]; linarith [mul_nonneg hCp hCF, mul_nonneg hCq hCF]
  have hCFB : 100 * CF ≤ B := by rw [hB]; linarith [mul_nonneg hCp hCF, mul_nonneg hCq hCF, mul_nonneg hCG hCF]
  have hH' := hH L ρ e N c dv eta (isExactZeroNearModel_mono hRef hε1) hF3 hGs
    (hfnη.trans (by rw [← mul_assoc]; linarith [hXB (CG * CF) (mul_nonneg hCG hCF) hCG']))
    (hmv1b2.trans (by
      have := mul_le_mul_of_nonneg_left hmv1 (by norm_num : (0 : ℝ) ≤ 100)
      linarith [hXB (100 * CF) (by linarith) hCFB]))
  have hfΦ' : integralJetNormSq (box 1 (R + 4)) 9 (spinorPart dv) ≤ mixedIntegralJetNormSq (box 1 (R + 4)) 8 dv := integralJetNormSq_spinorPart_le_mixed _ 8 dv
  calc mixedIntegralJetNormSq (box 1 (R + 3)) 8 (fieldGaugeTransform e (normalizedOneAdd ∘ eta) (c + dv) - c)
      ≤ CH * (integralJetNormSq (box 2 (R + 7 / 2)) 9 eta + mixedIntegralJetNormSq (box 2 (R + 7 / 2)) 8 dv) := hH'
    _ ≤ CH * ((CG + 100) * mixedIntegralJetNormSq (box 1 (R + 4)) 8 dv) := by
        refine mul_le_mul_of_nonneg_left ?_ hCH
        have := mul_le_mul_of_nonneg_left hfΦ' hCG
        linarith
    _ ≤ CH * ((CG + 100) * (CF * (κ + mixedIntegralJetNormSq (box 1 (R + 3)) 8 v ^ 2))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hF1 (by linarith)) hCH
    _ = CH * (CG + 100) * CF * (κ + mixedIntegralJetNormSq (box 1 (R + 3)) 8 v ^ 2) := by ring

instance instFactExistsGaugeQuadraticImprovement
    [Fact SliceComponentEstimates] [Fact GaugeActionExpansionBound] [Fact ParametricVanishingCompositionBound] [Fact RotatingSeedSliceProperties] [Fact NormalizedOneAddIsGaugeChart] [Fact DeformationOperatorCalculus]
    [Fact DeformationOperatorDeckEquivariance] [Fact EquivariantJetBoxComparison] [Fact CoverCoordinateDeckProperties] [Fact FlatPointwiseJetBound] [Fact LocalJetEstimates] [Fact FrameChangeActionProperties] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] :
    Fact ExistsGaugeQuadraticImprovement := ⟨unitarySliceBound⟩

end MonopoleEquations
