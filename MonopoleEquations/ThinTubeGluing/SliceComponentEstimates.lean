import MonopoleEquations.ThinTubeGluing.AnnularBoxPartsJetBound
import MonopoleEquations.ThinTubeGluing.InjectivityDomainJetEstimate
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions UnitaryPerturbationJetBounds

set_option maxHeartbeats 1600000 in
theorem sliceComponentEstimates_holds [Fact DeformationOperatorCalculus] [Fact DeformationOperatorDeckEquivariance] [Fact NormalizedIntegralProperties] [Fact CoverCoordinateDeckProperties] [Fact EquivariantJetBoxComparison] [Fact FrameChangeActionProperties]
    [Fact DeformationOperatorContinuousInBackground] [Fact PerturbedInteriorEstimate] [Fact LinearizationErrorQuadraticBound] [Fact JetNormProductEstimate] [Fact ExactZeroUniformBounds] [Fact LinearizationErrorBilinearFactorization] [Fact FarZoneOperatorRepresentation]
    [Fact JetProductRuleBound] [hUA : Fact RotatingSeedSliceProperties] [Fact CovariantCoercivityEstimate] : SliceComponentEstimates := by
  obtain ⟨δ1, hδ1, Kc, hKc, hUni⟩ := hUA.out
  obtain ⟨δF1, hδF1, hfarp⟩ := exists_integralJetNormSq_annularBox_sub_le
  obtain ⟨δF2, hδF2, hfarr⟩ := exists_integralJetNormSq_annularBox_parts_le_sub
  obtain ⟨δE, hδE, habs⟩ := exists_integralJetNormSq_le_mul_of_annularBox_le
  refine ⟨min (min δF1 δF2) δE, by positivity, ?_⟩
  intro δ hδ y R z N₀ hM
  have hδ1' : δ ≤ δF1 := hδ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ2' : δ ≤ δF2 := hδ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδE' : δ ≤ δE := hδ.trans (min_le_right _ _)
  have hu : typeIsotropy y ∈ unitary (GaugeAmbientAlgebra 2 2) := (hUni y hM.mem_positiveClassTypes).2.1
  have hR : 0 ≤ R := by linarith [hM.two_le_radius]
  obtain ⟨εc, hεc, Cc, hCc, hcore⟩ := exists_integralJetNormSq_sub_le_add_mixed_sq hM hu
  obtain ⟨εp, hεp, Cp, hCp, hfp⟩ := hfarp δ hδ1' hM hu
  obtain ⟨εr, hεr, Cr, hCr, hfr⟩ := hfarr δ hδ2' hM
  obtain ⟨εe, hεe, Ce, hCe, hfe⟩ := habs hδE' hM
  obtain ⟨C0, hC0, hl2⟩ := exists_integralJetNormSq_zero_sub_le R hR
  refine ⟨min (min εc εp) (min εr (min εe 1)), by positivity,
    (1 + Ce) * (Cc + Cp + 1 + 3 * Cr * Cp), by positivity, ?_⟩
  intro L ρ e N c v hRef hPP hmix hjet κ ξ hκ hSlc
  set ε := min (min εc εp) (min εr (min εe 1)) with hε
  have h : IsSmallUnitaryPerturbation y δ R z N₀ ε L ρ e N c v κ ξ := ⟨hRef, hPP, hmix, hjet, hκ, hSlc⟩
  have ec : ε ≤ εc := (min_le_left _ _).trans (min_le_left _ _)
  have ep : ε ≤ εp := (min_le_left _ _).trans (min_le_right _ _)
  have er : ε ≤ εr := (min_le_right _ _).trans (min_le_left _ _)
  have ee : ε ≤ εe := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have e1 : ε ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hκ0 : 0 ≤ κ := (hl2 h hu e1).1
  set N0 := mixedIntegralJetNormSq (box 1 (R + 3)) 8 v with hN0
  have hN0 : 0 ≤ N0 := add_nonneg (integralJetNormSq_nonneg _ _ _) (integralJetNormSq_nonneg _ _ _)
  have hN01 : N0 ≤ 1 := hmix.trans e1
  have hN0sq : N0 ^ 2 ≤ N0 := by nlinarith
  have c1 := hcore (h.mono ec)
  have c2 := hfp (h.mono ep)
  obtain ⟨r1, r2, r3⟩ := hfr (h.mono er)
  have hρ := h.add_six_lt_radius
  have hTo := isOpen_tube ρ
  have hcov : box 1 (R + 5) ⊆ box 1 (R + 5 / 2) ∪ annularBox 1 (R + 9 / 4) (R + 5) := box_subset_box_union_annularBox (by linarith)
  have hcov' : box 1 (R + 5) ⊆ box 1 (R + 3) ∪ annularBox 1 (R + 9 / 4) (R + 5) := box_subset_box_union_annularBox (by linarith)
  have hb1 : box 1 (R + 5 / 2) ⊆ tube ρ := box_subset_tube_of_lt (by linarith)
  have hb3 : box 1 (R + 3) ⊆ tube ρ := box_subset_tube_of_lt (by linarith)
  have hJ : annularBox 1 (R + 9 / 4) (R + 5) ⊆ tube ρ := annularBox_subset_box.trans (box_subset_tube_of_lt (by linarith))
  have hJc := isCompact_annularBox 1 (R + 9 / 4) (R + 5)
  have hp5 : integralJetNormSq (box 1 (R + 5)) 9 (v - infinitesimalGaugeAction e c ξ) ≤ Cc * (κ + N0 ^ 2) + Cp * κ :=
    (integralJetNormSq_le_add_of_subset_union hTo h.contDiffOn_sub_infinitesimalGaugeAction (isCompact_box _ _) hJc hb1 hJ hcov 9).trans (add_le_add c1 c2)
  have hfA := (integralJetNormSq_le_add_of_subset_union (f := potentialPart v) hTo ((orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn h.contDiffOn_perturbation) (isCompact_box _ _) hJc hb3 hJ
    hcov' 8)
  have hfΦ := (integralJetNormSq_le_add_of_subset_union (f := spinorPart v) hTo ((orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn h.contDiffOn_perturbation) (isCompact_box _ _) hJc hb3 hJ
    hcov' 9)
  have hpJ := integralJetNormSq_nonneg (annularBox 1 (R + 9 / 4) (R + 5)) 9 (v - infinitesimalGaugeAction e c ξ)
  have hCrp : Cr * integralJetNormSq (annularBox 1 (R + 9 / 4) (R + 5)) 9 (v - infinitesimalGaugeAction e c ξ) ≤ Cr * (Cp * κ) := by gcongr
  have hmix5 : mixedIntegralJetNormSq (box 1 (R + 5)) 8 v ≤ N0 + 2 * (Cr * (Cp * κ)) := by
    have eN : N0 = integralJetNormSq (box 1 (R + 3)) 8 (potentialPart v) + integralJetNormSq (box 1 (R + 3)) 9 (spinorPart v) := rfl
    show integralJetNormSq (box 1 (R + 5)) 8 (potentialPart v) + integralJetNormSq (box 1 (R + 5)) 9 (spinorPart v) ≤ N0 + 2 * (Cr * (Cp * κ))
    linarith
  set B := (Cc + Cp + 1 + 3 * Cr * Cp) * (κ + N0) with hB
  have hκN : 0 ≤ κ + N0 := by linarith
  have hB1 : integralJetNormSq (box 1 (R + 5)) 9 (v - infinitesimalGaugeAction e c ξ) ≤ B := by
    have : Cc * (κ + N0 ^ 2) + Cp * κ ≤ B := by
      rw [hB]; nlinarith [mul_nonneg hCr hCp, mul_nonneg hCc hκ0, mul_nonneg hCp hκ0, mul_nonneg hCc hN0]
    linarith
  have hB2 : mixedIntegralJetNormSq (box 1 (R + 5)) 8 v ≤ B := by
    have : N0 + 2 * (Cr * (Cp * κ)) ≤ B := by
      rw [hB]; nlinarith [mul_nonneg (mul_nonneg hCr hCp) hκ0, mul_nonneg (mul_nonneg hCr hCp) hN0,
        mul_nonneg hCc hκ0, mul_nonneg hCp hκ0, mul_nonneg hCc hN0, mul_nonneg hCp hN0]
    linarith
  have hB3 : integralJetNormSq (annularBox 1 (R + 9 / 4) (R + 5)) 9 ξ ≤ B := by
    have : Cr * (Cp * κ) ≤ B := by
      rw [hB]; nlinarith [mul_nonneg (mul_nonneg hCr hCp) hκ0, mul_nonneg (mul_nonneg hCr hCp) hN0,
        mul_nonneg hCc hκ0, mul_nonneg hCp hκ0, mul_nonneg hCc hN0, mul_nonneg hCp hN0]
    linarith
  have hY := hfe B (h.mono ee) hB1 hB2 hB3
  have hB0 : 0 ≤ B := by positivity
  refine ⟨?_, ?_⟩
  · calc integralJetNormSq (box 1 (R + 5)) 9 (v - infinitesimalGaugeAction e c ξ) ≤ Cc * (κ + N0 ^ 2) + Cp * κ := hp5
      _ ≤ (1 + Ce) * (Cc + Cp + 1 + 3 * Cr * Cp) * (κ + N0 ^ 2) := by
        have : 0 ≤ κ + N0 ^ 2 := by positivity
        nlinarith [mul_nonneg hCe this, mul_nonneg (mul_nonneg hCr hCp) this,
          mul_nonneg (mul_nonneg hCe (mul_nonneg hCr hCp)) this, mul_nonneg (mul_nonneg hCe hCc) this,
          mul_nonneg (mul_nonneg hCe hCp) this, mul_nonneg hCp (sq_nonneg N0)]
  · calc mixedIntegralJetNormSq (box 1 (R + 5)) 8 v + integralJetNormSq (box 1 (R + 5)) 9 ξ ≤ B + Ce * B := add_le_add hB2 hY
      _ = (1 + Ce) * (Cc + Cp + 1 + 3 * Cr * Cp) * (κ + N0) := by rw [hB]; ring

instance instFactOrthogonalEstimate
    [Fact DeformationOperatorCalculus] [Fact DeformationOperatorDeckEquivariance] [Fact NormalizedIntegralProperties] [Fact CoverCoordinateDeckProperties] [Fact EquivariantJetBoxComparison] [Fact FrameChangeActionProperties]
    [Fact DeformationOperatorContinuousInBackground] [Fact PerturbedInteriorEstimate] [Fact LinearizationErrorQuadraticBound] [Fact JetNormProductEstimate] [Fact ExactZeroUniformBounds] [Fact LinearizationErrorBilinearFactorization] [Fact FarZoneOperatorRepresentation]
    [Fact JetProductRuleBound] [Fact RotatingSeedSliceProperties] [Fact CovariantCoercivityEstimate] : Fact SliceComponentEstimates := ⟨sliceComponentEstimates_holds⟩

end MonopoleEquations
