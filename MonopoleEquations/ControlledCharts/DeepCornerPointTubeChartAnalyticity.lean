import MonopoleEquations.ControlledCharts.DeepCornerPoint
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.CornerChartEstimates
open MonopoleEquations MonopoleEquations.BubbleGluing

lemma mul_add_lt_nine_tenths_of_lt_four_fifths (t A x x' r : ℝ) (ht : 0 ≤ t) (hA : 0 ≤ A) (hx : 0 ≤ x) (hr : 0 ≤ r) (hr1 : r ≤ 1 / 10 ^ 6)
    (h : x' ≤ x + 2 * r * (A + x)) (hu : t * (A + x) < 4 / 5) : t * (A + x') < 9 / 10 := by
  have h0 : 0 ≤ t * (A + x) := mul_nonneg ht (by linarith)
  have h1 : t * (A + x') ≤ t * (A + x) * (1 + 2 * r) := by
    have := mul_le_mul_of_nonneg_left h ht
    nlinarith
  have h2 : t * (A + x) * (1 + 2 * r) ≤ 4 / 5 * (1 + 2 * r) :=
    mul_le_mul_of_nonneg_right hu.le (by linarith)
  nlinarith

lemma mul_add_add_lt_of_le_add_mul_add (t A x1 x2 x1' x2' r : ℝ) (ht : 0 ≤ t) (hA : 0 ≤ A) (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hr : 0 ≤ r)
    (hr1 : r ≤ 1 / 10 ^ 6) (h1 : x1' ≤ x1 + 2 * r * (A + x1)) (h2 : x2' ≤ x2 + 2 * r * (A + x2))
    (hu : t * (A + x1 + x2) < 4 / 5) : t * (A + x1' + x2') < 9 / 10 := by
  have h0 : 0 ≤ t * (A + x1 + x2) := mul_nonneg ht (by linarith)
  have h3 : A + x1' + x2' ≤ (A + x1 + x2) * (1 + 4 * r) := by nlinarith
  have h4 : t * (A + x1' + x2') ≤ t * (A + x1 + x2) * (1 + 4 * r) := by
    have := mul_le_mul_of_nonneg_left h3 ht; linarith
  have h5 : t * (A + x1 + x2) * (1 + 4 * r) ≤ 4 / 5 * (1 + 4 * r) :=
    mul_le_mul_of_nonneg_right hu.le (by linarith)
  nlinarith

section
variable {c : ConstantChoice} {D : TubeFace} {j : Fin 3} {z : ComplexTwoSpace}

lemma DeepCornerPoint.cornerExpChart_mem_enlargedRegion (hc : CornerChartHypotheses c) (hp : DeepCornerPoint c D j z) (t : ℝ) (ht : 0 ≤ t) (hu : cornerChart c.parameters D j z ∈ c.potentialDomain t) (x : RealFourSpace)
    (hx : ‖x‖ < 1) : cornerExpChart c D j z (realFourSpaceToComplexPair x) ∈ c.enlargedRegion t := by
  have hcor := hp.cornerChart_scaledExpChart_depths hc x hx
  have h0 := hp.cornerChart_depths_at_center hc
  have hd := hp.logNorm_scaledExpChart_bounds hc x hx
  have hnn : ∀ E, 0 ≤ c.depth E (cornerChart c.parameters D j z) := fun E => ((hc.admissibleConstants.depth_spec E).1 _ hu.1).2.1
  have hA := hc.admissibleConstants.one_le_lengthOffset; have hr := hc.radius_pos
  have hbd : ∀ E, c.depth E (cornerExpChart c D j z (realFourSpaceToComplexPair x)) ≤
      c.depth E (cornerChart c.parameters D j z) + 2 * c.radius * (c.lengthOffset + c.depth E (cornerChart c.parameters D j z)) := by
    intro E
    show c.depth E (cornerChart c.parameters D j (scaledExpChart c D j z (realFourSpaceToComplexPair x))) ≤ _
    by_cases h1 : E = D
    · rw [h1, hcor.2.2.2.2.2.2.1, h0.2.1]; exact hd.2.1
    · by_cases h2 : E = neighborFace D j
      · rw [h2, hcor.2.2.2.2.2.2.2.1, h0.2.2.1]; exact hd.2.2.2
      · rw [hcor.2.2.2.2.2.2.2.2.1 E h1 h2]
        have := hnn E
        have : 0 ≤ 2 * c.radius * (c.lengthOffset + c.depth E (cornerChart c.parameters D j z)) := by positivity
        linarith
  refine ⟨hcor.2.2.2.1, fun E => ⟨?_, fun j' hj' => ?_⟩⟩
  · exact mul_add_lt_nine_tenths_of_lt_four_fifths t c.lengthOffset _ _ c.radius ht (by linarith) (hnn E) hr.le hc.radius_le (hbd E) (hu.2 E).1
  · exact mul_add_add_lt_of_le_add_mul_add t c.lengthOffset _ _ _ _ c.radius ht (by linarith) (hnn E) (hnn _) hr.le hc.radius_le (hbd E) (hbd _) ((hu.2 E).2 j' hj')

lemma one_le_neighborFaceMultiplicity_and_le_two (D : TubeFace) (j : Fin 3) : 1 ≤ neighborFaceMultiplicity D j ∧ neighborFaceMultiplicity D j ≤ 2 := one_le_faceMultiplicity_and_le_two _

lemma analyticAt_tubeChart_of_isHolomorphicWithSignAt {k : Parameters} {F : TubeFace} {p : ComplexTwoSpace} (h : IsHolomorphicWithSignAt (tubeChart k F) 1 p) : AnalyticAt ℂ (tubeChart k F) p := by
  rcases h with ⟨-, h, -⟩ | ⟨h, -⟩
  · exact h
  · norm_num at h

lemma DeepCornerPoint.analyticAt_tubeChart_tubeChartInv_cornerExpChart [Fact OrthogonalComplexStructureFacts] [Fact LogAbsDetFDerivPullbackProperties] [Fact ComplexSecondDerivCalculus] [Fact HolomorphicMapCalculus] (hc : CornerChartHypotheses c) (hp : DeepCornerPoint c D j z) (x : RealFourSpace) (hx : ‖x‖ < 1) (E : TubeFace)
    (hE : c.depth E (cornerExpChart c D j z (realFourSpaceToComplexPair x)) ≠ 0) : AnalyticAt ℂ (tubeChart c.parameters E) (tubeChartInv c.parameters E (cornerExpChart c D j z (realFourSpaceToComplexPair x))) := by
  have hcor := hp.cornerChart_scaledExpChart_depths hc x hx
  have hd := hp.logNorm_scaledExpChart_bounds hc x hx
  have hs0 : depthThreshold c.parameters < c.terminalDepth + 2 * c.initialDepth + 4 := by
    have := hc.two_mul_depthThreshold_add_two_le; have := hc.admissibleConstants.one_le_initialDepth; have := hc.terminalDepth_nonneg; linarith
  have hdom : ∀ F, ∀ p ∈ c.deepLocus F, p ∈ tubeDomain c.parameters F := fun F p hp =>
    ((hc.admissibleConstants.tube_spec F).2.1 p hp.1 hp.2.1 hp.2.2.1 (by linarith [hp.2.2.2])).1
  change c.depth E (cornerChart c.parameters D j (scaledExpChart c D j z (realFourSpaceToComplexPair x))) ≠ 0 at hE
  change AnalyticAt ℂ (tubeChart c.parameters E) (tubeChartInv c.parameters E (cornerChart c.parameters D j (scaledExpChart c D j z (realFourSpaceToComplexPair x))))
  by_cases h1 : E = D
  · rw [h1]
    have htq : tubeChartInv c.parameters D (cornerChart c.parameters D j (scaledExpChart c D j z (realFourSpaceToComplexPair x))) = cornerCoordinates D j (scaledExpChart c D j z (realFourSpaceToComplexPair x)) :=
      tubeChartInv_eq_of_tubeChart_eq c hc.admissibleConstants D _ _ (hdom D _ hcor.1) rfl
    rw [htq]
    apply analyticAt_tubeChart_of_isHolomorphicWithSignAt
    apply (hc.tubeChart_holomorphic_off_transitionAnnuli D).1 _ (hdom D _ hcor.1)
    intro hw
    have := (hc.tubeChart_holomorphic_off_transitionAnnuli D).2 _ hw j
    rw [hcor.2.2.2.2.2.1] at this
    linarith [hd.2.2.1]
  · by_cases h2 : E = neighborFace D j
    · rw [h2]
      obtain ⟨j', hj', -⟩ := (hc.cornerCoordinates_spec D j).2.2.2.2.2
      have hMp := hcor.2.2.2.1
      obtain ⟨hla1, hla2, -⟩ := hc.admissibleConstants.depth_spec (neighborFace D j)
      obtain ⟨p', hp'D, hp'u⟩ := (hla1 _ hMp).2.2.1 (by rw [hcor.2.2.2.2.2.2.2.1]; linarith [hd.2.2.1, hc.terminalDepth_nonneg])
      have hlD := (hla2 p' hp'D).2.1 j'
      rw [hj', hp'u, hcor.2.2.2.2.2.2.1] at hlD
      have hb : c.terminalDepth + 2 * c.initialDepth + 4 < endDepth (neighborFace D j) j' p'.2 := by
        apply lt_of_lt_smoothRamp c.initialDepth _ _ (by linarith [hc.terminalDepth_nonneg, hc.admissibleConstants.one_le_initialDepth])
        have e : c.neighbourDepth (neighborFace D j) j' p'.2 = smoothRamp c.initialDepth (endDepth (neighborFace D j) j' p'.2) := rfl
        rw [← e, ← hlD]; linarith [hd.1]
      have htq : tubeChartInv c.parameters (neighborFace D j) (cornerChart c.parameters D j (scaledExpChart c D j z (realFourSpaceToComplexPair x))) = p' :=
        tubeChartInv_eq_of_tubeChart_eq c hc.admissibleConstants (neighborFace D j) _ _ (hdom _ _ hp'D) hp'u
      rw [htq]
      apply analyticAt_tubeChart_of_isHolomorphicWithSignAt
      apply (hc.tubeChart_holomorphic_off_transitionAnnuli (neighborFace D j)).1 _ (hdom _ _ hp'D)
      intro hw
      have := (hc.tubeChart_holomorphic_off_transitionAnnuli (neighborFace D j)).2 _ hw j'
      linarith
    · exact absurd (hcor.2.2.2.2.2.2.2.2.1 E h1 h2) hE

lemma DeepCornerPoint.logDepth_cornerExpChart_sub_logDepth_cornerChart [Fact OrthogonalComplexStructureFacts] (hc : CornerChartHypotheses c) (hp : DeepCornerPoint c D j z) (x : RealFourSpace) (hx : ‖x‖ < 1) (E : TubeFace) :
    logDepth c E (realMapOfComplexPairMap (cornerExpChart c D j z) x) - logDepth c E (complexPairToRealFourSpace (cornerChart c.parameters D j z)) =
      if E = D then logBoxDepth (faceMultiplicity D) c.radius 0 x else if E = neighborFace D j then logBoxDepth (neighborFaceMultiplicity D j) c.radius 2 x else 0 := by
  have hcor := hp.cornerChart_scaledExpChart_depths hc x hx
  have h0 := hp.cornerChart_depths_at_center hc
  have ha1 := hp.firstExpScale_pos hc; have ha2 := hp.secondExpScale_pos hc
  have hx2 : ‖x‖ < 2 := by linarith
  unfold logDepth
  show Real.log (c.lengthOffset + c.depth E (realFourSpaceToComplexPair (complexPairToRealFourSpace (cornerChart c.parameters D j (scaledExpChart c D j z (realFourSpaceToComplexPair x)))))) -
    Real.log (c.lengthOffset + c.depth E (realFourSpaceToComplexPair (complexPairToRealFourSpace (cornerChart c.parameters D j z)))) = _
  rw [realFourSpaceToComplexPair_complexPairToRealFourSpace, realFourSpaceToComplexPair_complexPairToRealFourSpace]
  by_cases h1 : E = D
  · rw [if_pos h1, h1, hcor.2.2.2.2.2.2.1, h0.2.1, neg_mul_logNorm_scaledExpChart_fst c D j z hp.fst_ne_zero]
    have hg := half_le_one_sub_mul_mul_apply (faceMultiplicity D) c.radius 0 x (by linarith [(one_le_faceMultiplicity_and_le_two D).1]) (one_le_faceMultiplicity_and_le_two D).2 hc.radius_pos.le hc.radius_le hx2
    have e : c.lengthOffset + (-(faceMultiplicity D * logNorm z.1) - faceMultiplicity D * c.radius * firstExpScale c D z * x 0) = firstExpScale c D z * (1 - faceMultiplicity D * c.radius * x 0) := by
      unfold firstExpScale; ring
    rw [e, Real.log_mul ha1.ne' (by linarith)]
    unfold logBoxDepth firstExpScale; ring
  · rw [if_neg h1]
    by_cases h2 : E = neighborFace D j
    · rw [if_pos h2, h2, hcor.2.2.2.2.2.2.2.1, h0.2.2.1, neg_mul_logNorm_scaledExpChart_snd c D j z hp.snd_ne_zero]
      have hg := half_le_one_sub_mul_mul_apply (neighborFaceMultiplicity D j) c.radius 2 x (by linarith [(one_le_neighborFaceMultiplicity_and_le_two D j).1]) (one_le_neighborFaceMultiplicity_and_le_two D j).2 hc.radius_pos.le
        hc.radius_le hx2
      have e : c.lengthOffset + (-(neighborFaceMultiplicity D j * logNorm z.2) - neighborFaceMultiplicity D j * c.radius * secondExpScale c D j z * x 2) =
          secondExpScale c D j z * (1 - neighborFaceMultiplicity D j * c.radius * x 2) := by
        unfold secondExpScale; ring
      rw [e, Real.log_mul ha2.ne' (by linarith)]
      unfold logBoxDepth secondExpScale; ring
    · rw [if_neg h2, hcor.2.2.2.2.2.2.2.2.1 E h1 h2, h0.2.2.2 E h1 h2, sub_self]

end

end MonopoleEquations.CornerChartEstimates
