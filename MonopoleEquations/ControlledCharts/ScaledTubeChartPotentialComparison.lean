import MonopoleEquations.ControlledCharts.ScaledTubeChartGluedQuantities
open scoped ContDiff Topology Real RealInnerProductSpace Nat
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.TubeChartEstimates
open MonopoleEquations MonopoleEquations.BubbleGluing

namespace ScaledTubeChartData
variable [Fact OrthogonalComplexStructureFacts] [Fact HolomorphicMapCalculus] [Fact LogAbsDetFDerivPullbackProperties]
variable {c : ConstantChoice} {L : ℝ} {D : TubeFace} {p : ComplexTwoSpace} {α β : ℝ} {G PhE : RealFourSpace → RealFourSpace} {εG CM : ℝ}

lemma conj_gluedStructureMap_sub_one_eq (h : ScaledTubeChartData c L D p α β G PhE εG CM) {y : RealFourSpace} (hy : y ∈ ball (0 : RealFourSpace) 1)
    (hdG : (fderiv ℝ G y).IsInvertible) :
    (fderiv ℝ (realMapOfComplexPairMap (faceChart D ∘ scaledExpChart (tubeCoordChange c.parameters D p) α β)) y).inverse ∘L
      c.gluedStructureMap L (realMapOfComplexPairMap (faceChart D ∘ scaledExpChart (tubeCoordChange c.parameters D p) α β) y) ∘L fderiv ℝ (realMapOfComplexPairMap (faceChart D ∘ scaledExpChart (tubeCoordChange c.parameters D p) α β)) y
      - 1 = c.modelBlendWeight L D (realMapOfComplexPairMap (faceChart D ∘ scaledExpChart (tubeCoordChange c.parameters D p) α β) y) •
        (complexLinearPart (fderiv ℝ G y).inverse ∘L fderiv ℝ G y - 1) := by
  obtain ⟨eT, hT⟩ := (h.isSmoothNear_tubeChart_and_fderiv_isInvertible hy).2
  obtain ⟨-, ⟨eS, hS⟩, hSJ⟩ := h.isSmoothNear_scaledExpChart_and_complexLinear (G y)
  obtain ⟨eG, hG⟩ := hdG
  have hc := h.fderiv_chart_eq_comp hy
  rw [← hT, ← hS, ← hG] at hc
  rw [h.gluedStructureMap_chart_eq hy, ← hT, ← hG]
  rw [← hS] at hSJ
  rw [conj_holomorphic_one_add_smul_complexLinearPart eT eS eG _ hc (h.complexStructureCLM_comp_fderiv_chart_comm hy) hSJ]
  abel

lemma complexSecondDeriv_pullbackPotential_chart_eq (h : ScaledTubeChartData c L D p α β G PhE εG CM) {y : RealFourSpace} (hy : y ∈ ball (0 : RealFourSpace) 1) :
    complexSecondDeriv (volumeFormPullback (c.potential (scaleParameter c L)) (faceChart D ∘ scaledExpChart (tubeCoordChange c.parameters D p) α β) ∘ realFourSpaceToComplexPair) y =
      adjointConj (fderiv ℝ (realMapOfComplexPairMap (faceChart D ∘ scaledExpChart (tubeCoordChange c.parameters D p) α β)) y)
        (complexSecondDeriv (c.potentialOnRealFourSpace L) (realMapOfComplexPairMap (faceChart D ∘ scaledExpChart (tubeCoordChange c.parameters D p) α β) y)) := by
  have hsm : IsSmoothNear (c.potential (scaleParameter c L)) ((faceChart D ∘ scaledExpChart (tubeCoordChange c.parameters D p) α β) (realFourSpaceToComplexPair y)) := by
    rw [h.faceChart_comp_scaledExpChart_eq_tubeChart y hy]; exact h.isSmoothNear_potential _ (h.complexSecondDeriv_coercive_and_mem_deepLocus _ (h.apply_mem_ball_two hy)).2.2.1
  have := ((Fact.out : LogAbsDetFDerivPullbackProperties).complexSecondDeriv_pullbackPotential (c.potential (scaleParameter c L)) _ 1 (realFourSpaceToComplexPair y) (h.isHolomorphicWithSignAt_faceChart_comp y hy) hsm).2.1
  rw [complexPairToRealFourSpace_realFourSpaceToComplexPair] at this
  exact this

lemma isSmoothNear_tubeModelPotential_of_mem_unitBall (h : ScaledTubeChartData c L D p α β G PhE εG CM) {y : RealFourSpace} (hy : y ∈ ball (0 : RealFourSpace) 1) :
    IsSmoothNear (c.tubeModelPotential (scaleParameter c L) D) (scaledExpChart p α β (realFourSpaceToComplexPair (G y))) :=
  h.isSmoothNear_tubeModelPotential_of_mem_regularSet _ (h.scaledExpChart_mem_deepLocus hy) (h.complexSecondDeriv_coercive_and_mem_deepLocus _ (h.apply_mem_ball_two hy)).2.2.1

lemma complexSecondDeriv_pullbackPotential_scaledExpChart_eq (h : ScaledTubeChartData c L D p α β G PhE εG CM) {y : RealFourSpace} (hy : y ∈ ball (0 : RealFourSpace) 1) :
    complexSecondDeriv (volumeFormPullback (c.tubeModelPotential (scaleParameter c L) D) (scaledExpChart p α β) ∘ realFourSpaceToComplexPair) (G y) =
      adjointConj (fderiv ℝ (realMapOfComplexPairMap (scaledExpChart p α β)) (G y)) (complexSecondDeriv (c.tubeModelPotentialOnRealFourSpace L D) (complexPairToRealFourSpace (scaledExpChart p α β (realFourSpaceToComplexPair (G y))))) := by
  have := ((Fact.out : LogAbsDetFDerivPullbackProperties).complexSecondDeriv_pullbackPotential (c.tubeModelPotential (scaleParameter c L) D) (scaledExpChart p α β) 1 (realFourSpaceToComplexPair (G y)) (h.isHolomorphicWithSignAt_one_scaledExpChart _) (h.isSmoothNear_tubeModelPotential_of_mem_unitBall hy)).2.1
  rw [complexPairToRealFourSpace_realFourSpaceToComplexPair] at this
  exact this

lemma adjointConj_gluedMetricOperator_sub_eq (h : ScaledTubeChartData c L D p α β G PhE εG CM) {y : RealFourSpace} (hy : y ∈ ball (0 : RealFourSpace) 1)
    (hdG : (fderiv ℝ G y).IsInvertible) (hB : (complexLinearPart (fderiv ℝ G y).inverse).IsInvertible) :
    adjointConj (fderiv ℝ (realMapOfComplexPairMap (faceChart D ∘ scaledExpChart (tubeCoordChange c.parameters D p) α β)) y) (c.gluedMetricOperator L (realMapOfComplexPairMap (faceChart D ∘ scaledExpChart (tubeCoordChange c.parameters D p) α β) y)) -
      complexSecondDeriv (volumeFormPullback (c.potential (scaleParameter c L)) (faceChart D ∘ scaledExpChart (tubeCoordChange c.parameters D p) α β) ∘ realFourSpaceToComplexPair) y =
      c.modelBlendWeight L D (realMapOfComplexPairMap (faceChart D ∘ scaledExpChart (tubeCoordChange c.parameters D p) α β) y) •
        (adjointConj (complexLinearPart (fderiv ℝ G y).inverse).inverse (complexSecondDeriv (volumeFormPullback (c.tubeModelPotential (scaleParameter c L) D) (scaledExpChart p α β) ∘ realFourSpaceToComplexPair) (G y)) -
          complexSecondDeriv (volumeFormPullback (c.potential (scaleParameter c L)) (faceChart D ∘ scaledExpChart (tubeCoordChange c.parameters D p) α β) ∘ realFourSpaceToComplexPair) y) := by
  obtain ⟨eT, hT⟩ := (h.isSmoothNear_tubeChart_and_fderiv_isInvertible hy).2
  obtain ⟨-, ⟨eS, hS⟩, hSJ⟩ := h.isSmoothNear_scaledExpChart_and_complexLinear (G y)
  obtain ⟨eG, hG⟩ := hdG
  obtain ⟨eB, hBe⟩ := hB
  have hc := h.fderiv_chart_eq_comp hy
  rw [← hT, ← hS, ← hG] at hc
  rw [← hS] at hSJ
  rw [h.gluedMetricOperator_chart_eq hy, h.complexSecondDeriv_pullbackPotential_chart_eq hy, h.complexSecondDeriv_pullbackPotential_scaledExpChart_eq hy, adjointConj_add, adjointConj_smul, adjointConj_sub, ← hT, ← hS, ← hG]
  rw [← hG] at hBe
  rw [adjointConj_holomorphic_complexLinearPart_inverse eT eS eG eB _ hc (h.complexStructureCLM_comp_fderiv_chart_comm hy) hSJ hBe.symm]
  abel

lemma gluedLogVolume_sub_potentialLogVolume_eq (h : ScaledTubeChartData c L D p α β G PhE εG CM) {y : RealFourSpace} (hy : y ∈ ball (0 : RealFourSpace) 1)
    (hP1 : complexSecondDeriv (c.potentialOnRealFourSpace L) (realMapOfComplexPairMap (faceChart D ∘ scaledExpChart (tubeCoordChange c.parameters D p) α β) y) ∈ posDefComplexLinearOperators)
    (hpos₂ : complexSecondDeriv (c.tubeModelPotentialOnRealFourSpace L D) (complexPairToRealFourSpace (scaledExpChart p α β (realFourSpaceToComplexPair (G y)))) ∈ posDefComplexLinearOperators) :
    c.gluedLogVolume L (realMapOfComplexPairMap (faceChart D ∘ scaledExpChart (tubeCoordChange c.parameters D p) α β) y) -
      potentialLogVolume (volumeFormPullback (c.potential (scaleParameter c L)) (faceChart D ∘ scaledExpChart (tubeCoordChange c.parameters D p) α β) ∘ realFourSpaceToComplexPair) y =
      c.modelBlendWeight L D (realMapOfComplexPairMap (faceChart D ∘ scaledExpChart (tubeCoordChange c.parameters D p) α β) y) *
        (potentialLogVolume (volumeFormPullback (c.tubeModelPotential (scaleParameter c L) D) (scaledExpChart p α β) ∘ realFourSpaceToComplexPair) (G y) -
          potentialLogVolume (volumeFormPullback (c.potential (scaleParameter c L)) (faceChart D ∘ scaledExpChart (tubeCoordChange c.parameters D p) α β) ∘ realFourSpaceToComplexPair) y) := by
  have hsm : IsSmoothNear (c.potential (scaleParameter c L)) ((faceChart D ∘ scaledExpChart (tubeCoordChange c.parameters D p) α β) (realFourSpaceToComplexPair y)) := by
    rw [h.faceChart_comp_scaledExpChart_eq_tubeChart y hy]; exact h.isSmoothNear_potential _ (h.complexSecondDeriv_coercive_and_mem_deepLocus _ (h.apply_mem_ball_two hy)).2.2.1
  have e1 := ((Fact.out : LogAbsDetFDerivPullbackProperties).complexSecondDeriv_pullbackPotential (c.potential (scaleParameter c L)) _ 1 (realFourSpaceToComplexPair y) (h.isHolomorphicWithSignAt_faceChart_comp y hy) hsm).2.2.2.2 hP1
  rw [complexPairToRealFourSpace_realFourSpaceToComplexPair] at e1
  have e2 := ((Fact.out : LogAbsDetFDerivPullbackProperties).complexSecondDeriv_pullbackPotential (c.tubeModelPotential (scaleParameter c L) D) (scaledExpChart p α β) 1 (realFourSpaceToComplexPair (G y)) (h.isHolomorphicWithSignAt_one_scaledExpChart _)
    (h.isSmoothNear_tubeModelPotential_of_mem_unitBall hy)).2.2.2.2 hpos₂
  rw [complexPairToRealFourSpace_realFourSpaceToComplexPair] at e2
  rw [h.gluedLogVolume_chart_eq hy, e1, e2]
  have e3 : potentialLogVolume (c.potentialOnRealFourSpace L) (realMapOfComplexPairMap (faceChart D ∘ scaledExpChart (tubeCoordChange c.parameters D p) α β) y) =
      potentialLogVolume (c.potential (scaleParameter c L) ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace ((faceChart D ∘ scaledExpChart (tubeCoordChange c.parameters D p) α β) (realFourSpaceToComplexPair y))) := rfl
  have e4 : potentialLogVolume (c.tubeModelPotentialOnRealFourSpace L D) (complexPairToRealFourSpace (scaledExpChart p α β (realFourSpaceToComplexPair (G y)))) =
      potentialLogVolume (c.tubeModelPotential (scaleParameter c L) D ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (scaledExpChart p α β (realFourSpaceToComplexPair (G y)))) := rfl
  rw [e3, e4]; ring

lemma pullbackPotential_chart_eq_add_log_abs_det (h : ScaledTubeChartData c L D p α β G PhE εG CM) {y : RealFourSpace} (hy : y ∈ ball (0 : RealFourSpace) 1)
    (hdG : (fderiv ℝ G y).IsInvertible) :
    volumeFormPullback (c.potential (scaleParameter c L)) (faceChart D ∘ scaledExpChart (tubeCoordChange c.parameters D p) α β) (realFourSpaceToComplexPair y) =
      (volumeFormPullback (c.tubeModelPotential (scaleParameter c L) D) (scaledExpChart p α β) ∘ realFourSpaceToComplexPair) (G y) + Real.log |(fderiv ℝ G y).det| := by
  have hdet := (Fact.out : LogAbsDetFDerivPullbackProperties).det_fderiv_real_eq_det_fderiv
  have hT := (h.isSmoothNear_tubeChart_and_fderiv_isInvertible hy).2
  have hS := (h.isSmoothNear_scaledExpChart_and_complexLinear (G y)).2.1
  have e1 : Real.log |(fderiv ℝ (realMapOfComplexPairMap (tubeChart c.parameters D)) (complexPairToRealFourSpace (scaledExpChart p α β (realFourSpaceToComplexPair (G y))))).det| =
      logAbsDetFDeriv (tubeChart c.parameters D) (scaledExpChart p α β (realFourSpaceToComplexPair (G y))) := by
    unfold logAbsDetFDeriv; rw [hdet, realFourSpaceToComplexPair_complexPairToRealFourSpace]
  have e2 : Real.log |(fderiv ℝ (realMapOfComplexPairMap (scaledExpChart p α β)) (G y)).det| = logAbsDetFDeriv (scaledExpChart p α β) (realFourSpaceToComplexPair (G y)) := by
    unfold logAbsDetFDeriv; rw [hdet]
  have key : Real.log |(fderiv ℝ (realMapOfComplexPairMap (faceChart D ∘ scaledExpChart (tubeCoordChange c.parameters D p) α β)) y).det| =
      logAbsDetFDeriv (tubeChart c.parameters D) (scaledExpChart p α β (realFourSpaceToComplexPair (G y))) + logAbsDetFDeriv (scaledExpChart p α β) (realFourSpaceToComplexPair (G y)) + Real.log |(fderiv ℝ G y).det| := by
    rw [h.fderiv_chart_eq_comp hy, log_abs_det_comp_comp _ _ _ (det_ne_zero_of_isInvertible hT) (det_ne_zero_of_isInvertible hS)
      (det_ne_zero_of_isInvertible hdG), e1, e2]
  have hl : logAbsDetFDeriv (faceChart D ∘ scaledExpChart (tubeCoordChange c.parameters D p) α β) (realFourSpaceToComplexPair y) =
      Real.log |(fderiv ℝ (realMapOfComplexPairMap (faceChart D ∘ scaledExpChart (tubeCoordChange c.parameters D p) α β)) y).det| := by
    unfold logAbsDetFDeriv; rw [hdet]
  have hmi := h.pullbackPotential_tubeChart_eq_tubeModelPotential _ (h.scaledExpChart_mem_deepLocus hy) (h.complexSecondDeriv_coercive_and_mem_deepLocus _ (h.apply_mem_ball_two hy)).2.2.2.1
  unfold volumeFormPullback at hmi ⊢
  simp only [Function.comp_apply]
  have hq : faceChart D (scaledExpChart (tubeCoordChange c.parameters D p) α β (realFourSpaceToComplexPair y)) = tubeChart c.parameters D (scaledExpChart p α β (realFourSpaceToComplexPair (G y))) := h.faceChart_comp_scaledExpChart_eq_tubeChart y hy
  rw [hl, key, hq, ← hmi]
  ring

end ScaledTubeChartData

end MonopoleEquations.TubeChartEstimates
