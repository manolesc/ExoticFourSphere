import MonopoleEquations.ControlledCharts.NearIdentityPullbackBounds
open scoped ContDiff Topology Real RealInnerProductSpace Nat
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.TubeChartEstimates
open MonopoleEquations MonopoleEquations.BubbleGluing

namespace ScaledTubeChartData
variable [Fact OrthogonalComplexStructureFacts] [Fact HolomorphicMapCalculus] [Fact LogAbsDetFDerivPullbackProperties] [Fact ComplexSecondDerivCalculus] [Fact MultiplicityCalculus]
variable {c : ConstantChoice} {L : ℝ} {D : TubeFace} {p : ComplexTwoSpace} {α β : ℝ} {G PhE : RealFourSpace → RealFourSpace} {εG CM : ℝ}

lemma lengthOffset_add_depth_le_prod (c : ConstantChoice) (u : ComplexTwoSpace) (D : TubeFace) (hA : 1 ≤ c.lengthOffset) (hl : ∀ E, 0 ≤ c.depth E u) :
    c.lengthOffset + c.depth D u ≤ ∏ E, (c.lengthOffset + c.depth E u) := by
  rw [← Finset.mul_prod_erase Finset.univ (fun E => c.lengthOffset + c.depth E u) (Finset.mem_univ D)]
  have h1 : 1 ≤ ∏ E ∈ Finset.univ.erase D, (c.lengthOffset + c.depth E u) := by
    have := Finset.prod_le_prod (s := Finset.univ.erase D) (f := fun _ => (1 : ℝ))
      (g := fun E => c.lengthOffset + c.depth E u) (fun _ _ => zero_le_one) (fun E _ => by linarith [hl E])
    simpa using this
  have h2 : 0 ≤ c.lengthOffset + c.depth D u := by linarith [hl D]
  nlinarith

theorem isControlledHolomorphicChart (h : ScaledTubeChartData c L D p α β G PhE εG CM) {ε₀ CN : ℝ} (hN : NearIdentityPullbackBounds CM ε₀ CN) (hε : εG ≤ ε₀) {W : ℝ}
    (hW0 : 0 ≤ W) (hW : IsSmoothWithDerivBound 12 (ball 0 1) (fun y => c.modelBlendWeight L D (realMapOfComplexPairMap (faceChart D ∘ scaledExpChart (tubeCoordChange c.parameters D p) α β) y)) W) :
    IsControlledHolomorphicChart c L (tubeChart c.parameters D p) (faceChart D ∘ scaledExpChart (tubeCoordChange c.parameters D p) α β) (max CN (12 ! * 2 ^ 12 * CM + 2 * CM + 3))
      (CN * εG * W) := by
  set Φ := faceChart D ∘ scaledExpChart (tubeCoordChange c.parameters D p) α β with hΦ
  set um := volumeFormPullback (c.tubeModelPotential (scaleParameter c L) D) (scaledExpChart p α β) ∘ realFourSpaceToComplexPair with hum
  set b := fun y => c.modelBlendWeight L D (realMapOfComplexPairMap Φ y) with hb
  set C := max CN (12 ! * 2 ^ 12 * CM + 2 * CM + 3) with hC
  have hCN : CN ≤ C := le_max_left _ _
  have hCK : 12 ! * 2 ^ 12 * CM + 2 * CM + 3 ≤ C := le_max_right _ _
  have hCN1 : 1 ≤ CN := hN.2.1
  have hC3 : 3 ≤ C := by
    have : 0 ≤ 12 ! * 2 ^ 12 * CM + 2 * CM := by have := h.one_le_bound; positivity
    linarith
  have hpos2 : ∀ x ∈ ball (0 : RealFourSpace) 2, ∀ v, CM⁻¹ * ‖v‖ ^ 2 ≤ ⟪complexSecondDeriv um x v, v⟫ := fun x hx => (h.complexSecondDeriv_coercive_and_mem_deepLocus x hx).1
  obtain ⟨hv, hvp, hθ, hH, hf⟩ := hN.2.2 um b G εG W h.correctionBound_nonneg hε hW0 h.isSmoothWithDerivBound_pullbackPotential hpos2 h.isSmoothWithDerivBound_correction_sub_id (fun y hy => h.apply_mem_ball_two hy) hW
  set vN : RealFourSpace → ℝ := fun y => um (G y) + Real.log |(fderiv ℝ G y).det| with hvN
  have hpb : ∀ y ∈ ball (0 : RealFourSpace) 1, (volumeFormPullback (c.potential (scaleParameter c L)) Φ ∘ realFourSpaceToComplexPair) y = vN y := fun y hy =>
    h.pullbackPotential_chart_eq_add_log_abs_det hy (hvp y hy).2.1
  have hev : ∀ x ∈ ball (0 : RealFourSpace) 1, volumeFormPullback (c.potential (scaleParameter c L)) Φ ∘ realFourSpaceToComplexPair =ᶠ[𝓝 x] vN := fun x hx => by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy using hpb y hy
  have hlevEq : ∀ x ∈ ball (0 : RealFourSpace) 1, complexSecondDeriv (volumeFormPullback (c.potential (scaleParameter c L)) Φ ∘ realFourSpaceToComplexPair) =ᶠ[𝓝 x] complexSecondDeriv vN := fun x hx =>
    (Fact.out : ComplexSecondDerivCalculus).complexSecondDeriv_congr_eventuallyEq (hev x hx)
  have hHPv : ∀ y ∈ ball (0 : RealFourSpace) 1, complexSecondDeriv vN y ∈ posDefComplexLinearOperators := by
    intro y hy
    refine ((Fact.out : LogAbsDetFDerivPullbackProperties).mem_posDefComplexLinearOperators_iff vN y (hv y hy).1).1.1 (fun z hz => ?_)
    have := (hvp y hy).1 z
    have : 0 < CN⁻¹ * ‖z‖ ^ 2 := by have := norm_pos_iff.2 hz; positivity
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := h.faceChart_comp_scaledExpChart_eq_tubeChart 0 (mem_ball_self one_pos)
    rw [realFourSpaceToComplexPair_zero, h.correction_apply_zero, realFourSpaceToComplexPair_zero, scaledExpChart_zero] at this
    exact this
  · intro x hx
    refine ⟨?_, ?_, ?_⟩
    · rcases h.isHolomorphicWithSignAt_faceChart_comp x hx with ⟨-, han, -⟩ | ⟨h1, -⟩
      · exact han
      · norm_num at h1
    · rcases h.isHolomorphicWithSignAt_faceChart_comp x hx with ⟨-, -, hj⟩ | ⟨h1, -⟩
      · exact hj
      · norm_num at h1
    · rw [hΦ, h.faceChart_comp_scaledExpChart_eq_tubeChart x hx]; exact (h.complexSecondDeriv_coercive_and_mem_deepLocus _ (h.apply_mem_ball_two hx)).2.2.1
  · intro x hx
    refine ⟨isSmoothNear_of_eventuallyEq (hev x hx) (hv x hx).1, fun j hj => ?_⟩
    rw [((hev x hx).iteratedFDeriv ℝ j).self_of_nhds]
    exact ((hv x hx).2 j hj).trans hCN
  · intro x hx v
    rw [(hlevEq x hx).self_of_nhds]
    have h1 := (hvp x hx).1 v
    have h2 : C⁻¹ ≤ CN⁻¹ := inv_anti₀ (by linarith) hCN
    have h3 : C⁻¹ * ‖v‖ ^ 2 ≤ CN⁻¹ * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right h2 (by positivity)
    linarith
  · intro E x hx
    obtain ⟨h1, h2, h3⟩ := h.logDepth_comp_chart_bounds E hx
    exact ⟨h1, h2, fun j hj => (h3 j hj).trans (by linarith)⟩
  · obtain ⟨n, hn, hnle⟩ := h.exists_multiplicityLe_chart
    refine ⟨n, hn, ?_⟩
    have hpD := (h.depth_tubeChart p h.mem_deepLocus).1
    have hl : ∀ E, 0 ≤ c.depth E (tubeChart c.parameters D p) := by
      intro E
      obtain ⟨hD', hN', hO'⟩ := h.depth_tubeChart p h.mem_deepLocus
      by_cases hED : E = D
      · subst hED; rw [hD']
        have := (h.complexSecondDeriv_coercive_and_mem_deepLocus 0 (mem_ball_self (by norm_num))).2.2.2.1
        rw [realFourSpaceToComplexPair_zero, scaledExpChart_zero] at this; linarith [h.terminalDepth_nonneg]
      · by_cases hEN : ∃ j, E = neighborFace D j
        · obtain ⟨j, rfl⟩ := hEN; rw [hN' j]; exact h.neighbourDepth_nonneg j _
        · push Not at hEN; rw [hO' E hED hEN]
    have hpr := lengthOffset_add_depth_le_prod c (tubeChart c.parameters D p) D h.one_le_lengthOffset hl
    rw [hpD] at hpr
    have hraw : 0 ≤ c.lengthOffset + tubeLogWeight c.initialDepth D p := by linarith [h.one_le_lengthOffset, hl D, hpD]
    calc (n : ℝ) ≤ 3 * (c.lengthOffset + tubeLogWeight c.initialDepth D p) := hnle
      _ ≤ C * (c.lengthOffset + tubeLogWeight c.initialDepth D p) := mul_le_mul_of_nonneg_right (by linarith) hraw
      _ ≤ C * ∏ E, (c.lengthOffset + c.depth E (tubeChart c.parameters D p)) := mul_le_mul_of_nonneg_left hpr (by linarith)
  · intro x hx
    dsimp only
    have hnb : ∀ᶠ y in 𝓝 x, y ∈ ball (0 : RealFourSpace) 1 ∧ complexSecondDeriv (volumeFormPullback (c.potential (scaleParameter c L)) Φ ∘ realFourSpaceToComplexPair) y = complexSecondDeriv vN y ∧
        (volumeFormPullback (c.potential (scaleParameter c L)) Φ ∘ realFourSpaceToComplexPair) y = vN y := by
      filter_upwards [isOpen_ball.mem_nhds hx, hlevEq x hx, hev x hx] with y hy h1 h2 using ⟨hy, h1, h2⟩
    have hTh : (fun y => (fderiv ℝ (realMapOfComplexPairMap Φ) y).inverse ∘L c.gluedStructureMap L (realMapOfComplexPairMap Φ y) ∘L fderiv ℝ (realMapOfComplexPairMap Φ) y - 1)
        =ᶠ[𝓝 x] fun y => b y • (complexLinearPart (fderiv ℝ G y).inverse ∘L fderiv ℝ G y - 1) := by
      filter_upwards [hnb] with y hy'
      exact h.conj_gluedStructureMap_sub_one_eq hy'.1 (hvp y hy'.1).2.1
    have hHH : (fun y => adjointConj (fderiv ℝ (realMapOfComplexPairMap Φ) y) (c.gluedMetricOperator L (realMapOfComplexPairMap Φ y)) - complexSecondDeriv (volumeFormPullback (c.potential (scaleParameter c L)) Φ ∘ realFourSpaceToComplexPair) y)
        =ᶠ[𝓝 x] fun y => b y • (adjointConj (complexLinearPart (fderiv ℝ G y).inverse).inverse (complexSecondDeriv um (G y)) - complexSecondDeriv vN y) := by
      filter_upwards [hnb] with y hy'
      obtain ⟨hy, hl, -⟩ := hy'
      rw [h.adjointConj_gluedMetricOperator_sub_eq hy (hvp y hy).2.1 (hvp y hy).2.2, hl]
    have hFF : (fun y => c.gluedLogVolume L (realMapOfComplexPairMap Φ y) - potentialLogVolume (volumeFormPullback (c.potential (scaleParameter c L)) Φ ∘ realFourSpaceToComplexPair) y)
        =ᶠ[𝓝 x] fun y => b y * (potentialLogVolume um (G y) - potentialLogVolume vN y) := by
      filter_upwards [hnb] with y hy'
      obtain ⟨hy, hl, hu⟩ := hy'
      have hP1 : complexSecondDeriv (c.potentialOnRealFourSpace L) (realMapOfComplexPairMap Φ y) ∈ posDefComplexLinearOperators := by
        have hsm : IsSmoothNear (c.potential (scaleParameter c L)) (Φ (realFourSpaceToComplexPair y)) := by
          rw [hΦ, h.faceChart_comp_scaledExpChart_eq_tubeChart y hy]; exact h.isSmoothNear_potential _ (h.complexSecondDeriv_coercive_and_mem_deepLocus _ (h.apply_mem_ball_two hy)).2.2.1
        have := ((Fact.out : LogAbsDetFDerivPullbackProperties).complexSecondDeriv_pullbackPotential (c.potential (scaleParameter c L)) Φ 1 (realFourSpaceToComplexPair y) (h.isHolomorphicWithSignAt_faceChart_comp y hy) hsm).2.2.2.1
        rw [complexPairToRealFourSpace_realFourSpaceToComplexPair] at this
        exact this.1 (hl ▸ hHPv y hy)
      have hpos₂ : complexSecondDeriv (c.tubeModelPotentialOnRealFourSpace L D) (complexPairToRealFourSpace (scaledExpChart p α β (realFourSpaceToComplexPair (G y)))) ∈ posDefComplexLinearOperators := by
        have := ((Fact.out : LogAbsDetFDerivPullbackProperties).complexSecondDeriv_pullbackPotential (c.tubeModelPotential (scaleParameter c L) D) (scaledExpChart p α β) 1 (realFourSpaceToComplexPair (G y)) (h.isHolomorphicWithSignAt_one_scaledExpChart _)
          (h.isSmoothNear_tubeModelPotential_of_mem_unitBall hy)).2.2.2.1
        rw [complexPairToRealFourSpace_realFourSpaceToComplexPair] at this
        refine this.1 (((Fact.out : LogAbsDetFDerivPullbackProperties).mem_posDefComplexLinearOperators_iff um (G y) (h.isSmoothWithDerivBound_pullbackPotential _ (h.apply_mem_ball_two hy)).1).1.1 (fun z hz => ?_))
        have h1 := (h.complexSecondDeriv_coercive_and_mem_deepLocus _ (h.apply_mem_ball_two hy)).1 z
        have : 0 < CM⁻¹ * ‖z‖ ^ 2 := by
          have := norm_pos_iff.2 hz; have : 0 < CM⁻¹ := inv_pos.2 (by linarith [h.one_le_bound]); positivity
        linarith
      rw [h.gluedLogVolume_sub_potentialLogVolume_eq hy hP1 hpos₂, potentialLogVolume_congr hu hl]
    have hsmθ : IsSmoothNear (fun y => b y • (complexLinearPart (fderiv ℝ G y).inverse ∘L fderiv ℝ G y - 1)) x := (hθ x hx).1
    have hsmH : IsSmoothNear (fun y => b y • (adjointConj (complexLinearPart (fderiv ℝ G y).inverse).inverse (complexSecondDeriv um (G y)) - complexSecondDeriv vN y)) x :=
      (hH x hx).1
    have hsmF : IsSmoothNear (fun y => b y * (potentialLogVolume um (G y) - potentialLogVolume vN y)) x := (hf x hx).1
    have hsmLev : IsSmoothNear (complexSecondDeriv vN) x := (Fact.out : ComplexSecondDerivCalculus).isSmoothNear_complexSecondDeriv (hv x hx).1
    have hsmPot : IsSmoothNear (potentialLogVolume vN) x := (((Fact.out : LogAbsDetFDerivPullbackProperties).mem_posDefComplexLinearOperators_iff vN x (hv x hx).1).2 (hHPv x hx)).2.2
    refine ⟨?_, ?_, ?_, fun j hj => ⟨?_, ?_, ?_⟩⟩
    · have e : (fun y => (fderiv ℝ (realMapOfComplexPairMap Φ) y).inverse ∘L c.gluedStructureMap L (realMapOfComplexPairMap Φ y) ∘L fderiv ℝ (realMapOfComplexPairMap Φ) y)
          =ᶠ[𝓝 x] fun y => b y • (complexLinearPart (fderiv ℝ G y).inverse ∘L fderiv ℝ G y - 1) + 1 := by
        filter_upwards [hTh] with y hy
        rw [← hy]; abel
      refine isSmoothNear_of_eventuallyEq e ?_
      filter_upwards [hsmθ] with y hy using hy.add contDiffAt_const
    · have e : (fun y => adjointConj (fderiv ℝ (realMapOfComplexPairMap Φ) y) (c.gluedMetricOperator L (realMapOfComplexPairMap Φ y)))
          =ᶠ[𝓝 x] fun y => b y • (adjointConj (complexLinearPart (fderiv ℝ G y).inverse).inverse (complexSecondDeriv um (G y)) - complexSecondDeriv vN y) + complexSecondDeriv vN y := by
        filter_upwards [hHH, hnb] with y hy hy'
        rw [← hy, hy'.2.1]; abel
      refine isSmoothNear_of_eventuallyEq e ?_
      filter_upwards [hsmH, hsmLev] with y h1 h2 using h1.add h2
    · have e : c.gluedLogVolume L ∘ realMapOfComplexPairMap Φ =ᶠ[𝓝 x] fun y => b y * (potentialLogVolume um (G y) - potentialLogVolume vN y) + potentialLogVolume vN y := by
        filter_upwards [hFF, hnb] with y hy hy'
        rw [← hy, ← potentialLogVolume_congr hy'.2.2 hy'.2.1]; simp
      refine isSmoothNear_of_eventuallyEq e ?_
      filter_upwards [hsmF, hsmPot] with y h1 h2 using h1.add h2
    · rw [(hTh.iteratedFDeriv ℝ j).self_of_nhds]; exact (hθ x hx).2 j hj
    · rw [(hHH.iteratedFDeriv ℝ j).self_of_nhds]; exact (hH x hx).2 j hj
    · rw [(hFF.iteratedFDeriv ℝ j).self_of_nhds]; exact (hf x hx).2 j hj

end ScaledTubeChartData

end MonopoleEquations.TubeChartEstimates
