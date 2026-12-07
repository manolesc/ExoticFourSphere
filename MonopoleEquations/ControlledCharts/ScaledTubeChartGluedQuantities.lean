import MonopoleEquations.ControlledCharts.ScaledTubeChartData
open scoped ContDiff Topology Real RealInnerProductSpace Nat
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.TubeChartEstimates
open MonopoleEquations MonopoleEquations.BubbleGluing

lemma sum_tubeFace_eq_of_forall_ne_eq_zero {M : Type*} [AddCommMonoid M] (f : TubeFace → M) (D : TubeFace) (hf : ∀ E, E ≠ D → f E = 0) :
    ∑ E, f E = f D :=
  Finset.sum_eq_single D (fun E _ hE => hf E hE) (fun h => absurd (Finset.mem_univ D) h)

namespace ScaledTubeChartData
variable [Fact OrthogonalComplexStructureFacts] [Fact HolomorphicMapCalculus] [Fact LogAbsDetFDerivPullbackProperties]
variable {c : ConstantChoice} {L : ℝ} {D : TubeFace} {p : ComplexTwoSpace} {α β : ℝ} {G PhE : RealFourSpace → RealFourSpace} {εG CM : ℝ}

lemma isSmoothNear_tubeChart_and_fderiv_isInvertible (h : ScaledTubeChartData c L D p α β G PhE εG CM) {y : RealFourSpace} (hy : y ∈ ball (0 : RealFourSpace) 1) :
    IsSmoothNear (realMapOfComplexPairMap (tubeChart c.parameters D)) (complexPairToRealFourSpace (scaledExpChart p α β (realFourSpaceToComplexPair (G y)))) ∧
      (fderiv ℝ (realMapOfComplexPairMap (tubeChart c.parameters D)) (complexPairToRealFourSpace (scaledExpChart p α β (realFourSpaceToComplexPair (G y))))).IsInvertible :=
  let hs := (Fact.out : LogAbsDetFDerivPullbackProperties).isSmoothNear_of_isSmoothLocalDiffeomorphAt (tubeChart c.parameters D) _ (h.isSmoothLocalDiffeomorphAt_tubeChart _ (h.mem_tubeDomain_of_mem_deepLocus _ (h.scaledExpChart_mem_deepLocus hy)))
  ⟨hs.2.1, hs.2.2⟩

lemma isHolomorphicWithSignAt_one_scaledExpChart (h : ScaledTubeChartData c L D p α β G PhE εG CM) (ξ : ComplexTwoSpace) : IsHolomorphicWithSignAt (scaledExpChart p α β) 1 ξ :=
  isHolomorphicWithSignAt_scaledExpChart p α β ξ h.basePoint_fst_ne_zero h.alpha_pos.ne' h.beta_pos.ne'

lemma isSmoothNear_scaledExpChart_and_complexLinear (h : ScaledTubeChartData c L D p α β G PhE εG CM) (x : RealFourSpace) :
    IsSmoothNear (realMapOfComplexPairMap (scaledExpChart p α β)) x ∧ (fderiv ℝ (realMapOfComplexPairMap (scaledExpChart p α β)) x).IsInvertible ∧
      complexStructureCLM ∘L fderiv ℝ (realMapOfComplexPairMap (scaledExpChart p α β)) x = fderiv ℝ (realMapOfComplexPairMap (scaledExpChart p α β)) x ∘L complexStructureCLM := by
  have hh := (Fact.out : LogAbsDetFDerivPullbackProperties).isSmoothLocalDiffeomorphAt_of_isHolomorphicWithSignAt (scaledExpChart p α β) 1 (realFourSpaceToComplexPair x) (h.isHolomorphicWithSignAt_one_scaledExpChart _)
  have hs := (Fact.out : LogAbsDetFDerivPullbackProperties).isSmoothNear_of_isSmoothLocalDiffeomorphAt (scaledExpChart p α β) (realFourSpaceToComplexPair x) hh.1
  rw [complexPairToRealFourSpace_realFourSpaceToComplexPair] at hs hh
  exact ⟨hs.2.1, hs.2.2, (complexLinearPart_eq_self_iff _).1 (hh.2.2.2 rfl).2⟩

lemma complexStructureCLM_comp_fderiv_chart_comm (h : ScaledTubeChartData c L D p α β G PhE εG CM) {y : RealFourSpace} (hy : y ∈ ball (0 : RealFourSpace) 1) :
    complexStructureCLM ∘L fderiv ℝ (realMapOfComplexPairMap (faceChart D ∘ scaledExpChart (tubeCoordChange c.parameters D p) α β)) y =
      fderiv ℝ (realMapOfComplexPairMap (faceChart D ∘ scaledExpChart (tubeCoordChange c.parameters D p) α β)) y ∘L complexStructureCLM := by
  have hh := (Fact.out : LogAbsDetFDerivPullbackProperties).isSmoothLocalDiffeomorphAt_of_isHolomorphicWithSignAt _ 1 (realFourSpaceToComplexPair y) (h.isHolomorphicWithSignAt_faceChart_comp y hy)
  rw [complexPairToRealFourSpace_realFourSpaceToComplexPair] at hh
  exact (complexLinearPart_eq_self_iff _).1 (hh.2.2.2 rfl).2

lemma realMap_chart_eventuallyEq_comp_correction (h : ScaledTubeChartData c L D p α β G PhE εG CM) {y : RealFourSpace} (hy : y ∈ ball (0 : RealFourSpace) 1) :
    realMapOfComplexPairMap (faceChart D ∘ scaledExpChart (tubeCoordChange c.parameters D p) α β) =ᶠ[𝓝 y]
      realMapOfComplexPairMap (tubeChart c.parameters D) ∘ realMapOfComplexPairMap (scaledExpChart p α β) ∘ G := by
  filter_upwards [isOpen_ball.mem_nhds hy] with z hz
  show complexPairToRealFourSpace ((faceChart D ∘ scaledExpChart (tubeCoordChange c.parameters D p) α β) (realFourSpaceToComplexPair z)) = complexPairToRealFourSpace (tubeChart c.parameters D (realFourSpaceToComplexPair (complexPairToRealFourSpace (scaledExpChart p α β (realFourSpaceToComplexPair (G z))))))
  rw [realFourSpaceToComplexPair_complexPairToRealFourSpace, h.faceChart_comp_scaledExpChart_eq_tubeChart z hz]

lemma fderiv_chart_eq_comp (h : ScaledTubeChartData c L D p α β G PhE εG CM) {y : RealFourSpace} (hy : y ∈ ball (0 : RealFourSpace) 1) :
    fderiv ℝ (realMapOfComplexPairMap (faceChart D ∘ scaledExpChart (tubeCoordChange c.parameters D p) α β)) y =
      fderiv ℝ (realMapOfComplexPairMap (tubeChart c.parameters D)) (complexPairToRealFourSpace (scaledExpChart p α β (realFourSpaceToComplexPair (G y)))) ∘L
        fderiv ℝ (realMapOfComplexPairMap (scaledExpChart p α β)) (G y) ∘L fderiv ℝ G y := by
  rw [(h.realMap_chart_eventuallyEq_comp_correction hy).fderiv_eq]
  have hG : DifferentiableAt ℝ G y := (h.contDiffAt_correction hy).differentiableAt (by simp)
  have hS : DifferentiableAt ℝ (realMapOfComplexPairMap (scaledExpChart p α β)) (G y) :=
    (h.isSmoothNear_scaledExpChart_and_complexLinear (G y)).1.self_of_nhds.differentiableAt (by simp)
  have hT : DifferentiableAt ℝ (realMapOfComplexPairMap (tubeChart c.parameters D)) (realMapOfComplexPairMap (scaledExpChart p α β) (G y)) :=
    (h.isSmoothNear_tubeChart_and_fderiv_isInvertible hy).1.self_of_nhds.differentiableAt (by simp)
  rw [fderiv_comp y hT (hS.comp y hG), fderiv_comp y hS hG]
  rfl

lemma realFourSpaceToComplexPair_chart_eq_tubeChart (h : ScaledTubeChartData c L D p α β G PhE εG CM) {y : RealFourSpace} (hy : y ∈ ball (0 : RealFourSpace) 1) :
    realFourSpaceToComplexPair (realMapOfComplexPairMap (faceChart D ∘ scaledExpChart (tubeCoordChange c.parameters D p) α β) y) = tubeChart c.parameters D (scaledExpChart p α β (realFourSpaceToComplexPair (G y))) := by
  rw [realMapOfComplexPairMap_apply, realFourSpaceToComplexPair_complexPairToRealFourSpace, h.faceChart_comp_scaledExpChart_eq_tubeChart y hy]

lemma neighbourDepth_scaledExpChart_lt_exp (h : ScaledTubeChartData c L D p α β G PhE εG CM) {x : RealFourSpace} (hx : x ∈ ball (0 : RealFourSpace) 2) (j : Fin 3) :
    c.neighbourDepth D j (scaledExpChart p α β (realFourSpaceToComplexPair x)).2 < Real.exp CM := by
  have h1 := (h.isSmoothWithDerivBound_log_neighbourDepth j x hx).2 0 (by norm_num)
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1
  have hpos : 0 < c.lengthOffset + c.neighbourDepth D j (scaledExpChart p α β (realFourSpaceToComplexPair x)).2 := by linarith [h.one_le_lengthOffset, h.neighbourDepth_nonneg j (scaledExpChart p α β (realFourSpaceToComplexPair x)).2]
  have h2 : Real.log (c.lengthOffset + c.neighbourDepth D j (scaledExpChart p α β (realFourSpaceToComplexPair x)).2) ≤ CM := (le_abs_self _).trans h1
  have h3 := Real.exp_le_exp.2 h2
  rw [Real.exp_log hpos] at h3
  linarith [h.one_le_lengthOffset]

lemma modelBlendWeight_chart_eq_zero_of_ne (h : ScaledTubeChartData c L D p α β G PhE εG CM) {y : RealFourSpace} (hy : y ∈ ball (0 : RealFourSpace) 1) (E : TubeFace)
    (hE : E ≠ D) : c.modelBlendWeight L E (realMapOfComplexPairMap (faceChart D ∘ scaledExpChart (tubeCoordChange c.parameters D p) α β) y) = 0 := by
  unfold ConstantChoice.modelBlendWeight
  rw [h.realFourSpaceToComplexPair_chart_eq_tubeChart hy]
  have hb : 0 < errorZoneDepth L := by linarith [Real.exp_pos CM, h.exp_bound_le_two_mul_errorZoneDepth]
  have hlam : c.depth E (tubeChart c.parameters D (scaledExpChart p α β (realFourSpaceToComplexPair (G y)))) < 2 * errorZoneDepth L := by
    obtain ⟨-, hn, ho⟩ := h.depth_tubeChart _ (h.scaledExpChart_mem_deepLocus hy)
    by_cases hj : ∃ j, E = neighborFace D j
    · obtain ⟨j, rfl⟩ := hj
      rw [hn j]; linarith [h.neighbourDepth_scaledExpChart_lt_exp (h.apply_mem_ball_two hy) j, h.exp_bound_le_two_mul_errorZoneDepth]
    · push Not at hj
      rw [ho E hE hj]; linarith
  apply Real.smoothTransition.zero_of_nonpos
  rw [sub_nonpos, div_le_iff₀ hb]; linarith

lemma tubeChartInv_chart_eq (h : ScaledTubeChartData c L D p α β G PhE εG CM) {y : RealFourSpace} (hy : y ∈ ball (0 : RealFourSpace) 1) :
    tubeChartInv c.parameters D (realFourSpaceToComplexPair (realMapOfComplexPairMap (faceChart D ∘ scaledExpChart (tubeCoordChange c.parameters D p) α β) y)) = scaledExpChart p α β (realFourSpaceToComplexPair (G y)) := by
  rw [h.realFourSpaceToComplexPair_chart_eq_tubeChart hy]
  have hq := h.mem_tubeDomain_of_mem_deepLocus _ (h.scaledExpChart_mem_deepLocus hy)
  have hex : ∃ q ∈ tubeDomain c.parameters D, tubeChart c.parameters D q = tubeChart c.parameters D (scaledExpChart p α β (realFourSpaceToComplexPair (G y))) := ⟨_, hq, rfl⟩
  unfold tubeChartInv
  rw [dif_pos hex]
  exact h.injOn_tubeChart hex.choose_spec.1 hq hex.choose_spec.2

lemma gluedStructureMap_chart_eq (h : ScaledTubeChartData c L D p α β G PhE εG CM) {y : RealFourSpace} (hy : y ∈ ball (0 : RealFourSpace) 1) :
    c.gluedStructureMap L (realMapOfComplexPairMap (faceChart D ∘ scaledExpChart (tubeCoordChange c.parameters D p) α β) y) =
      1 + c.modelBlendWeight L D (realMapOfComplexPairMap (faceChart D ∘ scaledExpChart (tubeCoordChange c.parameters D p) α β) y) •
        (complexLinearPart (fderiv ℝ (realMapOfComplexPairMap (tubeChart c.parameters D)) (complexPairToRealFourSpace (scaledExpChart p α β (realFourSpaceToComplexPair (G y))))) ∘L
          (fderiv ℝ (realMapOfComplexPairMap (tubeChart c.parameters D)) (complexPairToRealFourSpace (scaledExpChart p α β (realFourSpaceToComplexPair (G y))))).inverse - 1) := by
  unfold ConstantChoice.gluedStructureMap
  rw [sum_tubeFace_eq_of_forall_ne_eq_zero _ D (fun E hE => by rw [h.modelBlendWeight_chart_eq_zero_of_ne hy E hE, zero_smul])]
  unfold tubeChartFDeriv
  rw [h.tubeChartInv_chart_eq hy]

lemma gluedMetricOperator_chart_eq (h : ScaledTubeChartData c L D p α β G PhE εG CM) {y : RealFourSpace} (hy : y ∈ ball (0 : RealFourSpace) 1) :
    c.gluedMetricOperator L (realMapOfComplexPairMap (faceChart D ∘ scaledExpChart (tubeCoordChange c.parameters D p) α β) y) =
      complexSecondDeriv (c.potentialOnRealFourSpace L) (realMapOfComplexPairMap (faceChart D ∘ scaledExpChart (tubeCoordChange c.parameters D p) α β) y) +
      c.modelBlendWeight L D (realMapOfComplexPairMap (faceChart D ∘ scaledExpChart (tubeCoordChange c.parameters D p) α β) y) •
        (adjointConj (complexLinearPart (fderiv ℝ (realMapOfComplexPairMap (tubeChart c.parameters D)) (complexPairToRealFourSpace (scaledExpChart p α β (realFourSpaceToComplexPair (G y)))))).inverse
          (complexSecondDeriv (c.tubeModelPotentialOnRealFourSpace L D) (complexPairToRealFourSpace (scaledExpChart p α β (realFourSpaceToComplexPair (G y))))) -
          complexSecondDeriv (c.potentialOnRealFourSpace L) (realMapOfComplexPairMap (faceChart D ∘ scaledExpChart (tubeCoordChange c.parameters D p) α β) y)) := by
  unfold ConstantChoice.gluedMetricOperator
  rw [sum_tubeFace_eq_of_forall_ne_eq_zero _ D (fun E hE => by rw [h.modelBlendWeight_chart_eq_zero_of_ne hy E hE, zero_smul])]
  unfold ConstantChoice.tubeMetricOperator tubeChartFDeriv
  rw [h.tubeChartInv_chart_eq hy]

lemma gluedLogVolume_chart_eq (h : ScaledTubeChartData c L D p α β G PhE εG CM) {y : RealFourSpace} (hy : y ∈ ball (0 : RealFourSpace) 1) :
    c.gluedLogVolume L (realMapOfComplexPairMap (faceChart D ∘ scaledExpChart (tubeCoordChange c.parameters D p) α β) y) =
      potentialLogVolume (c.potentialOnRealFourSpace L) (realMapOfComplexPairMap (faceChart D ∘ scaledExpChart (tubeCoordChange c.parameters D p) α β) y) +
      c.modelBlendWeight L D (realMapOfComplexPairMap (faceChart D ∘ scaledExpChart (tubeCoordChange c.parameters D p) α β) y) *
        (potentialLogVolume (c.tubeModelPotentialOnRealFourSpace L D) (complexPairToRealFourSpace (scaledExpChart p α β (realFourSpaceToComplexPair (G y)))) -
          potentialLogVolume (c.potentialOnRealFourSpace L) (realMapOfComplexPairMap (faceChart D ∘ scaledExpChart (tubeCoordChange c.parameters D p) α β) y)) := by
  unfold ConstantChoice.gluedLogVolume
  rw [sum_tubeFace_eq_of_forall_ne_eq_zero _ D (fun E hE => by rw [h.modelBlendWeight_chart_eq_zero_of_ne hy E hE, zero_mul])]
  rw [h.tubeChartInv_chart_eq hy]

end ScaledTubeChartData

end MonopoleEquations.TubeChartEstimates
