import MonopoleEquations.ControlledCharts.ControlledChartAtOrigin
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.GluedMetricOperatorSmoothness
open MonopoleEquations.BubbleGluing

section
variable [Fact OrthogonalComplexStructureFacts]

theorem realFourSpaceToComplexPair_complexPairToRealFourSpace (u : ComplexTwoSpace) : realFourSpaceToComplexPair (complexPairToRealFourSpace u) = u := by
  obtain ⟨Le, h1, h2⟩ := (Fact.out : OrthogonalComplexStructureFacts).exists_continuousLinearEquiv_complexPair
  rw [← h1, ← h2]; exact Le.symm_apply_apply u

theorem complexPairToRealFourSpace_realFourSpaceToComplexPair (x : RealFourSpace) : complexPairToRealFourSpace (realFourSpaceToComplexPair x) = x := by
  obtain ⟨Le, h1, h2⟩ := (Fact.out : OrthogonalComplexStructureFacts).exists_continuousLinearEquiv_complexPair
  rw [← h1, ← h2]; exact Le.apply_symm_apply x

theorem contDiff_realFourSpaceToComplexPair : ContDiff ℝ ∞ realFourSpaceToComplexPair := by
  obtain ⟨Le, -, h2⟩ := (Fact.out : OrthogonalComplexStructureFacts).exists_continuousLinearEquiv_complexPair
  rw [← h2]; exact Le.symm.contDiff

theorem isSmoothNear_comp_realFourSpaceToComplexPair {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : ComplexTwoSpace → F} {x : RealFourSpace}
    (h : IsSmoothNear g (realFourSpaceToComplexPair x)) : IsSmoothNear (g ∘ realFourSpaceToComplexPair) x := by
  have hc : ContinuousAt realFourSpaceToComplexPair x := contDiff_realFourSpaceToComplexPair.continuous.continuousAt
  filter_upwards [hc.eventually h] with y hy
  exact hy.comp y contDiff_realFourSpaceToComplexPair.contDiffAt

theorem complexSecondDeriv_isSelfAdjoint_and_commute [Fact ComplexSecondDerivCalculus] {g : RealFourSpace → ℝ} {x : RealFourSpace} (h : IsSmoothNear g x) :
    IsSelfAdjoint (complexSecondDeriv g x) ∧ Commute complexStructureCLM (complexSecondDeriv g x) := by
  obtain ⟨h1, h2⟩ := (Fact.out : ComplexSecondDerivCalculus).complexSecondDeriv_selfAdjoint_complexLinear h
  exact ⟨isSelfAdjoint_of_inner_apply_eq h1, commute_complexStructureCLM_of_apply_complexStructure h2⟩

theorem tubeMetricOperator_isSelfAdjoint_and_commute [Fact ComplexSecondDerivCalculus] {c : ConstantChoice} {L : ℝ} {D : TubeFace} {x : RealFourSpace}
    (h : IsSmoothNear (c.tubeModelPotentialOnRealFourSpace L D) (complexPairToRealFourSpace (tubeChartInv c.parameters D (realFourSpaceToComplexPair x)))) :
    IsSelfAdjoint (c.tubeMetricOperator L D x) ∧ Commute complexStructureCLM (c.tubeMetricOperator L D x) := by
  obtain ⟨h1, h2⟩ := complexSecondDeriv_isSelfAdjoint_and_commute h
  exact ⟨isSelfAdjoint_adjointConj h1, commute_adjointConj (commute_inverse (commute_complexStructureCLM_complexLinearPart _)) h2⟩

theorem tubeChartInv_tubeChart {k : Parameters} {D : TubeFace} {p : ComplexTwoSpace} (hp : p ∈ tubeDomain k D) (hinj : InjOn (tubeChart k D) (tubeDomain k D)) :
    tubeChartInv k D (tubeChart k D p) = p := by
  have h : ∃ q ∈ tubeDomain k D, tubeChart k D q = tubeChart k D p := ⟨p, hp, rfl⟩
  rw [tubeChartInv, dif_pos h]
  exact hinj h.choose_spec.1 hp h.choose_spec.2

theorem gluedMetricOperator_isSelfAdjoint_and_commute [Fact ComplexSecondDerivCalculus] {c : ConstantChoice} {L : ℝ} {x : RealFourSpace}
    (hM : IsSmoothNear (c.potentialOnRealFourSpace L) x)
    (hT : ∀ D, c.modelBlendWeight L D x ≠ 0 → IsSmoothNear (c.tubeModelPotentialOnRealFourSpace L D) (complexPairToRealFourSpace (tubeChartInv c.parameters D (realFourSpaceToComplexPair x)))) :
    IsSelfAdjoint (c.gluedMetricOperator L x) ∧ Commute complexStructureCLM (c.gluedMetricOperator L x) := by
  obtain ⟨m1, m2⟩ := complexSecondDeriv_isSelfAdjoint_and_commute hM
  have hs : ∀ D, IsSelfAdjoint (c.modelBlendWeight L D x • (c.tubeMetricOperator L D x - complexSecondDeriv (c.potentialOnRealFourSpace L) x)) ∧
      Commute complexStructureCLM (c.modelBlendWeight L D x • (c.tubeMetricOperator L D x - complexSecondDeriv (c.potentialOnRealFourSpace L) x)) := by
    intro D
    by_cases hb : c.modelBlendWeight L D x = 0
    · rw [hb, zero_smul]; exact ⟨IsSelfAdjoint.zero _, Commute.zero_right _⟩
    · obtain ⟨d1, d2⟩ := tubeMetricOperator_isSelfAdjoint_and_commute (hT D hb)
      exact ⟨isSelfAdjoint_smul _ (d1.sub m1), (d2.sub_right m2).smul_right _⟩
  refine ⟨m1.add (isSelfAdjoint_sum _ fun D _ => (hs D).1), m2.add_right ?_⟩
  exact Commute.sum_right _ _ _ fun D _ => (hs D).2
end
end MonopoleEquations.GluedMetricOperatorSmoothness
