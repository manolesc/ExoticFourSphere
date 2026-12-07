import MonopoleEquations.ProductDecompositionDegree.PassiveEquationActionConstant
import MonopoleEquations.ProductDecompositionDegree.CentralUnitaryOfTrivialAction
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations

set_option maxHeartbeats 1600000 in
theorem gaugeScaleProperties_holds [Fact ContinuousExtensionProperties] [Fact LevelCompletionExtendsSmoothData] [Fact LevelCompletionGaugeRegularity] [Fact ScaledSystemValid] [Fact FibreAlgebraOperationsContinuousLinear]
    [Fact FibreAlgebraGaugeGroupProperties] [Fact BundleCocyclesOrthogonal] [Fact HasSmoothSectionCalculus] [Fact LocalOperatorsExist] [Fact UnitaryCentreAndAdjointKernel] [Fact ParallelSectionProperties] [Fact HasMetricConnectionCalculus]
    [Fact PassiveBlockFibreAlgebra] [Fact GeometricSystemCorrespondence] [Fact ComponentActionSplits] : ForallScalarCondition := by
  intro X _ _ _ _ _ _ _ 𝒜 hX r s s₁ V _ _ _ V₁ _ _ _ W _ _ _ S hS Y hY D hD
  have : ConnectedSpace X := hX
  obtain ⟨hAct, -⟩ := (Fact.out : ComponentActionSplits) X 𝒜 hX r s s₁ V V₁ W S hS Y hY D hD
  have hPv := hS.isSplitWithCircleFactor.isQuaternionicUnitary.1
  refine ⟨fun g hq hβ => ?_, fun p q hpq => ?_⟩
  · have hfix : ∀ x, (Y.configEquiv x).2.2 = 0 → S.realization.gaugeSystem.action S.time g x = x := by
      intro x hx
      have e := hAct g (Y.configEquiv x)
      change Y.configEquiv (S.realization.gaugeSystem.action S.time g (Y.configEquiv.symm (Y.configEquiv x))) = _ at e
      rw [ContinuousLinearEquiv.symm_apply_apply, hq, hβ, add_zero, hx, map_zero] at e
      apply Y.configEquiv.injective
      rw [e]
      exact Prod.ext rfl (Prod.ext rfl hx.symm)
    obtain ⟨w, hgw, c, hcu, hcAd, hwc⟩ := ConstantCentralGauge.exists_central_unitary_const_of_forall_act_eq_self hS hY g hfix
    obtain ⟨p, q, hpq⟩ := hS.isSplitWithCircleFactor.groupAction_eq_scalar_of_adjointAction_eq_one c hcu hcAd
    exact ⟨p, q, ConstantCentralGauge.passiveSpinorAction_eq_of_const hS hY hD g w hgw hwc p q hpq,
      ConstantCentralGauge.passiveEquationAction_eq_of_const hS hY hD g w hgw hwc p q hpq⟩
  · obtain ⟨θ, hcos, hsin⟩ := ConstantCentralGauge.exists_cos_sin_eq_of_sq_add_sq p q hpq
    have hgauge : S.bundle.IsGaugeTransformation fun _ _ => ConstantCentralGauge.factorCircle (r := r) S.circleFactor θ :=
      ⟨fun a => contDiffOn_const, fun a x _ => ConstantCentralGauge.factorCircle_mem_unitary _ _,
        fun a b x _ => ConstantCentralGauge.factorCircle_mul_comm _ _ _⟩
    obtain ⟨w, hw, hwc⟩ := ((Fact.out : GeometricSystemCorrespondence) X 𝒜 r s V S.jointRepresentation hPv S.bundle S.path S.realization.scaledSystem S.realization.isGeometric S.time).2.2.1 _ hgauge
    have hV : S.realization.scaledSystem.IsAdmissible := (Fact.out : ScaledSystemValid) X 𝒜 r s V S.jointRepresentation hPv S.bundle S.path S.realization.scaledSystem S.realization.isGeometric
    obtain ⟨hSV1, hSV2, -⟩ :=
      (Fact.out : LevelCompletionExtendsSmoothData) _ _ _ _ _ S.realization.scaledSystem hV 7 (by norm_num) _ _ S.realization.gaugeSystem S.realization.groupToAlgebra S.realization.isLevelCompletion
    obtain ⟨γ, hγ⟩ := hSV1 w hw
    obtain ⟨-, -, -, -, -, -, -, ⟨Lg, hLg⟩, -, -, -, -, -, -, hPr, -⟩ := (Fact.out : FibreAlgebraOperationsContinuousLinear) r s V S.jointRepresentation hPv
    refine ⟨γ, ?_, ?_, ?_⟩
    · obtain ⟨⟨L₁, hL₁⟩, -⟩ := (Fact.out : FibreAlgebraOperationsContinuousLinear) r s₁ V₁ S.reducedRep hS.isSplitWithCircleFactor.isQuaternionicUnitary.2.1
      have hone := ((Fact.out : FibreAlgebraGaugeGroupProperties) r s₁ V₁ S.reducedRep hS.isSplitWithCircleFactor.isQuaternionicUnitary.2.1 L₁ hL₁).1
      obtain ⟨-, -, -, -, -, -, -, hPA8, -⟩ :=
        (Fact.out : PassiveBlockFibreAlgebra) r s s₁ V V₁ W S.jointRepresentation S.reducedRep S.factorMap S.reducedInclusion S.reducedProjection S.passiveRep S.passiveInclusion S.passiveProjection S.circleFactor hS.isSplitWithCircleFactor
      apply S.reducedRealization.isLevelCompletion.val_injective
      rw [hD.val_gaugeMap_eq_projection γ, hγ, S.reducedRealization.isLevelCompletion.map_one]
      obtain ⟨w₁, hw₁, hw₁'⟩ := hY.algebraRestriction_extends w
      refine hw₁'.trans (congrArg _ (ConstantCentralGauge.ext_of_eqOn_chartTarget fun a x hx => ?_))
      have e : w₁.1 a x = FibreAlgebra.restrict S.factorMap S.reducedInclusion S.reducedProjection (w.1 a x) := hw₁ a hx
      rw [e, hwc a x hx, (hPA8 _ (ConstantCentralGauge.factorCircle_mem_unitary _ _) 0).2.2, ConstantCentralGauge.res_factorCircle_of_not_mem_range hS.isSplitWithCircleFactor.circleIndex_isCompl_range.1, hone,
        S.reducedRealization.isGeometric.one_apply a x hx]
    · have hb : S.realization.scaledSystem.derivCoupling (S.realization.scaledSystem.covDeriv S.time w) w = 0 := by
        refine ConstantCentralGauge.ext_of_eqOn_chartTarget fun a x hx => ?_
        have hdiff : DifferentiableAt ℝ (w.1 a) x := ((S.path.metric S.time).frame_isSmoothOn a).differentiableAt (w.2.1.1 a) hx
        rw [S.realization.isGeometric.derivCoupling_apply _ w a x hx, S.realization.isGeometric.covDeriv_apply S.time w a x hx]
        exact ConstantCentralGauge.bilinearTerm_covariantDeriv_eq_zero hPr hLg S.jointRepresentation _ _ (ConstantCentralGauge.isOpen_chartTarget a) hx hdiff
          (g0 := fun _ => ConstantCentralGauge.factorCircle S.circleFactor θ) (fun y hy => by rw [hwc a y hy, ConstantCentralGauge.gaugeToFibreAlgebra_gaugePart hPr])
          (fderiv_const_apply _) (ConstantCentralGauge.factorCircle_mul_comm _ _)
      have h0 : S.realization.gaugeSystem.action S.time γ 0 = 0 := by
        have e := (hSV2 w γ hγ).2.1 S.time 0
        rw [map_zero] at e
        rw [e, ScaledGaugeSystem.gaugeAction, map_zero, zero_add, hb, map_zero]
      rw [hD.complementAction_eq, h0, map_zero]
      rfl
    · rw [ConstantCentralGauge.passiveSpinorAction_eq_of_const hS hY hD γ w hγ hwc _ _ (ConstantCentralGauge.groupAction_factorCircle hS.isSplitWithCircleFactor.isQuaternionicUnitary.2.2 S.circleFactor hS.isSplitWithCircleFactor.infinitesimalAction_circle_sq_eq_neg_one θ),
        hcos, hsin]

instance instFactGaugeScaling
    [Fact ContinuousExtensionProperties] [Fact LevelCompletionExtendsSmoothData] [Fact LevelCompletionGaugeRegularity] [Fact ScaledSystemValid] [Fact FibreAlgebraOperationsContinuousLinear]
    [Fact FibreAlgebraGaugeGroupProperties] [Fact BundleCocyclesOrthogonal] [Fact HasSmoothSectionCalculus] [Fact LocalOperatorsExist] [Fact UnitaryCentreAndAdjointKernel] [Fact ParallelSectionProperties] [Fact HasMetricConnectionCalculus]
    [Fact PassiveBlockFibreAlgebra] [Fact GeometricSystemCorrespondence] [Fact ComponentActionSplits] : Fact ForallScalarCondition := ⟨gaugeScaleProperties_holds⟩

end MonopoleEquations
