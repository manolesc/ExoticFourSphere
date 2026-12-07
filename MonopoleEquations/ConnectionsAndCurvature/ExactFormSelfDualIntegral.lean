import MonopoleEquations.ConnectionsAndCurvature.InversionChartsAndClutching
import MonopoleEquations.ConnectionsAndCurvature.SelfDualDivergenceIdentity
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory
noncomputable section
namespace MonopoleEquations

theorem exactFormSelfDualIntegralEq_of_integrationByParts [Fact CurvatureIdentities] [Fact CurvatureOfInducedConnections] [Fact CurvatureTensorSymmetries] [Fact TwoFormDecomposition] [Fact ParallelMapProperties]
    [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus] [Fact IntegrationByPartsIdentities] [Fact HasEquivariantBundleMaps] : ExactFormSelfDualIntegralEq := by
  intro X _ _ _ _ _ _ _ r s V _ _ _ P 𝒜 B M α hP hα
  have hRI : CurvatureIdentities := @Fact.out CurvatureIdentities _
  have hCT : CurvatureOfInducedConnections := @Fact.out CurvatureOfInducedConnections _
  have hRS : CurvatureTensorSymmetries := @Fact.out CurvatureTensorSymmetries _
  have hFA : TwoFormDecomposition := @Fact.out TwoFormDecomposition _
  have hPA : ParallelMapProperties := @Fact.out ParallelMapProperties _
  have hMeas : M.frameGeometry.IntegralProperties := (@Fact.out IntegralPropertiesHold _) M.frameGeometry
  have hC : HasSmoothSectionCalculus := @Fact.out HasSmoothSectionCalculus _
  have hCn : HasMetricConnectionCalculus := @Fact.out HasMetricConnectionCalculus _
  have hI : IntegrationByPartsIdentities := @Fact.out IntegrationByPartsIdentities _
  have hMH : HasEquivariantBundleMaps := @Fact.out HasEquivariantBundleMaps _
  have hCt := hC M.frameGeometry (TransitionCocycle.trivial 𝒜 ℝ) (TransitionCocycle.trivial 𝒜 ℝ)
  have hconn0 := (hCn M.frameGeometry).2.2 (TransitionCocycle.trivial 𝒜 ℝ) 0 (TransitionCocycle.trivial 𝒜 ℝ) 0 hCt.trivial_isOrthogonalCocycle (hCn M.frameGeometry).2.1
  set κ1 := (TransitionCocycle.trivial 𝒜 ℝ).cotangentTensor M.frameGeometry with hκ1
  have hκ1v : κ1.IsOrthogonalCocycle := hCt.cotangentTensor_isOrthogonalCocycle hCt.trivial_isOrthogonalCocycle
  have hκ1c : κ1.IsMetricConnection M.frameGeometry fun a => (0 : Connection ℝ).cotangentTensor (M.frame a) := hconn0.cotangentTensor_isMetricConnection
  have hconn1 := (hCn M.frameGeometry).2.2 κ1 (fun a => (0 : Connection ℝ).cotangentTensor (M.frame a)) κ1
    (fun a => (0 : Connection ℝ).cotangentTensor (M.frame a)) hκ1v hκ1c
  have hcovα : (κ1.cotangentTensor M.frameGeometry).IsSmoothSection fun a => covariantDeriv (M.frame a) ((0 : Connection ℝ).cotangentTensor (M.frame a)) (α a) :=
    hconn1.isSmoothSection_covariantDeriv hα
  have hH := hMH M (TransitionCocycle.trivial 𝒜 ℝ) hP hCt.trivial_isOrthogonalCocycle
  have hSDp : (B.selfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ)).IsSmoothSection fun a x =>
      (selfDualComponents ℝ ∘L antisymmetrize ℝ) (covariantDeriv (M.frame a) ((0 : Connection ℝ).cotangentTensor (M.frame a)) (α a) x) :=
    (hC M.frameGeometry (κ1.cotangentTensor M.frameGeometry) (B.selfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ))).isSmoothSection_map hH.selfDualPart_isConstantBundleMap hcovα
  have hSDm : (B.antiSelfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ)).IsSmoothSection fun a x =>
      (antiSelfDualComponents ℝ ∘L antisymmetrize ℝ) (covariantDeriv (M.frame a) ((0 : Connection ℝ).cotangentTensor (M.frame a)) (α a) x) :=
    (hC M.frameGeometry (κ1.cotangentTensor M.frameGeometry) (B.antiSelfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ))).isSmoothSection_map hH.antiSelfDualPart_isConstantBundleMap hcovα
  have hKP : (κ1.cotangentTensor M.frameGeometry).IsSmoothSection fun a x =>
      selfDualToTwoTensor ℝ (selfDualComponents ℝ (antisymmetrize ℝ (covariantDeriv (M.frame a) ((0 : Connection ℝ).cotangentTensor (M.frame a)) (α a) x))) :=
    (hC M.frameGeometry (B.selfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ)) (κ1.cotangentTensor M.frameGeometry)).isSmoothSection_map hH.selfDualInclusion_isConstantBundleMap hSDp
  have hKM : (κ1.cotangentTensor M.frameGeometry).IsSmoothSection fun a x =>
      antiSelfDualInclusion ℝ (antiSelfDualComponents ℝ (antisymmetrize ℝ (covariantDeriv (M.frame a) ((0 : Connection ℝ).cotangentTensor (M.frame a)) (α a) x))) :=
    (hC M.frameGeometry (B.antiSelfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ)) (κ1.cotangentTensor M.frameGeometry)).isSmoothSection_map hH.antiSelfDualInclusion_isConstantBundleMap hSDm
  have hintParts := (hI M.frameGeometry κ1 (fun a => (0 : Connection ℝ).cotangentTensor (M.frame a)) hκ1v hκ1c).1
  have iP := hintParts α _ hα hKP
  have iM := hintParts α _ hα hKM
  have eP : M.frameGeometry.integral (fun a x => ‖selfDualComponents ℝ (antisymmetrize ℝ (covariantDeriv (M.frame a) (Connection.cotangentTensor 0 (M.frame a)) (α a) x))‖ ^ 2) =
      2 * M.frameGeometry.integral (fun a x => ⟪covariantDeriv (M.frame a) ((0 : Connection ℝ).cotangentTensor (M.frame a)) (α a) x,
        selfDualToTwoTensor ℝ (selfDualComponents ℝ (antisymmetrize ℝ (covariantDeriv (M.frame a) ((0 : Connection ℝ).cotangentTensor (M.frame a)) (α a) x)))⟫) := by
    rw [← hMeas.integral_const_mul]
    exact hMeas.integral_congr fun a x _ => SelfDualDivergenceIdentity.norm_selfDualPart_antisymmetrize_sq _
  have eM : M.frameGeometry.integral (fun a x => ‖antiSelfDualComponents ℝ (antisymmetrize ℝ (covariantDeriv (M.frame a) (Connection.cotangentTensor 0 (M.frame a)) (α a) x))‖ ^ 2) =
      2 * M.frameGeometry.integral (fun a x => ⟪covariantDeriv (M.frame a) ((0 : Connection ℝ).cotangentTensor (M.frame a)) (α a) x,
        antiSelfDualInclusion ℝ (antiSelfDualComponents ℝ (antisymmetrize ℝ (covariantDeriv (M.frame a) ((0 : Connection ℝ).cotangentTensor (M.frame a)) (α a) x)))⟫) := by
    rw [← hMeas.integral_const_mul]
    exact hMeas.integral_congr fun a x _ => SelfDualDivergenceIdentity.norm_antiSelfDualPart_antisymmetrize_sq _
  have eD : M.frameGeometry.integral (fun a x => ⟪α a x, divergence (M.frame a) ((0 : Connection ℝ).cotangentTensor (M.frame a))
        (fun y => selfDualToTwoTensor ℝ (selfDualComponents ℝ (antisymmetrize ℝ (covariantDeriv (M.frame a) ((0 : Connection ℝ).cotangentTensor (M.frame a)) (α a) y)))) x⟫) =
      M.frameGeometry.integral (fun a x => ⟪α a x, divergence (M.frame a) ((0 : Connection ℝ).cotangentTensor (M.frame a))
        (fun y => antiSelfDualInclusion ℝ (antiSelfDualComponents ℝ (antisymmetrize ℝ (covariantDeriv (M.frame a) ((0 : Connection ℝ).cotangentTensor (M.frame a)) (α a) y)))) x⟫) :=
    hMeas.integral_congr fun a x hx => by
      rw [SelfDualDivergenceIdentity.divergence_selfDual_eq_divergence_antiSelfDual hRI hCT hRS hFA hPA (M.frame_isSmoothOn a) (hα.1 a) hx]
  rw [eP, eM]
  exact congrArg (2 * ·) (iP.trans ((congrArg Neg.neg eD).trans iM.symm))

instance instFactExactFormSelfDualIntegralEq
    [Fact CurvatureIdentities] [Fact CurvatureOfInducedConnections] [Fact CurvatureTensorSymmetries] [Fact TwoFormDecomposition] [Fact ParallelMapProperties]
    [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus] [Fact IntegrationByPartsIdentities] [Fact HasEquivariantBundleMaps] : Fact ExactFormSelfDualIntegralEq :=
  ⟨exactFormSelfDualIntegralEq_of_integrationByParts⟩

end MonopoleEquations
