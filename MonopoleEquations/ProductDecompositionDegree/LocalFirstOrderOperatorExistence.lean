import MonopoleEquations.ProductDecompositionDegree.BoundedNegativeDifferential
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations.CompatibleDataExistence
open MonopoleEquations

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem exists_isLocal_divergenceSelfDualOperator (hE : ContinuousExtensionProperties) (hDR : ExistsOperatorsWithSymbols) (hCP : BundlePairAxioms) (hCn : HasMetricConnectionCalculus) (hCD : CoordinateScaleDifferentialBounds)
    (hCoEx : ExistsCoordinateScale) {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B)
    {σ : InnerProductScale (B.cotangentTensor (TransitionCocycle.trivial 𝒜 ℝ)).smoothSections} (hσ : IsEquivalentToCoordinateNorm σ) :
    ∃ (σ' : InnerProductScale ((TransitionCocycle.trivial 𝒜 ℝ).orthogonalSum (B.selfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ))).smoothSections) (T : σ.CompletedLevel (7 + 1) →L[ℝ] σ'.CompletedLevel 7),
      IsEquivalentToCoordinateNorm σ' ∧ ExtendsLocalOperator σ σ' (7 + 1) 7 (fun u a x => codiffSelfDualOperator (M.frame a) (0 : Connection ℝ) (u a) x) T := by
  have hcon : (TransitionCocycle.trivial 𝒜 ℝ).IsMetricConnection M.frameGeometry 0 := (hCn M.frameGeometry).2.1
  obtain ⟨T, -, hrep, hform, -⟩ := (hDR X 𝒜 r s V P B M hP).2.2 ℝ (TransitionCocycle.trivial 𝒜 ℝ) 0 trivial_valid hcon
  have hC := ((hCP X 𝒜 r s V P B M hP).2.2.1 ℝ (TransitionCocycle.trivial 𝒜 ℝ) trivial_valid).1
  obtain ⟨σ', hσ', -⟩ := (hCoEx X 𝒜 (OrthogonalSum ℝ (SelfDualTensor ℝ)) ((TransitionCocycle.trivial 𝒜 ℝ).orthogonalSum (B.selfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ)))
    hC.isOrthogonalCocycle_target).1 M.frameGeometry
  exact ⟨σ', σ.continuousExtension σ' (7 + 1) 7 T, hσ',
    extendsLocalOperator_continuousExtension hE T (fun u a x hx => hform u a x hx) (bounded_succ_of_hasSymbol hCD hC hσ hσ' hrep 7)⟩

theorem exists_isLocal_twistedFirstOrderOperator (hE : ContinuousExtensionProperties) (hDR : ExistsOperatorsWithSymbols) (hCP : BundlePairAxioms) (hCD : CoordinateScaleDifferentialBounds) {Q : QuaternionicRepresentation r s V}
    (hQ : Q.IsQuaternionicUnitary) {BQ : LiftedPrincipalBundle Q 𝒜} (MQ : CompatibleMetric BQ) {A : Fin 𝒜.numCharts → GaugePotential r s} (hA : MQ.IsConnection A)
    {σ : InnerProductScale BQ.positiveActionCocycle.smoothSections} {σ' : InnerProductScale BQ.negativeActionCocycle.smoothSections} (hσ : IsEquivalentToCoordinateNorm σ) (hσ' : IsEquivalentToCoordinateNorm σ') :
    ∃ T : σ.CompletedLevel (7 + 1) →L[ℝ] σ'.CompletedLevel 7, ExtendsLocalOperator σ σ' (7 + 1) 7 (fun u a x => Q.chiralOperator (MQ.frame a) (A a) (u a) x) T := by
  obtain ⟨T, hrep, hform⟩ := (hDR X 𝒜 r s V Q BQ MQ hQ).2.1 A hA
  have hC := (hCP X 𝒜 r s V Q BQ MQ hQ).1
  exact ⟨_, extendsLocalOperator_continuousExtension hE T (fun u a x hx => hform u a x hx) (bounded_succ_of_hasSymbol hCD hC hσ hσ' hrep 7)⟩
end
end MonopoleEquations.CompatibleDataExistence
