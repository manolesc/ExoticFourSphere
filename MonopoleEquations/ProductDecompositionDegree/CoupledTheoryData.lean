import MonopoleEquations.ProductDecompositionDegree.InterpolationProfiles
import MonopoleEquations.ProductDecompositionDegree.OrientedDegreeHomotopyProperties
import MonopoleEquations.SectionSpacesAndFibreAlgebras.OrientedExtensionRealization
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {W W' W'' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W'] [InnerProductSpace ℝ W']
  [NormedAddCommGroup W''] [InnerProductSpace ℝ W''] {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} {κ'' : TransitionCocycle 𝒜 W''}
def ExtendsLocalOperator (σ : InnerProductScale κ.smoothSections) (σ' : InnerProductScale κ'.smoothSections) (j k : ℕ) (f : 𝒜.LocalFamily W → 𝒜.LocalFamily W') (T : σ.CompletedLevel j → σ'.CompletedLevel k) : Prop :=
  ∀ u : κ.smoothSections, ∃ v : κ'.smoothSections, 𝒜.EqOnTargets v.1 (f u.1) ∧ T (σ.toCompletedLevel j u) = σ'.toCompletedLevel k v
def ExtendsFibreMap (σ : InnerProductScale κ.smoothSections) (σ' : InnerProductScale κ'.smoothSections) (j k : ℕ) (L : W → W') (T : σ.CompletedLevel j → σ'.CompletedLevel k) : Prop :=
  ExtendsLocalOperator σ σ' j k (fun u a x => L (u a x)) T
def ExtendsPointwiseBinaryMap (σ : InnerProductScale κ.smoothSections) (σ' : InnerProductScale κ'.smoothSections) (σ'' : InnerProductScale κ''.smoothSections) (i j k : ℕ) (L : W → W' → W'')
    (T : σ.CompletedLevel i → σ'.CompletedLevel j → σ''.CompletedLevel k) : Prop := ∀ (u : κ.smoothSections) (u' : κ'.smoothSections), ∃ v : κ''.smoothSections,
  (∀ a, ∀ x ∈ 𝒜.chartTarget a, v.1 a x = L (u.1 a x) (u'.1 a x)) ∧ T (σ.toCompletedLevel i u) (σ'.toCompletedLevel j u') = σ''.toCompletedLevel k v
def ExtendsScaledL2Inner [MeasurableSpace X] (G : OrthonormalFrameMetric 𝒜) (σ : InnerProductScale κ.smoothSections) (j k : ℕ) (c : ℝ) (p : σ.CompletedLevel j →L[ℝ] σ.CompletedLevel k →L[ℝ] ℝ) : Prop :=
  ∀ u v : κ.smoothSections, p (σ.toCompletedLevel j u) (σ.toCompletedLevel k v) = c * G.integral fun a x => ⟪u.1 a x, v.1 a x⟫
end

variable {r s s₁ : ℕ} {V V₁ W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] {𝒜 : FiniteAtlas X}
def InfinitesimalGaugeAlgebra.circleFactorCoord (b : Fin s) : InfinitesimalGaugeAlgebra r s →L[ℝ] ℝ := piLpProj ℝ (Sum.inr b : GaugeAlgebraBasisIndex r s)
def InfinitesimalGaugeAlgebra.extendByZero (σ : Fin s₁ → Fin s) : InfinitesimalGaugeAlgebra r s₁ →L[ℝ] InfinitesimalGaugeAlgebra r s :=
  ∑ α : GaugeAlgebraBasisIndex r s₁, (piLpProj ℝ α).smulRight (InfinitesimalGaugeAlgebra.basisVector (Sum.map id σ α))
def FibreAlgebra.restrict (σ : Fin s₁ → Fin s) (ι : V₁ →L[ℝ] V) (ρ : V →L[ℝ] V₁) (w : FibreAlgebra r s V) : FibreAlgebra r s₁ V₁ :=
  FibreAlgebra.mk (GaugeAmbientAlgebra.restrict σ w.gaugePart) (InfinitesimalGaugeAlgebra.restrict σ ∘L w.adjointPart ∘L InfinitesimalGaugeAlgebra.extendByZero σ) (ρ ∘L w.positivePart ∘L ι) (ρ ∘L w.negativePart ∘L ι)
def CompatibleMetric.NoHarmonicOneForms {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) : Prop := ∀ α, (B.cotangentTensor (TransitionCocycle.trivial 𝒜 ℝ)).IsSmoothSection α →
  (∀ a, ∀ x ∈ 𝒜.chartTarget a, codiffSelfDualOperator (M.frame a) (0 : Connection ℝ) (α a) x = 0) → 𝒜.EqOnTargets α 0

structure CoupledTheoryData (r s s₁ : ℕ) (V V₁ W : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] (𝒜 : FiniteAtlas X) where
  jointRepresentation : QuaternionicRepresentation r s V
  reducedRep : QuaternionicRepresentation r s₁ V₁
  passiveRep : QuaternionicRepresentation r s W
  factorMap : Fin s₁ → Fin s
  reducedInclusion : V₁ →L[ℝ] V
  reducedProjection : V →L[ℝ] V₁
  passiveInclusion : W →L[ℝ] V
  passiveProjection : V →L[ℝ] W
  circleFactor : Fin s
  blockProjection : Fin 3 → V →L[ℝ] V
  profile : InterpolationProfile
  normDomain : Set (ℝ × (Fin 3 → ℝ))
  bundle : LiftedPrincipalBundle jointRepresentation 𝒜
  reducedBundle : LiftedPrincipalBundle reducedRep 𝒜
  passiveBundle : LiftedPrincipalBundle passiveRep 𝒜
  passiveMetric : CompatibleMetric passiveBundle
  path : DeformationPath bundle
  reducedPath : DeformationPath reducedBundle
  time : ℝ
  reducedTime : ℝ
  timeSet : Set ℝ
  reducedTimeSet : Set ℝ
  realization : OrientedExtensionRealization path (profile.toBlockWeightedExtension blockProjection normDomain) timeSet
  reducedRealization : OrientedCompletedRealization reducedPath reducedTimeSet
  pointwisePerturbation : ℝ → 𝒜.LocalFamily (V₁ → EquationFibre r s₁ V₁)
  reducedDomain : Set (ℝ × reducedBundle.configCocycle.smoothSections)

namespace CoupledTheoryData
variable (S : CoupledTheoryData r s s₁ V V₁ W 𝒜)
abbrev extension : BlockWeightedExtension V := S.profile.toBlockWeightedExtension S.blockProjection S.normDomain
abbrev metric : CompatibleMetric S.bundle := S.path.metric S.time
abbrev reducedMetric : CompatibleMetric S.reducedBundle := S.reducedPath.metric S.reducedTime
def reducedActiveProjection : V₁ →L[ℝ] V₁ := S.reducedProjection ∘L S.blockProjection 1 ∘L S.reducedInclusion
structure IsAdmissible : Prop where
  isSplitWithCircleFactor : IsSplitWithCircleFactor S.jointRepresentation S.reducedRep S.factorMap S.reducedInclusion S.reducedProjection S.passiveRep S.passiveInclusion S.passiveProjection S.circleFactor
  extension_isAdmissible : S.extension.IsAdmissible S.jointRepresentation
  inclusion_comp_projection_eq_blockProjection : S.reducedInclusion ∘L S.reducedProjection = S.blockProjection 0 + S.blockProjection 1 ∧ S.passiveInclusion ∘L S.passiveProjection = S.blockProjection 2
  isRestriction_and_liftedTransition_eq : IsRestriction S.factorMap S.bundle S.reducedBundle ∧ S.passiveBundle.liftedTransition = S.bundle.liftedTransition
  frame_eqOnTargets : 𝒜.EqOnTargets S.reducedMetric.frame S.metric.frame ∧ S.passiveMetric.frame = S.metric.frame
  reducedCoupling_eq_coupling_comp_inclusion : S.reducedPath.coupling S.reducedTime = S.path.coupling S.time ∘ GaugeFactor.inclusion S.factorMap
  perturbation_eqOnTargets_zero : 𝒜.EqOnTargets (S.path.perturbation S.time) 0 ∧ 𝒜.EqOnTargets (S.reducedPath.perturbation S.reducedTime) 0
  restrict_referencePotential_eq_reduced : ∀ a, ∀ x ∈ 𝒜.chartTarget a, GaugePotential.restrict S.factorMap (S.path.referencePotential S.time a) x = S.reducedPath.referencePotential S.reducedTime a x ∧
    ∀ m, selfDualFieldStrength (S.metric.frame a) (S.path.referencePotential S.time a) x m (.inr S.circleFactor) = 0
  pointwisePerturbation_isEquivariant : IsEquivariantPointwisePerturbation S.reducedBundle S.pointwisePerturbation ∧ 𝒜.EqOnTargets (S.pointwisePerturbation S.reducedTime) 0
  reducedDomain_isAdmissible : S.reducedPath.IsAdmissibleDomain S.reducedDomain ∧ ∀ u, (S.reducedTime, u) ∈ S.reducedDomain
  param_mem : S.time ∈ S.timeSet ∧ S.reducedTime ∈ S.reducedTimeSet
  noHarmonicOneForms : S.metric.NoHarmonicOneForms
  passive_index_eq_two : S.passiveBundle.spinorPair.index S.passiveMetric.frameGeometry = 2
  mem_domain_of_saturationPoint_lt : ∀ n : Fin 3 → ℝ, S.profile.saturationPoint < n 1 → (S.time, n) ∈ S.normDomain
  irreducible_and_saturationPoint_lt_of_isSolution_sub : ∀ reducedCoupling_eq_coupling_comp_inclusion, S.reducedMetric.IsSolution (S.reducedPath.coupling S.reducedTime) 0 reducedCoupling_eq_coupling_comp_inclusion → S.reducedMetric.HasTrivialStabilizer reducedCoupling_eq_coupling_comp_inclusion ∧ S.profile.saturationPoint < S.reducedMetric.frameGeometry.integral fun a x => ‖S.reducedActiveProjection (reducedCoupling_eq_coupling_comp_inclusion.matterField a x)‖ ^ 2
  transitionPoint_lt_blockSqNorms_of_isSolution : ∀ reducedCoupling_eq_coupling_comp_inclusion, S.extension.IsSolution S.metric (S.path.coupling S.time) 0 reducedCoupling_eq_coupling_comp_inclusion → (S.time, S.extension.blockSqNorms S.metric reducedCoupling_eq_coupling_comp_inclusion) ∈ S.normDomain → S.profile.transitionPoint < S.extension.blockSqNorms S.metric reducedCoupling_eq_coupling_comp_inclusion (1 : Fin 3)
abbrev oneFormCocycle := S.bundle.cotangentTensor (TransitionCocycle.trivial 𝒜 ℝ)
abbrev selfDualFormCocycle := S.bundle.selfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ)
abbrev configScale : InnerProductScale S.bundle.configCocycle.smoothSections := S.realization.scaledSystem.configScale
abbrev equationScale : InnerProductScale S.bundle.equationCocycle.smoothSections := S.realization.scaledSystem.equationScale
abbrev infinitesimalScale : InnerProductScale S.bundle.adjointCocycle.smoothSections := S.realization.scaledSystem.infinitesimalScale
abbrev algebraScale : InnerProductScale S.bundle.fibreAlgebraCocycle.smoothSections := S.realization.scaledSystem.algebraScale
abbrev subConfigScale : InnerProductScale S.reducedBundle.configCocycle.smoothSections := S.reducedRealization.scaledSystem.configScale
abbrev subEquationScale : InnerProductScale S.reducedBundle.equationCocycle.smoothSections := S.reducedRealization.scaledSystem.equationScale
abbrev subInfinitesimalScale : InnerProductScale S.reducedBundle.adjointCocycle.smoothSections := S.reducedRealization.scaledSystem.infinitesimalScale
abbrev subAlgebraScale : InnerProductScale S.reducedBundle.fibreAlgebraCocycle.smoothSections := S.reducedRealization.scaledSystem.algebraScale
structure CompletedSpaceSplitting where
  oneFormScale : InnerProductScale S.oneFormCocycle.smoothSections
  selfDualFormScale : InnerProductScale S.selfDualFormCocycle.smoothSections
  functionScale : InnerProductScale (TransitionCocycle.trivial 𝒜 ℝ).smoothSections
  passivePositiveScale : InnerProductScale S.passiveBundle.positiveActionCocycle.smoothSections
  passiveNegativeScale : InnerProductScale S.passiveBundle.negativeActionCocycle.smoothSections
  configEquiv : S.configScale.CompletedLevel (7 + 1) ≃L[ℝ] (S.subConfigScale.CompletedLevel (7 + 1) × oneFormScale.CompletedLevel (7 + 1) × passivePositiveScale.CompletedLevel (7 + 1))
  equationEquiv : S.equationScale.CompletedLevel 7 ≃L[ℝ] (S.subEquationScale.CompletedLevel 7 × selfDualFormScale.CompletedLevel 7 × passiveNegativeScale.CompletedLevel 7)
  infinitesimalEquiv : S.infinitesimalScale.CompletedLevel (7 + 2) ≃L[ℝ] (S.subInfinitesimalScale.CompletedLevel (7 + 2) × functionScale.CompletedLevel (7 + 2))
  infinitesimalEquivLower : S.infinitesimalScale.CompletedLevel 7 ≃L[ℝ] (S.subInfinitesimalScale.CompletedLevel 7 × functionScale.CompletedLevel 7)
  algebraRestriction : S.algebraScale.CompletedLevel (7 + 2) →L[ℝ] S.subAlgebraScale.CompletedLevel (7 + 2)
namespace CompletedSpaceSplitting
variable {S} (Y : S.CompletedSpaceSplitting)
set_option maxHeartbeats 1600000 in
structure IsCompatible : Prop where
  scales_admissible : IsEquivalentToCoordinateNorm Y.oneFormScale ∧ IsEquivalentToCoordinateNorm Y.selfDualFormScale ∧ IsEquivalentToCoordinateNorm Y.functionScale ∧ IsEquivalentToCoordinateNorm Y.passivePositiveScale ∧ IsEquivalentToCoordinateNorm Y.passiveNegativeScale
  configEquiv_subsystem_extends : ExtendsFibreMap S.configScale S.subConfigScale (7 + 1) (7 + 1) (orthogonalSumMap (oneFormMap (InfinitesimalGaugeAlgebra.restrict S.factorMap)) S.reducedProjection) fun z => (Y.configEquiv z).1
  configEquiv_oneForm_extends : ExtendsFibreMap S.configScale Y.oneFormScale (7 + 1) (7 + 1) (fun u : ConfigurationFibre r s V => oneFormMap (InfinitesimalGaugeAlgebra.circleFactorCoord S.circleFactor) u.fst) fun z => (Y.configEquiv z).2.1
  configEquiv_passive_extends : ExtendsFibreMap S.configScale Y.passivePositiveScale (7 + 1) (7 + 1) (fun u : ConfigurationFibre r s V => S.passiveProjection u.snd) fun z => (Y.configEquiv z).2.2
  equationEquiv_subsystem_extends : ExtendsFibreMap S.equationScale S.subEquationScale 7 7 (orthogonalSumMap (selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.restrict S.factorMap)) S.reducedProjection) fun z => (Y.equationEquiv z).1
  equationEquiv_selfDual_extends : ExtendsFibreMap S.equationScale Y.selfDualFormScale 7 7 (fun u : EquationFibre r s V => selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.circleFactorCoord S.circleFactor) u.fst) fun z => (Y.equationEquiv z).2.1
  equationEquiv_passive_extends : ExtendsFibreMap S.equationScale Y.passiveNegativeScale 7 7 (fun u : EquationFibre r s V => S.passiveProjection u.snd) fun z => (Y.equationEquiv z).2.2
  infinitesimalEquiv_subsystem_extends : ExtendsFibreMap S.infinitesimalScale S.subInfinitesimalScale (7 + 2) (7 + 2) (InfinitesimalGaugeAlgebra.restrict S.factorMap) fun z => (Y.infinitesimalEquiv z).1
  infinitesimalEquiv_function_extends : ExtendsFibreMap S.infinitesimalScale Y.functionScale (7 + 2) (7 + 2) (InfinitesimalGaugeAlgebra.circleFactorCoord S.circleFactor) fun z => (Y.infinitesimalEquiv z).2
  infinitesimalEquivLower_subsystem_extends : ExtendsFibreMap S.infinitesimalScale S.subInfinitesimalScale 7 7 (InfinitesimalGaugeAlgebra.restrict S.factorMap) fun z => (Y.infinitesimalEquivLower z).1
  infinitesimalEquivLower_function_extends : ExtendsFibreMap S.infinitesimalScale Y.functionScale 7 7 (InfinitesimalGaugeAlgebra.circleFactorCoord S.circleFactor) fun z => (Y.infinitesimalEquivLower z).2
  algebraRestriction_extends : ExtendsFibreMap S.algebraScale S.subAlgebraScale (7 + 2) (7 + 2) (FibreAlgebra.restrict S.factorMap S.reducedInclusion S.reducedProjection) Y.algebraRestriction
  configSplitting_surjective_on_smooth : ∀ u v w, ∃ z, Y.configEquiv (S.configScale.toCompletedLevel (7 + 1) z) = (S.subConfigScale.toCompletedLevel (7 + 1) u, Y.oneFormScale.toCompletedLevel (7 + 1) v, Y.passivePositiveScale.toCompletedLevel (7 + 1) w)
  equationSplitting_surjective_on_smooth : ∀ u v w, ∃ z, Y.equationEquiv (S.equationScale.toCompletedLevel 7 z) = (S.subEquationScale.toCompletedLevel 7 u, Y.selfDualFormScale.toCompletedLevel 7 v, Y.passiveNegativeScale.toCompletedLevel 7 w)
  gaugeSplitting_surjective_on_smooth : ∀ u v, ∃ z, Y.infinitesimalEquiv (S.infinitesimalScale.toCompletedLevel (7 + 2) z) = (S.subInfinitesimalScale.toCompletedLevel (7 + 2) u, Y.functionScale.toCompletedLevel (7 + 2) v) ∧
    Y.infinitesimalEquivLower (S.infinitesimalScale.toCompletedLevel 7 z) = (S.subInfinitesimalScale.toCompletedLevel 7 u, Y.functionScale.toCompletedLevel 7 v)
abbrev ComponentData := NonlinearData (S.subConfigScale.CompletedLevel (7 + 1)) (S.subInfinitesimalScale.CompletedLevel (7 + 2)) (S.subInfinitesimalScale.CompletedLevel 7) (Y.oneFormScale.CompletedLevel (7 + 1)) (Y.selfDualFormScale.CompletedLevel 7)
  (Y.functionScale.CompletedLevel (7 + 2)) (Y.functionScale.CompletedLevel 7) (Y.passivePositiveScale.CompletedLevel (7 + 1)) (Y.passiveNegativeScale.CompletedLevel 7) S.reducedRealization.gaugeGroup S.realization.gaugeGroup
def jointGaugeSystem (S : CoupledTheoryData r s s₁ V V₁ W 𝒜) :
    ParametrizedGaugeSystem (S.configScale.CompletedLevel (7 + 1)) (S.equationScale.CompletedLevel 7 × RealCoordinateSpace 1) (S.infinitesimalScale.CompletedLevel (7 + 2)) (S.infinitesimalScale.CompletedLevel 7) S.realization.gaugeGroup := S.realization.extendedSystem
def productGaugeSystem : ParametrizedGaugeSystem (S.subConfigScale.CompletedLevel (7 + 1) × Y.oneFormScale.CompletedLevel (7 + 1) × Y.passivePositiveScale.CompletedLevel (7 + 1))
    ((S.subEquationScale.CompletedLevel 7 × Y.selfDualFormScale.CompletedLevel 7 × Y.passiveNegativeScale.CompletedLevel 7) × RealCoordinateSpace 1) (S.subInfinitesimalScale.CompletedLevel (7 + 2) × Y.functionScale.CompletedLevel (7 + 2))
    (S.subInfinitesimalScale.CompletedLevel 7 × Y.functionScale.CompletedLevel 7) S.realization.gaugeGroup :=
  (jointGaugeSystem S).transport Y.configEquiv (Y.equationEquiv.prodCongr (.refl ℝ (RealCoordinateSpace 1))) Y.infinitesimalEquiv Y.infinitesimalEquivLower
set_option maxHeartbeats 1600000 in
structure IsLinearData (D : Y.ComponentData) : Prop where
  configComplexStructure_isPointwise : ExtendsFibreMap Y.passivePositiveScale Y.passivePositiveScale (7 + 1) (7 + 1) (S.passiveRep.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector (.inr S.circleFactor))) D.complexStructure
  equationComplexStructure_isPointwise : ExtendsFibreMap Y.passiveNegativeScale Y.passiveNegativeScale 7 7 (S.passiveRep.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector (.inr S.circleFactor))) D.targetComplexStructure
  passiveInner_extends_l2 : ExtendsScaledL2Inner S.metric.frameGeometry Y.passivePositiveScale (7 + 1) (7 + 1) 1 D.spinorInner
  subtheoryInner_extends_l2 : ExtendsScaledL2Inner S.metric.frameGeometry S.subConfigScale (7 + 1) (7 + 1) 1 D.factorInner
  complementInner_extends_l2 : ExtendsScaledL2Inner S.metric.frameGeometry Y.oneFormScale (7 + 1) (7 + 1) 1 D.circleInner
  subtheoryGaugePairing_extends_neg_l2 : ExtendsScaledL2Inner S.metric.frameGeometry S.subInfinitesimalScale 7 (7 + 2) (-1) D.factorPairing
  scalarGaugePairing_extends_neg_l2 : ExtendsScaledL2Inner S.metric.frameGeometry Y.functionScale 7 (7 + 2) (-1) D.circlePairing
  exteriorDeriv_isLocal : ExtendsLocalOperator Y.oneFormScale Y.selfDualFormScale (7 + 1) 7 (fun u a x => (codiffSelfDualOperator (S.metric.frame a) (0 : Connection ℝ) (u a) x).snd) D.circleSelfDualDiff
  codiff_isLocal : ExtendsLocalOperator Y.oneFormScale Y.functionScale (7 + 1) 7 (fun u a x => (codiffSelfDualOperator (S.metric.frame a) (0 : Connection ℝ) (u a) x).fst) D.codifferential
  neg_covDeriv_isLocal : ExtendsLocalOperator Y.functionScale Y.oneFormScale (7 + 2) (7 + 1) (fun u a x => -covariantDeriv (S.metric.frame a) (0 : Connection ℝ) (u a) x) D.functionDifferential
  exists_constant_sections_eq_one_neg_one : ∃ u v : (TransitionCocycle.trivial 𝒜 ℝ).smoothSections, 𝒜.EqOnTargets u.1 1 ∧ 𝒜.EqOnTargets v.1 (-1) ∧ D.constOne = Y.functionScale.toCompletedLevel (7 + 2) u ∧
    D.volumeForm = Y.functionScale.toCompletedLevel 7 v
  neg_restrict_momentMap_isPointwiseBilinear : ExtendsPointwiseBinaryMap Y.passivePositiveScale Y.passivePositiveScale S.subInfinitesimalScale (7 + 1) (7 + 1) 7 (fun u v => -InfinitesimalGaugeAlgebra.restrict S.factorMap (S.passiveRep.infinitesimalActionDual u v)) fun x y => D.spinorPairingGauge x y
  neg_complement_momentMap_isPointwiseBilinear : ExtendsPointwiseBinaryMap Y.passivePositiveScale Y.passivePositiveScale Y.functionScale (7 + 1) (7 + 1) 7 (fun u v => -InfinitesimalGaugeAlgebra.circleFactorCoord S.circleFactor (S.passiveRep.infinitesimalActionDual u v)) fun x y => D.spinorPairingForm x y
set_option maxHeartbeats 1600000 in
structure IsCompatibleData (D : Y.ComponentData) : Prop where
  isLinearData : Y.IsLinearData D
  passiveDeriv_eq_local_add_bilinear : ∃ (D₀ : Y.passivePositiveScale.CompletedLevel (7 + 1) →L[ℝ] Y.passiveNegativeScale.CompletedLevel 7) (Bl : S.configScale.CompletedLevel (7 + 1) →L[ℝ] Y.passivePositiveScale.CompletedLevel (7 + 1) →L[ℝ] Y.passiveNegativeScale.CompletedLevel 7),
    ExtendsLocalOperator Y.passivePositiveScale Y.passiveNegativeScale (7 + 1) 7 (fun u a x => S.passiveRep.chiralOperator (S.metric.frame a) (S.path.referencePotential S.time a) (u a) x) D₀ ∧
    ExtendsPointwiseBinaryMap S.configScale Y.passivePositiveScale Y.passiveNegativeScale (7 + 1) (7 + 1) 7 (fun (u : ConfigurationFibre r s V) v => ∑ i, S.passiveRep.symbol i (S.passiveRep.infinitesimalAction (u.fst i) v))
      (fun z x => Bl z x) ∧ ∀ w, D.fiberOperator w = D₀ + Bl (Y.configEquiv.symm (w.1, w.2, 0))
  val_gaugeMap_eq_projection : ∀ g, S.reducedRealization.gaugeGroupValue (D.groupProjection g) = Y.algebraRestriction (S.realization.groupToAlgebra g)
  complementAction_eq : ∀ g, D.baseTranslation g = (Y.configEquiv (S.realization.gaugeSystem.action S.time g 0)).2.1
  passiveConfigAction_eq : ∀ g x, D.fiberAction g x = (Y.configEquiv (S.realization.gaugeSystem.configurationAction g (Y.configEquiv.symm (0, 0, x)))).2.2
  passiveEquationAction_eq : ∀ g y, D.fiberEquationAction g y = (Y.equationEquiv (S.realization.gaugeSystem.equationAction g (Y.equationEquiv.symm (0, 0, y)))).2.2
  openSet_eq_inner_projection_gt : ∃ p : S.subConfigScale.CompletedLevel (7 + 1) →L[ℝ] S.subConfigScale.CompletedLevel (7 + 1),
    ExtendsFibreMap S.subConfigScale S.subConfigScale (7 + 1) (7 + 1) (orthogonalSumMap (0 : CotangentTensor (InfinitesimalGaugeAlgebra r s₁) →L[ℝ] CotangentTensor (InfinitesimalGaugeAlgebra r s₁)) S.reducedActiveProjection) p ∧
    D.zeroNeighborhood = {y | S.profile.saturationPoint < D.factorInner (p y) (p y)}
  cutoff_and_constants_eq : (D.radialProfile = fun x => S.profile.decreasingProfile x - 1) ∧ D.profileZero = S.profile.unitLevelPoint ∧ D.profileBound = S.profile.halfLevelPoint
end CompletedSpaceSplitting
end CoupledTheoryData
end MonopoleEquations
