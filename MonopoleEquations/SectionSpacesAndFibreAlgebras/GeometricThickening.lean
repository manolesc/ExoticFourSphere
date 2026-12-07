import MonopoleEquations.LinearizationLimits.LinearizedOperators
import MonopoleEquations.SectionSpacesAndFibreAlgebras.SmoothCompositionAndRealizationProperties
import MonopoleEquations.ThickenedFiniteIndexSystems.ThickeningCompletionProperties
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] {𝒜 : FiniteAtlas X} {P : QuaternionicRepresentation r s V}
  {B : LiftedPrincipalBundle P 𝒜}
abbrev LiftedPrincipalBundle.SectionThickening (B : LiftedPrincipalBundle P 𝒜) (N : ℕ) := ThickeningData B.configCocycle.smoothSections B.equationCocycle.smoothSections B.fibreAlgebraCocycle.smoothSections B.negativeActionCocycle.smoothSections B.positiveActionCocycle.smoothSections N
def toExtendedFamily {N : ℕ} (ξ : B.negativeActionCocycle.smoothSections × RealCoordinateSpace N × RealCoordinateSpace N) : ThickenedTargetSpace 𝒜 V N := (ξ.1.1, ξ.2)
namespace DeformationPath
variable (𝒟 : DeformationPath B)
def thickenedState {N : ℕ} (t : ℝ) (u : B.configCocycle.smoothSections) (ξ : B.negativeActionCocycle.smoothSections × RealCoordinateSpace N × RealCoordinateSpace N) : StabilizedConfiguration 𝒜 r s V N :=
  ⟨t, 𝒟.configuration t u.1, ξ.2.1, ξ.2.2⟩
structure IsGeometricThickening (p : ThickeningChoice 𝒜 r s V) (Θ : B.SectionThickening p.numWords) : Prop where
  isEquivalentToCoordinateNorm_sectionScale : IsEquivalentToCoordinateNorm Θ.sectionScale
  isEquivalentToCoordinateNorm_positiveScale : IsEquivalentToCoordinateNorm Θ.targetScale
  zerothInnerEqIntegral_sectionScale : ZerothInnerEqIntegral (𝒟.metric 0).frameGeometry Θ.sectionScale
  volumeWeight_apply : ∀ t ψ a, ∀ x ∈ 𝒜.chartTarget a, (Θ.weight t ψ).1 a x = (((𝒟.metric t).frame a).volumeDensity x / ((𝒟.metric 0).frame a).volumeDensity x) • ψ.1 a x
  negativeAction_apply : ∀ g ψ a, ∀ x ∈ 𝒜.chartTarget a, (Θ.sectionRep g ψ).1 a x = (g.1 a x).negativePart (ψ.1 a x)
  positiveAction_apply : ∀ g φ a, ∀ x ∈ 𝒜.chartTarget a, (Θ.targetRep g φ).1 a x = (g.1 a x).positivePart (φ.1 a x)
  baseOperator_apply : ∀ t ψ a, ∀ x ∈ 𝒜.chartTarget a, (Θ.operator.baseOperator t ψ).1 a x = P.chiralOperatorAdjoint ((𝒟.metric t).frame a) (𝒟.referencePotential t a) (ψ.1 a) x
  coupling_apply : ∀ u ψ a, ∀ x ∈ 𝒜.chartTarget a, (Θ.operator.coupling u ψ).1 a x = -∑ i, P.adjointSymbol i (P.infinitesimalAction ((u.1 a x).fst i) (ψ.1 a x))
  wordSection_apply : ∀ i t u a, ∀ x ∈ 𝒜.chartTarget a, (Θ.thickeningSection i t u).1 a x = ((𝒟.metric t).wordValue p.shift (𝒟.configuration t u.1) (p.word i) a x).fst
  wordCurvature_apply : ∀ i t u a, ∀ x ∈ 𝒜.chartTarget a, (Θ.thickeningEquationSection i t u).1 a x =
    WithLp.toLp 2 (((𝒟.metric t).wordValue p.shift (𝒟.configuration t u.1) (p.word i) a x).snd.snd, 0)
  inclusion_apply : ∀ ψ a, ∀ x ∈ 𝒜.chartTarget a, (Θ.sectionInclusion ψ).1 a x = WithLp.toLp 2 (0, ψ.1 a x)
structure IsDeformationOperatorPair (Dp : AffineFirstOrderOperator B.configCocycle.smoothSections B.positiveFieldCocycle.smoothSections B.negativeFieldCocycle.smoothSections) (Dm : AffineFirstOrderOperator B.configCocycle.smoothSections B.negativeFieldCocycle.smoothSections B.positiveFieldCocycle.smoothSections) : Prop where
  eval_positive_eqOn : ∀ t u v, 𝒜.EqOnTargets (Dp.eval t u v).1 ((𝒟.metric t).localDeformationOperator (𝒟.configuration t u.1).potential v.1)
  eval_negative_eqOn : ∀ t u v, 𝒜.EqOnTargets (Dm.eval t u v).1 ((𝒟.metric t).localDeformationAdjoint (𝒟.configuration t u.1).potential v.1)
  coupling_positive_apply : ∀ u v a, ∀ x ∈ 𝒜.chartTarget a, (Dp.coupling u v).1 a x = P.deformationOperatorPerturbation (u.1 a x).fst (v.1 a x)
  coupling_negative_apply : ∀ u v a, ∀ x ∈ 𝒜.chartTarget a, (Dm.coupling u v).1 a x = P.adjointOperatorPerturbation (u.1 a x).fst (v.1 a x)
structure IsWordValue (m : ℝ) (w : OperatorWord 𝒜 r s V) (σX : InnerProductScale B.configCocycle.smoothSections) (σ : InnerProductScale B.positiveFieldCocycle.smoothSections)
    (F : ℝ → B.configCocycle.smoothSections → B.positiveFieldCocycle.smoothSections) : Prop where
  eqOn_wordValue : ∀ t u, 𝒜.EqOnTargets (F t u).1 ((𝒟.metric t).wordValue m (𝒟.configuration t u.1) w)
  lifts : σX.ExtendsSmoothly σ F
end DeformationPath
end

def ExistsDeformationOperators : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (P : QuaternionicRepresentation r s V), QuaternionicRepresentation.IsQuaternionicUnitary P → ∀ (B : LiftedPrincipalBundle P 𝒜) (𝒟 : DeformationPath B),
  B.positiveFieldCocycle.IsOrthogonalCocycle ∧ B.negativeFieldCocycle.IsOrthogonalCocycle ∧ ∃ Dp Dm, 𝒟.IsDeformationOperatorPair Dp Dm ∧
  ∀ (σX : InnerProductScale B.configCocycle.smoothSections) (σ : InnerProductScale B.positiveFieldCocycle.smoothSections) (σ' : InnerProductScale B.negativeFieldCocycle.smoothSections), IsEquivalentToCoordinateNorm σX → IsEquivalentToCoordinateNorm σ → IsEquivalentToCoordinateNorm σ' →
    Dp.IsAdmissible σX σ σ' ∧ Dm.IsAdmissible σX σ' σ
def DeformationOperatorsAdjointHypoelliptic : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (P : QuaternionicRepresentation r s V), QuaternionicRepresentation.IsQuaternionicUnitary P → ∀ (B : LiftedPrincipalBundle P 𝒜) (𝒟 : DeformationPath B),
  ∀ Dp Dm, 𝒟.IsDeformationOperatorPair Dp Dm → ∀ t,
  (∀ u v w, (𝒟.metric t).l2Inner (Dp.eval t u v).1 w.1 = (𝒟.metric t).l2Inner v.1 (Dm.eval t u w).1) ∧
  ∀ (σ : InnerProductScale B.positiveFieldCocycle.smoothSections) (σ' : InnerProductScale B.negativeFieldCocycle.smoothSections), IsEquivalentToCoordinateNorm σ → IsEquivalentToCoordinateNorm σ' →
    InnerProductScale.HasEllipticRegularity σ σ' 1 (Dp.baseOperator t) ∧ InnerProductScale.HasEllipticRegularity σ' σ 1 (Dm.baseOperator t) ∧ InnerProductScale.algebraicIndex (Dp.baseOperator t) + InnerProductScale.algebraicIndex (Dm.baseOperator t) = 0
def VolumeDensityRatioWeight : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (P : QuaternionicRepresentation r s V), QuaternionicRepresentation.IsQuaternionicUnitary P → ∀ (B : LiftedPrincipalBundle P 𝒜) (𝒟 : DeformationPath B),
  ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  (κ : TransitionCocycle 𝒜 W), κ.IsOrthogonalCocycle → ∃ w : ℝ → κ.smoothSections →ₗ[ℝ] κ.smoothSections,
    (∀ t ψ a, ∀ x ∈ 𝒜.chartTarget a, (w t ψ).1 a x = (((𝒟.metric t).frame a).volumeDensity x / ((𝒟.metric 0).frame a).volumeDensity x) • ψ.1 a x) ∧
    ∀ σ : InnerProductScale κ.smoothSections, IsEquivalentToCoordinateNorm σ → σ.IsSmoothZerothOrderPath σ w ∧ (ZerothInnerEqIntegral (𝒟.metric 0).frameGeometry σ → ∀ t,
      (∀ ψ ψ', σ.innerForm 0 (w t ψ) ψ' = (𝒟.metric t).l2Inner ψ.1 ψ'.1) ∧ ∃ c > 0, ∀ ψ, c * σ.innerForm 0 ψ ψ ≤ σ.innerForm 0 (w t ψ) ψ)
def ExistsWordValueLift : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (P : QuaternionicRepresentation r s V), QuaternionicRepresentation.IsQuaternionicUnitary P → ∀ (B : LiftedPrincipalBundle P 𝒜) (𝒟 : DeformationPath B),
  ∀ (m : ℝ), 0 < m → ∀ (σX : InnerProductScale B.configCocycle.smoothSections) (σ : InnerProductScale B.positiveFieldCocycle.smoothSections), IsEquivalentToCoordinateNorm σX → IsEquivalentToCoordinateNorm σ →
  ∀ w : OperatorWord 𝒜 r s V, w.IsAdmissible B → ∃ F, 𝒟.IsWordValue m w σX σ F
def WordValueDerivGaugeCovariant : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (P : QuaternionicRepresentation r s V), QuaternionicRepresentation.IsQuaternionicUnitary P → ∀ (B : LiftedPrincipalBundle P 𝒜) (𝒟 : DeformationPath B),
  ∀ (m : ℝ), 0 < m → ∀ (σX : InnerProductScale B.configCocycle.smoothSections) (σ : InnerProductScale B.positiveFieldCocycle.smoothSections), IsEquivalentToCoordinateNorm σX → IsEquivalentToCoordinateNorm σ →
  ∀ w : OperatorWord 𝒜 r s V, w.IsAdmissible B → ∀ F, 𝒟.IsWordValue m w σX σ F → ∀ t u,
    (∀ v, ∃ F', σ.HasDirectionalDerivAtLevelZero (F t) u v F' ∧ 𝒜.EqOnTargets F'.1 ((𝒟.metric t).wordValueDeriv m (𝒟.configuration t u.1) v.1 w)) ∧
    ∀ g (u' : B.configCocycle.smoothSections), B.IsGaugeTransformation g → 𝒜.EqOnTargets (𝒟.configuration t u'.1).potential ((𝒟.metric t).applyGauge g (𝒟.configuration t u.1)).potential →
      𝒜.EqOnTargets (𝒟.configuration t u'.1).matterField ((𝒟.metric t).applyGauge g (𝒟.configuration t u.1)).matterField →
      ∀ a, ∀ x ∈ 𝒜.chartTarget a, (F t u').1 a x = P.positiveGaugeAction (g a x) ((F t u).1 a x)
def GeometricThickeningExists : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (P : QuaternionicRepresentation r s V), QuaternionicRepresentation.IsQuaternionicUnitary P → ∀ (B : LiftedPrincipalBundle P 𝒜) (𝒟 : DeformationPath B),
  ∀ p : ThickeningChoice 𝒜 r s V, p.IsAdmissible B → ∃ Θ : B.SectionThickening p.numWords, 𝒟.IsGeometricThickening p Θ
def GeometricThickeningAdmissibleWithIndex : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (P : QuaternionicRepresentation r s V), QuaternionicRepresentation.IsQuaternionicUnitary P → ∀ (B : LiftedPrincipalBundle P 𝒜) (𝒟 : DeformationPath B),
  ∀ (𝒮 : B.ScaledSystem), 𝒟.IsGeometric 𝒮 → ∀ p : ThickeningChoice 𝒜 r s V, p.IsAdmissible B → ∀ Θ : B.SectionThickening p.numWords,
  𝒟.IsGeometricThickening p Θ → Θ.IsAdmissible 𝒮 ∧ ∀ t, InnerProductScale.algebraicIndex (Θ.operator.baseOperator t) = -B.spinorPair.index (𝒟.metric t).frameGeometry
def GeometricThickeningFormulas : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (P : QuaternionicRepresentation r s V), QuaternionicRepresentation.IsQuaternionicUnitary P → ∀ (B : LiftedPrincipalBundle P 𝒜) (𝒟 : DeformationPath B),
  ∀ (𝒮 : B.ScaledSystem), 𝒟.IsGeometric 𝒮 → ∀ p : ThickeningChoice 𝒜 r s V, p.IsAdmissible B → ∀ Θ : B.SectionThickening p.numWords,
  𝒟.IsGeometricThickening p Θ → ∀ t (u : B.configCocycle.smoothSections),
  (∀ ξ, Θ.kernelOperator t u ξ = 0 ↔ toExtendedFamily ξ ∈ p.chiralAdjointSolutionSet (𝒟.metric t) (𝒟.configuration t u.1)) ∧
  (∀ ξ ξ', Θ.innerProduct t ξ ξ' = ThickeningChoice.spinorParameterInner (𝒟.metric t) (toExtendedFamily ξ) (toExtendedFamily ξ')) ∧
  (∀ ξ a, ∀ x ∈ 𝒜.chartTarget a, (Θ.perturbation t u ξ).1 a x =
    WithLp.toLp 2 ((p.wordCombination (𝒟.metric t) (𝒟.configuration t u.1) ξ.2.2 a x).snd.snd, ξ.1.1 a x)) ∧
  (∀ ξ v, ∃ y' h', 𝒮.equationScale.HasDirectionalDerivAtLevelZero (fun w => Θ.perturbation t w ξ) u v y' ∧ Θ.targetScale.HasDirectionalDerivAtLevelZero (fun w => Θ.kernelOperator t w ξ) u v h' ∧
    ∀ a, ∀ x ∈ 𝒜.chartTarget a, y'.1 a x = WithLp.toLp 2 ((p.wordCombinationDeriv (𝒟.metric t) (𝒟.configuration t u.1) ξ.2.2 v.1 a x).snd.snd, 0) ∧
      h'.1 a x = -∑ i, P.adjointSymbol i (P.infinitesimalAction ((v.1 a x).fst i) (ξ.1.1 a x)) -
        (p.wordCombinationDeriv (𝒟.metric t) (𝒟.configuration t u.1) ξ.2.1 v.1 a x).fst) ∧
  (∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ ξ, (Θ.kernelOperator t u ξ).1 a x = P.chiralOperatorAdjoint ((𝒟.metric t).frame a) ((𝒟.configuration t u.1).potential a) (ξ.1.1 a) x -
    (p.wordCombination (𝒟.metric t) (𝒟.configuration t u.1) ξ.2.1 a x).fst) ∧
  ∀ (g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)) (w : B.fibreAlgebraCocycle.smoothSections), (∀ a, ∀ x ∈ 𝒜.chartTarget a, w.1 a x = P.gaugeToFibreAlgebra (g a x)) → ∀ ψ a, ∀ x ∈ 𝒜.chartTarget a,
    (Θ.sectionRep w ψ).1 a x = P.groupAction (g a x) (ψ.1 a x)
end MonopoleEquations
