import MonopoleEquations.WeightedAnalysis.ModelCoefficientProperties
import MonopoleEquations.RadialAndCylinderGauges.BranchedExtensionAndTypes
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

def ExistsSectionOfRapidRemainder : Prop := ∀ D : CouplingPath, CouplingPath.IsAdmissible D →
  (∀ (G : ℂ → ModelFibreAlgebra) (c : ℝ) (w : ModelFibreAlgebra), w ∈ D.fibreAlgebraLimitSubspace → (∀ z ∈ originComplement, G z = fibreNegationSymmetry (G (-z))) →
    IsRapidlyDecaying (fun z => (connectionWeight z)⁻¹ • (G z - c • fibreOne - diskCutoff z • D.fibreAlgebraAngularTransport w z)) →
    ∃ g : D.FibreAlgebraSectionSpace, scalarPart g = c ∧ limitValue g = w ∧ ∀ z ∈ originComplement, fibreAlgebraFunction g z = G z) ∧
  ∀ (ξ : ℂ → GaugeAlgebra) (ζ : GaugeAlgebra), ζ ∈ D.gaugeAlgebraLimitSubspace → (∀ z ∈ originComplement, ξ z = gaugeNegationSymmetry (ξ (-z))) →
    IsRapidlyDecaying (fun z => (connectionWeight z)⁻¹ • (ξ z - diskCutoff z • D.gaugeAlgebraAngularTransport ζ z)) → ∃ g : D.GaugeAlgebraSectionSpace, g.1.1 = ζ ∧ ∀ z ∈ originComplement, gaugeAlgebraFunction g z = ξ z
def ExistsFibreAlgebraOperations : Prop := ∀ D : CouplingPath, CouplingPath.IsAdmissible D → ∃ (mul : D.FibreAlgebraSectionSpace →ₗ[ℝ] D.FibreAlgebraSectionSpace →ₗ[ℝ] D.FibreAlgebraSectionSpace) (st : D.FibreAlgebraSectionSpace →ₗ[ℝ] D.FibreAlgebraSectionSpace) (j : D.GaugeAlgebraSectionSpace →ₗ[ℝ] D.FibreAlgebraSectionSpace)
  (jl : D.FibreAlgebraSectionSpace →ₗ[ℝ] D.GaugeAlgebraSectionSpace) (ρL : D.FibreAlgebraSectionSpace →ₗ[ℝ] D.GaugeAlgebraSectionSpace →ₗ[ℝ] D.GaugeAlgebraSectionSpace),
  (∀ g h, scalarPart (mul g h) = scalarPart g * scalarPart h ∧ limitValue (mul g h) = scalarPart g • limitValue h + scalarPart h • limitValue g + (limitValue g).mul (limitValue h) ∧
    ∀ z ∈ originComplement, fibreAlgebraFunction (mul g h) z = (fibreAlgebraFunction g z).mul (fibreAlgebraFunction h z)) ∧
  (∀ g, scalarPart (st g) = scalarPart g ∧ limitValue (st g) = (limitValue g).star ∧ ∀ z ∈ originComplement, (st g).2.1 z = (g.2.1 z).star) ∧
  (∀ ξ, scalarPart (j ξ) = 0 ∧ limitValue (j ξ) = bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra ξ.1.1 ∧ ∀ z ∈ originComplement, (j ξ).2.1 z = bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra (ξ.2.1 z)) ∧
  (∀ g, (jl g).1.1 = InfinitesimalGaugeAlgebra.ofGaugeAlgebra (limitValue g).gaugePart ∧ ∀ z ∈ originComplement, (jl g).2.1 z = InfinitesimalGaugeAlgebra.ofGaugeAlgebra (g.2.1 z).gaugePart) ∧
  ∀ g ξ, (ρL g ξ).1.1 = scalarPart g • ξ.1.1 + (limitValue g).adjointPart ξ.1.1 ∧ ∀ z ∈ originComplement, gaugeAlgebraFunction (ρL g ξ) z = (fibreAlgebraFunction g z).adjointPart (gaugeAlgebraFunction ξ z)
def CovariantDerivExplicitForm : Prop := ∀ D : CouplingPath, CouplingPath.IsAdmissible D → ∃ (γ : Fin 2 → ModelFibreAlgebra →L[ℝ] FibreTensorSpace) (γs : Fin 2 → FibreTensorSpace →L[ℝ] ModelFibreAlgebra) (B : ℝ → ℂ → ModelFibreAlgebra →L[ℝ] FibreTensorSpace),
  IsScaledDerivBoundedFamily 0 B ∧ (∀ i, γ i ∘L fibreNegationSymmetry = -fibreTensorNegationSymmetry ∘L γ i) ∧ (∀ s, ∀ z ∈ originComplement, B s z ∘L fibreNegationSymmetry = fibreTensorNegationSymmetry ∘L B s (-z)) ∧
  (∀ s, IsOrthonormalAnticommuting γ ∧ IsGloballyCoercive fibreNegationSymmetry γ (B s)) ∧
  (∀ i τ, γs i τ = τ.fst (![0, 2] i)) ∧
  (∀ s, ∀ z ∈ originComplement, z ∈ innerDisk → ∀ w, (z.re / ‖z‖) • γs 0 (B s z w) + (z.im / ‖z‖) • γs 1 (B s z w) =
    (lengthScale z * (z.re / ‖z‖ * partialLogDeriv connectionWeight z 0 + z.im / ‖z‖ * partialLogDeriv connectionWeight z 1)) • w) ∧
  (∀ s, ∀ z ∈ outsideUnitDisk, ∀ w i, γs i (B s z w) = partialLogDeriv connectionWeight z i • w) ∧
  (∀ s (u : ℂ → ModelFibreAlgebra), ∀ z ∈ originComplement, DifferentiableAt ℝ u z → (∀ i, γs i (firstOrderOperator γ (B s) u z) =
      lengthScale z • fderiv ℝ u z (coordDirection i) + γs i (B s z (u z))) ∧
    D.gaugeCovariantDerivative s 0 (fun x => connectionWeight x • u x) z = slowWeight z • firstOrderOperator γ (B s) u z) ∧
  (∀ s (c c' a : ℝ) (G G' : ℂ → ModelFibreAlgebra), ∀ z ∈ originComplement, DifferentiableAt ℝ G z → DifferentiableAt ℝ G' z →
    D.gaugeCovariantDerivative s (c + a * c') (G + a • G') z = D.gaugeCovariantDerivative s c G z + a • D.gaugeCovariantDerivative s c' G' z) ∧
  (∀ s, ∀ z ∈ originComplement, D.gaugeCovariantDerivative s 1 (fun _ => fibreOne) z = 0) ∧
  ∀ w ∈ D.fibreAlgebraLimitSubspace, (∀ p, IsScaledDerivBoundedFamily p fun s => D.gaugeCovariantDerivative s 0 fun x => diskCutoff x • D.fibreAlgebraAngularTransport w x) ∧
    ∀ s, ∀ z ∈ originComplement, D.gaugeCovariantDerivative s 0 (fun x => diskCutoff x • D.fibreAlgebraAngularTransport w x) z = fibreTensorNegationSymmetry (D.gaugeCovariantDerivative s 0 (fun x => diskCutoff x • D.fibreAlgebraAngularTransport w x) (-z)) ∧
      (‖z‖ < 1 / 2 ∨ 1 < ‖z‖ → D.gaugeCovariantDerivative s 0 (fun x => diskCutoff x • D.fibreAlgebraAngularTransport w x) z = 0)
def QuadraticTermForm : Prop := ∀ D : CouplingPath, CouplingPath.IsAdmissible D → ∃ (βQ : ℝ → ℂ → FieldSpace →L[ℝ] FieldSpace →L[ℝ] EquationSpace) (βE : ℝ → ℂ → FieldSpace →L[ℝ] FieldSpace →L[ℝ] GaugeAlgebra),
  IsScaledDerivBoundedFamily 0 βQ ∧ IsScaledDerivBoundedFamily 0 βE ∧ (∀ p, IsScaledDerivBoundedFamily p fun s z => D.equationNormalization s z (fieldEquations D.couplings (D.warpedMetricAt s) (D.referenceConfigurationAt s) z)) ∧ ∀ s, ∀ z ∈ originComplement,
    (∀ u v, βQ s z u v = D.equationNormalization s z (bifundamentalDoubletFirstRep.equationQuadraticPart D.couplings (D.fieldNormalization s z u) (D.fieldNormalization s z v)) ∧
      βE s z u v = D.gaugeNormalization s z (D.gaugeFixingQuadratic (D.fieldNormalization s z u) (D.fieldNormalization s z v)) ∧
      βQ s z (fieldNegationSymmetry u) (fieldNegationSymmetry v) = equationNegationSymmetry (βQ s (-z) u v) ∧ βE s z (fieldNegationSymmetry u) (fieldNegationSymmetry v) = gaugeNegationSymmetry (βE s (-z) u v)) ∧
    D.equationNormalization s z (fieldEquations D.couplings (D.warpedMetricAt s) (D.referenceConfigurationAt s) z) = equationNegationSymmetry (D.equationNormalization s (-z) (fieldEquations D.couplings (D.warpedMetricAt s) (D.referenceConfigurationAt s) (-z))) ∧
    (‖z‖ < 1 / 2 ∨ 1 < ‖z‖ → fieldEquations D.couplings (D.warpedMetricAt s) (D.referenceConfigurationAt s) z = 0)
def ExistsConcreteRealization : Prop := ∀ D : CouplingPath, CouplingPath.IsAdmissible D → ∃ 𝒮 : D.GaugeSliceSystem, D.IsConcreteRealization 𝒮
def AlgebraOperationsBounded : Prop := ∀ D : CouplingPath, CouplingPath.IsAdmissible D → ∀ 𝒮 : CouplingPath.GaugeSliceSystem D, CouplingPath.IsConcreteRealization D 𝒮 →
  𝒮.algebraScale.IsAdmissible ∧ 𝒮.infinitesimalScale.IsAdmissible ∧ 𝒮.algebraScale.IsTameBilinear 𝒮.algebraScale 𝒮.algebraScale 𝒮.mul ∧ 𝒮.algebraScale.IsTameBilinear 𝒮.infinitesimalScale 𝒮.infinitesimalScale 𝒮.infinitesimalGaugeAction ∧
  (∀ k, 𝒮.algebraScale.IsBoundedLinear 𝒮.algebraScale k k 𝒮.star) ∧ (∀ k, 𝒮.infinitesimalScale.IsBoundedLinear 𝒮.algebraScale k k 𝒮.ofInfinitesimalGauge) ∧ ∀ k, 𝒮.algebraScale.IsBoundedLinear 𝒮.infinitesimalScale k k 𝒮.toInfinitesimalGauge
def ActionOperationsBounded : Prop := ∀ D : CouplingPath, CouplingPath.IsAdmissible D → ∀ 𝒮 : CouplingPath.GaugeSliceSystem D, CouplingPath.IsConcreteRealization D 𝒮 →
  𝒮.algebraScale.IsTameBilinear 𝒮.configScale 𝒮.configScale 𝒮.configAction ∧ 𝒮.algebraScale.IsTameBilinear 𝒮.equationScale 𝒮.equationScale 𝒮.equationAction ∧ 𝒮.algebraScale.IsTameBilinear 𝒮.sliceScale 𝒮.sliceScale 𝒮.gaugeFixingAction ∧
  𝒮.formScale.IsTameBilinear 𝒮.algebraScale 𝒮.configScale 𝒮.inhomogeneousTerm ∧ 𝒮.algebraScale.IsTameBilinear 𝒮.configScale 𝒮.formScale 𝒮.configRightMul ∧ 𝒮.configScale.IsTameBilinear 𝒮.algebraScale 𝒮.formScale 𝒮.configLeftMul
def OperatorsSmoothInParameter : Prop := ∀ D : CouplingPath, CouplingPath.IsAdmissible D → ∀ 𝒮 : CouplingPath.GaugeSliceSystem D, CouplingPath.IsConcreteRealization D 𝒮 →
  𝒮.configScale.IsSmoothBilinearPath 𝒮.configScale 𝒮.equationScale 𝒮.equationQuadratic ∧ 𝒮.configScale.IsSmoothBilinearPath 𝒮.configScale 𝒮.sliceScale 𝒮.gaugeFixingQuadratic ∧ 𝒮.algebraScale.IsSmoothFirstOrderPath 𝒮.formScale 𝒮.covariantDeriv ∧
  𝒮.configScale.IsSmoothFirstOrderPath 𝒮.equationScale 𝒮.equationLinear ∧ 𝒮.configScale.IsSmoothFirstOrderPath 𝒮.sliceScale 𝒮.gaugeFixingLinear ∧ ∀ k, ContDiff ℝ ∞ fun t => 𝒮.equationScale.toCompletedLevel k (𝒮.equationConst t)
def RealizationAlgebraicIdentities : Prop := ∀ D : CouplingPath, CouplingPath.IsAdmissible D → ∀ 𝒮 : CouplingPath.GaugeSliceSystem D, CouplingPath.IsConcreteRealization D 𝒮 →
  (∀ g h : D.FibreAlgebraSectionSpace, (∀ z ∈ originComplement, fibreAlgebraFunction g z = fibreAlgebraFunction h z) → g = h) ∧
  (∀ z ∈ originComplement, fibreAlgebraFunction 𝒮.one z = fibreOne ∧ (∀ g, fibreAlgebraFunction (𝒮.star g) z = (fibreAlgebraFunction g z).star) ∧
    (∀ ξ, fibreAlgebraFunction (𝒮.ofInfinitesimalGauge ξ) z = bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra (gaugeAlgebraFunction ξ z)) ∧ ∀ g, gaugeAlgebraFunction (𝒮.toInfinitesimalGauge g) z = InfinitesimalGaugeAlgebra.ofGaugeAlgebra (gaugeTransformation g z)) ∧
  (∀ ξ, 𝒮.toInfinitesimalGauge (𝒮.ofInfinitesimalGauge ξ) = ξ) ∧ (∀ g h k, 𝒮.mul (𝒮.mul g h) k = 𝒮.mul g (𝒮.mul h k)) ∧
  (∀ g, 𝒮.mul 𝒮.one g = g ∧ 𝒮.mul g 𝒮.one = g) ∧
  ((∀ u, 𝒮.configAction 𝒮.one u = u) ∧ (∀ y, 𝒮.equationAction 𝒮.one y = y) ∧ ∀ ξ, 𝒮.infinitesimalGaugeAction 𝒮.one ξ = ξ) ∧
  (∀ g h, (∀ u, 𝒮.configAction (𝒮.mul g h) u = 𝒮.configAction g (𝒮.configAction h u)) ∧
    (∀ y, 𝒮.equationAction (𝒮.mul g h) y = 𝒮.equationAction g (𝒮.equationAction h y)) ∧ ∀ ξ, 𝒮.infinitesimalGaugeAction (𝒮.mul g h) ξ = 𝒮.infinitesimalGaugeAction g (𝒮.infinitesimalGaugeAction h ξ)) ∧
  (∀ ξ, 𝒮.gaugeFixingAction 𝒮.one ξ = ξ) ∧ (∀ g h ξ, 𝒮.gaugeFixingAction (𝒮.mul g h) ξ = 𝒮.gaugeFixingAction g (𝒮.gaugeFixingAction h ξ)) ∧
  (∀ t, 𝒮.covariantDeriv t 𝒮.one = 0) ∧ 𝒮.one ∈ 𝒮.gaugeGroup ∧ (∀ g ∈ 𝒮.gaugeGroup, ∀ h ∈ 𝒮.gaugeGroup, 𝒮.mul g h ∈ 𝒮.gaugeGroup) ∧
  (∀ g ∈ 𝒮.gaugeGroup, 𝒮.star g ∈ 𝒮.gaugeGroup ∧ 𝒮.mul g (𝒮.star g) = 𝒮.one ∧ 𝒮.mul (𝒮.star g) g = 𝒮.one) ∧
  ∀ g ∈ 𝒮.gaugeGroup, IsSmoothUnitaryGauge originComplement (gaugeTransformation g) ∧ ∀ h ∈ 𝒮.gaugeGroup, ∀ z ∈ originComplement, gaugeTransformation (𝒮.mul g h) z = gaugeTransformation g z * gaugeTransformation h z
def RealizationFieldEquationFormulas : Prop := ∀ D : CouplingPath, CouplingPath.IsAdmissible D → ∀ 𝒮 : CouplingPath.GaugeSliceSystem D, CouplingPath.IsConcreteRealization D 𝒮 →
  ∀ s (u : rapidEquivariantSubmodule fieldNegationSymmetry), ContDiffOn ℝ ∞ (D.configuration s u.1) originComplement ∧ ContDiffOn ℝ ∞ (D.variation s u.1) originComplement ∧
  (∀ u' : rapidEquivariantSubmodule fieldNegationSymmetry, (∀ z ∈ originComplement, D.configuration s u.1 z = D.configuration s u'.1 z) → u = u') ∧ ∀ z ∈ originComplement,
  (D.fieldNormalization s z).IsInvertible ∧ (D.equationNormalization s z).IsInvertible ∧ (D.gaugeNormalization s z).IsInvertible ∧
  (∀ g ∈ 𝒮.gaugeGroup, D.configuration s (𝒮.gaugeAct s g u).1 z = planarGaugeAction (D.warpedMetricAt s) (gaugeTransformation g) (D.configuration s u.1) z ∧
    D.variation s (𝒮.configAction g u).1 z = fieldSymmetryAction (1, 1, gaugeTransformation g z) (D.variation s u.1 z)) ∧
  (𝒮.equation s u).1 z = D.equationNormalization s z (fieldEquations D.couplings (D.warpedMetricAt s) (D.configuration s u.1) z) ∧
  (∀ v, (𝒮.equationDeriv s u v).1 z = D.equationNormalization s z (linearizedEquations D.couplings (D.warpedMetricAt s) (D.configuration s u.1) (D.variation s v.1) z) ∧
    (𝒮.gaugeFixing s u v).1 z = D.gaugeNormalization s z (gaugeFixingCondition D.couplings (D.warpedMetricAt s) (D.configuration s u.1) (D.variation s v.1) z)) ∧
  ∀ ξ, D.variation s (𝒮.infinitesimalAction s u ξ).1 z = planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.configuration s u.1) (gaugeAlgebraFunction ξ) z
def PlanarGaugeEquivariance : Prop := ∀ D : CouplingPath, CouplingPath.IsAdmissible D → ∀ 𝒮 : CouplingPath.GaugeSliceSystem D, CouplingPath.IsConcreteRealization D 𝒮 →
  (∀ t, ∀ g ∈ 𝒮.gaugeGroup, ∀ h ∈ 𝒮.gaugeGroup, ∀ u, 𝒮.gaugeAct t (𝒮.mul g h) u = 𝒮.gaugeAct t g (𝒮.gaugeAct t h u)) ∧
  (∀ t, ∀ g ∈ 𝒮.gaugeGroup, ∀ u, 𝒮.equation t (𝒮.gaugeAct t g u) = 𝒮.equationAction g (𝒮.equation t u)) ∧
  (∀ t, ∀ g ∈ 𝒮.gaugeGroup, ∀ u v, 𝒮.gaugeFixing t (𝒮.gaugeAct t g u) (𝒮.configAction g v) = 𝒮.gaugeFixingAction g (𝒮.gaugeFixing t u v)) ∧
  (∀ t, ∀ g ∈ 𝒮.gaugeGroup, ∀ u ξ, 𝒮.infinitesimalAction t (𝒮.gaugeAct t g u) (𝒮.infinitesimalGaugeAction g ξ) = 𝒮.configAction g (𝒮.infinitesimalAction t u ξ)) ∧
  ∀ t, ∀ g ∈ 𝒮.gaugeGroup, ∀ u, 𝒮.covariantDeriv t g = 𝒮.configRightMul g u - 𝒮.configLeftMul (𝒮.gaugeAct t g u) g
def CovariantDerivEllipticRegularity : Prop := ∀ D : CouplingPath, CouplingPath.IsAdmissible D → ∀ 𝒮 : CouplingPath.GaugeSliceSystem D, CouplingPath.IsConcreteRealization D 𝒮 →
  (∀ t k, ∃ C, ∀ g, 𝒮.algebraScale.levelNorm (k + 1) g ≤ C * (𝒮.formScale.levelNorm k (𝒮.covariantDeriv t g) + 𝒮.algebraScale.levelNorm k g)) ∧
  ∀ t k (x : 𝒮.algebraScale.CompletedLevel (k + 1)) (y : 𝒮.formScale.CompletedLevel (k + 1)),
    𝒮.algebraScale.continuousExtension 𝒮.formScale (k + 1) k (𝒮.covariantDeriv t) x = 𝒮.formScale.inclusion (k + 1) k y →
    ∃ z : 𝒮.algebraScale.CompletedLevel (k + 2), 𝒮.algebraScale.inclusion (k + 2) (k + 1) z = x
def GaugeNormBound : Prop := ∀ D : CouplingPath, CouplingPath.IsAdmissible D → ∀ 𝒮 : CouplingPath.GaugeSliceSystem D, CouplingPath.IsConcreteRealization D 𝒮 →
  ∀ T : ℝ, ∃ C, ∀ t, |t| ≤ T → ∀ g ∈ 𝒮.gaugeGroup, ∀ u,
  𝒮.algebraScale.levelNorm 0 g ≤ C * (1 + 𝒮.configScale.levelNorm 0 u + 𝒮.configScale.levelNorm 0 (𝒮.gaugeAct t g u))
def ExistsCompletedEvaluation : Prop := ∀ D : CouplingPath, CouplingPath.IsAdmissible D → ∀ 𝒮 : CouplingPath.GaugeSliceSystem D, CouplingPath.IsConcreteRealization D 𝒮 →
  ∀ m : ℕ, 7 ≤ m → ∃ (E : ℂ → 𝒮.algebraScale.CompletedLevel m →L[ℝ] ModelFibreAlgebra) (c : 𝒮.algebraScale.CompletedLevel m →L[ℝ] ℝ) (C : ℝ),
  (∀ g, c (𝒮.algebraScale.toCompletedLevel m g) = scalarPart g ∧ ∀ z ∈ originComplement, E z (𝒮.algebraScale.toCompletedLevel m g) = fibreAlgebraFunction g z) ∧ (∀ z ∈ originComplement, ‖E z‖ ≤ C) ∧
  (∀ x, (∀ z ∈ originComplement, E z x = 0) → x = 0) ∧
  (∀ x y, c (𝒮.algebraScale.bilinearExtension 𝒮.algebraScale 𝒮.algebraScale m m m 𝒮.mul x y) = c x * c y ∧
    ∀ z ∈ originComplement, E z (𝒮.algebraScale.bilinearExtension 𝒮.algebraScale 𝒮.algebraScale m m m 𝒮.mul x y) = (E z x).mul (E z y)) ∧
  ∀ x, ∀ z ∈ originComplement, E z (𝒮.infinitesimalScale.continuousExtension 𝒮.algebraScale m m 𝒮.ofInfinitesimalGauge (𝒮.algebraScale.continuousExtension 𝒮.infinitesimalScale m m 𝒮.toInfinitesimalGauge x)) = bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra (InfinitesimalGaugeAlgebra.ofGaugeAlgebra (E z x).gaugePart)
def GaugeGroupExponentialChart : Prop := ∀ D : CouplingPath, CouplingPath.IsAdmissible D → ∀ 𝒮 : CouplingPath.GaugeSliceSystem D, CouplingPath.IsConcreteRealization D 𝒮 → ∀ m, 9 ≤ m →
  (∀ g, 𝒮.algebraScale.toCompletedLevel m g ∈ closure (𝒮.algebraScale.toCompletedLevel m '' 𝒮.gaugeGroup) → g ∈ 𝒮.gaugeGroup) ∧
  (∀ ξ, 𝒮.expCompletedLevel m (𝒮.algebraScale.toCompletedLevel m (𝒮.ofInfinitesimalGauge ξ)) ∈ 𝒮.algebraScale.toCompletedLevel m '' 𝒮.gaugeGroup) ∧
  ∃ ε > 0, ∀ η : 𝒮.algebraScale.CompletedLevel m, ‖η‖ < ε → 𝒮.expCompletedLevel m η ∈ 𝒮.algebraScale.toCompletedLevel m '' 𝒮.gaugeGroup → η ∈ range (𝒮.infinitesimalScale.continuousExtension 𝒮.algebraScale m m 𝒮.ofInfinitesimalGauge)
def DeformationTargetSplitting : Prop := ∀ D : CouplingPath, CouplingPath.IsAdmissible D → ∀ 𝒮 : CouplingPath.GaugeSliceSystem D, CouplingPath.IsConcreteRealization D 𝒮 →
  ∀ sW : InnerProductScale (rapidEquivariantSubmodule deformationNegationSymmetry), IsStandardScale sW → ∃ (qY : rapidEquivariantSubmodule deformationNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule equationNegationSymmetry) (qM : rapidEquivariantSubmodule deformationNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule gaugeNegationSymmetry)
  (jY : rapidEquivariantSubmodule equationNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule deformationNegationSymmetry) (jM : rapidEquivariantSubmodule gaugeNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule deformationNegationSymmetry), WeightedPuncturedPlane.RepresentsMultiplication qY (fun _ => deformationEquationProj) ∧ WeightedPuncturedPlane.RepresentsMultiplication qM (fun _ => deformationGaugeProj) ∧
  WeightedPuncturedPlane.RepresentsMultiplication jY (fun _ => deformationEquationIncl) ∧ WeightedPuncturedPlane.RepresentsMultiplication jM (fun _ => deformationGaugeIncl) ∧ sW.IsAdmissible ∧ sW.OrthogonalSplitting 𝒮.equationScale 𝒮.sliceScale qY qM jY jM ∧
  ∀ s (u : rapidEquivariantSubmodule fieldNegationSymmetry), ∃ K : ℂ → FieldSpace →L[ℝ] DeformationTarget, IsRapidlyDecaying K ∧ (∀ z ∈ originComplement, K z ∘L fieldNegationSymmetry = deformationNegationSymmetry ∘L K (-z)) ∧
    WeightedPuncturedPlane.RepresentsFirstOrderOperator (jY ∘ₗ 𝒮.equationDeriv s u + jM ∘ₗ 𝒮.gaugeFixing s u) symbol (fun z => D.modelCoefficient s z + K z) ∧ (u = 0 → K = 0) ∧
    ∀ v : ℂ → FieldSpace, ∀ z ∈ originComplement, DifferentiableAt ℝ v z →
      D.normalizedDeformationOperator s (D.configuration s u.1) v z = slowWeight z • firstOrderOperator symbol (fun z => D.modelCoefficient s z + K z) v z
def IsEllipticEverywhere : Prop := ∀ D : CouplingPath, CouplingPath.IsAdmissible D → ∀ 𝒮 : CouplingPath.GaugeSliceSystem D, CouplingPath.IsConcreteRealization D 𝒮 → ∀ t u, 𝒮.IsEllipticAt t u
def SymmetricModelIndexZero : Prop := ∀ D : CouplingPath, CouplingPath.IsAdmissible D → ∀ (sX : InnerProductScale (rapidEquivariantSubmodule fieldNegationSymmetry)) (sW : InnerProductScale (rapidEquivariantSubmodule deformationNegationSymmetry)), IsStandardScale sX → IsStandardScale sW →
  ∀ s (T₀ : rapidEquivariantSubmodule fieldNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule deformationNegationSymmetry), WeightedPuncturedPlane.RepresentsFirstOrderOperator T₀ symbol (D.symmetricModelPart s) → InnerProductScale.algebraicIndex T₀ = 0
def IsOrientedEverywhere : Prop := ∀ D : CouplingPath, CouplingPath.IsAdmissible D → ∀ 𝒮 : CouplingPath.GaugeSliceSystem D, CouplingPath.IsConcreteRealization D 𝒮 → ∀ t, 𝒮.IsComplexOrientableAt t
def GaugeFixingIntegrationByParts : Prop := ∀ D : CouplingPath, CouplingPath.IsAdmissible D → ∀ s (c v : ℂ → FieldSpace) (ξ : ℂ → GaugeAlgebra), ContDiffOn ℝ ∞ c originComplement → ContDiffOn ℝ ∞ v originComplement →
  ContDiffOn ℝ ∞ ξ originComplement → ∀ z ∈ originComplement,
  (couplingWeightedInner D.couplings (gaugeFixingCondition D.couplings (D.warpedMetricAt s) c v z) (ξ z) + (∑ i, couplingWeightedInner D.couplings ((v z).fst i) ((planarInfinitesimalGaugeAction (D.warpedMetricAt s) c ξ z).fst i) +
      2 * ⟪(v z).snd, (planarInfinitesimalGaugeAction (D.warpedMetricAt s) c ξ z).snd⟫)) * (D.warpedMetricAt s).volumeDensity z =
    -(derivAlongReal (fun x => (D.warpedMetricAt s).fiberWarpProduct x * couplingWeightedInner D.couplings (potentialRe (D.warpedMetricAt s) v x) (ξ x)) z +
      derivAlongImag (fun x => (D.warpedMetricAt s).fiberWarpProduct x * couplingWeightedInner D.couplings (potentialIm (D.warpedMetricAt s) v x) (ξ x)) z)
def InfinitesimalActionIrreducible : Prop := ∀ D : CouplingPath, CouplingPath.IsAdmissible D → ∀ 𝒮 : CouplingPath.GaugeSliceSystem D, CouplingPath.IsConcreteRealization D 𝒮 →
  (∀ t u ξ, 𝒮.gaugeFixing t u (𝒮.infinitesimalAction t u ξ) = 0 → 𝒮.infinitesimalAction t u ξ = 0) ∧ ∀ t u, 𝒮.IsIrreducible t u
def FluxFreeHarmonicVanishes : Prop := ∀ D : CouplingPath, CouplingPath.IsAdmissible D → ∀ s (ζ : ℂ → GaugeAlgebra), (∀ z ∈ originComplement, ζ z = gaugeNegationSymmetry (ζ (-z))) →
  IsRapidlyDecaying (fun z => (√(coshWeight z) * doubledLengthScale z ^ (1 / 10 : ℝ)) • ζ z) →
  (∀ z ∈ originComplement, gaugeFixingCondition D.couplings (D.warpedMetricAt s) (D.referenceConfigurationAt s) (planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ) z = 0) →
  (∀ p ∈ D.gaugeAlgebraLimitSubspace, ∫ z, couplingWeightedInner D.couplings (gaugeFixingCondition D.couplings (D.warpedMetricAt s) (D.referenceConfigurationAt s) (planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.referenceConfigurationAt s) fun x => diskCutoff x • D.gaugeAlgebraAngularTransport p x) z) (ζ z) *
    (D.warpedMetricAt s).volumeDensity z = 0) → ∀ z ∈ originComplement, ζ z = 0
def SecondOrderGaugeBlockDecomposition : Prop := ∀ D : CouplingPath, CouplingPath.IsAdmissible D → ∀ 𝒮 : CouplingPath.GaugeSliceSystem D, CouplingPath.IsConcreteRealization D 𝒮 →
  ∀ s, ∃ (Q Qs : rapidEquivariantSubmodule gaugeNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule gaugeNegationSymmetry) (Sc : rapidEquivariantSubmodule gaugeNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule gaugeNegationSymmetry), WeightedPuncturedPlane.RepresentsMultiplication Sc (fun _ => InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling) ∧
  (∀ γ, Q γ = -𝒮.gaugeFixing s 0 (𝒮.infinitesimalAction s 0 (0, Sc γ))) ∧ InnerProductScale.HasEllipticRegularity 𝒮.sliceScale 𝒮.sliceScale 2 Q ∧ FiniteDimensional ℝ (LinearMap.ker Qs) ∧
  InnerProductScale.algebraicIndex Q = (Module.finrank ℝ (LinearMap.ker Q) : ℤ) - Module.finrank ℝ (LinearMap.ker Qs) ∧
  ∀ ζ, Qs ζ = 0 → ∀ z ∈ originComplement, gaugeFixingCondition D.couplings (D.warpedMetricAt s) (D.referenceConfigurationAt s) (planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.referenceConfigurationAt s)
    fun x => (connectionWeight x / D.weightedPairingRatio s x) • InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling (ζ.1 x)) z = 0
def SecondOrderGaugeIndexZero : Prop := ∀ D : CouplingPath, CouplingPath.IsAdmissible D → ∀ 𝒮 : CouplingPath.GaugeSliceSystem D, CouplingPath.IsConcreteRealization D 𝒮 →
  ∀ t, InnerProductScale.HasEllipticRegularity 𝒮.infinitesimalScale 𝒮.sliceScale 2 (𝒮.gaugeFixing t 0 ∘ₗ 𝒮.infinitesimalAction t 0) ∧ InnerProductScale.algebraicIndex (𝒮.gaugeFixing t 0 ∘ₗ 𝒮.infinitesimalAction t 0) = 0
def BaseRegularity : Prop := ∀ D : CouplingPath, CouplingPath.IsAdmissible D → ∀ 𝒮 : CouplingPath.GaugeSliceSystem D, CouplingPath.IsConcreteRealization D 𝒮 → 𝒮.IsAdmissible
end MonopoleEquations
