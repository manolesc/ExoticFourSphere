import MonopoleEquations.WeightedAnalysis.WeightedPuncturedPlane
import MonopoleEquations.WeightedAnalysis.AlgebraicWellPosedness
import MonopoleEquations.RadialAndCylinderGauges.MetricAndCovarianceProperties
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace ModelDeformationComplex
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane

open Classical in
def clmOfFun {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (f : A → B) : A →L[ℝ] B := if h : ∃ L : A →L[ℝ] B, ∀ x, L x = f x then h.choose else 0
theorem clmOfFun_apply {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {f : A → B} (h : ∃ L : A →L[ℝ] B, ∀ x, L x = f x) (x : A) : clmOfFun f x = f x := by
  rw [clmOfFun, dif_pos h]; exact h.choose_spec x

abbrev ModelFibreAlgebra : Type := FibreAlgebra 2 2 MatterSpace
abbrev FibreTensorSpace : Type := OrthogonalSum (CotangentTensor ModelFibreAlgebra) MatterSpace
def mkField (a : Fin 4 → GaugeAlgebra) (φ : MatterSpace) : FieldSpace := WithLp.toLp 2 (WithLp.toLp 2 a, φ)
def mkDeformation (m : GaugeAlgebra) (y : Fin 3 → GaugeAlgebra) (φ : MatterSpace) : DeformationTarget := WithLp.toLp 2 (WithLp.toLp 2 (m, WithLp.toLp 2 y), φ)
def connectionComponent (i : Fin 4) : FieldSpace →L[ℝ] GaugeAlgebra := piLpProj GaugeAlgebra i ∘L orthogonalSumFst _ _
def spinorComponent : FieldSpace →L[ℝ] MatterSpace := orthogonalSumSnd _ _
def mkFieldCLM {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (a : Fin 4 → A →L[ℝ] GaugeAlgebra) (φ : A →L[ℝ] MatterSpace) :
    A →L[ℝ] FieldSpace := orthogonalSumProd (piLpCLM a) φ
def mkEquationCLM {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (y : Fin 3 → A →L[ℝ] GaugeAlgebra) (φ : A →L[ℝ] MatterSpace) :
    A →L[ℝ] EquationSpace := orthogonalSumProd (piLpCLM y) φ
def mkDeformationCLM {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (m : A →L[ℝ] GaugeAlgebra) (y : Fin 3 → A →L[ℝ] GaugeAlgebra)
    (φ : A →L[ℝ] MatterSpace) : A →L[ℝ] DeformationTarget := orthogonalSumProd (orthogonalSumProd m (piLpCLM y)) φ
def equationComponent (k : Fin 3) : EquationSpace →L[ℝ] GaugeAlgebra := piLpProj GaugeAlgebra k ∘L orthogonalSumFst _ _
def equationSpinorComponent : EquationSpace →L[ℝ] MatterSpace := orthogonalSumSnd _ _
def deformationGaugeProj : DeformationTarget →L[ℝ] GaugeAlgebra := orthogonalSumFst _ _ ∘L orthogonalSumFst _ _
def deformationEquationProj : DeformationTarget →L[ℝ] EquationSpace := orthogonalSumProd (orthogonalSumSnd _ _ ∘L orthogonalSumFst _ _) (orthogonalSumSnd _ _)
def deformationGaugeIncl : GaugeAlgebra →L[ℝ] DeformationTarget := mkDeformationCLM 1 0 0
def deformationEquationIncl : EquationSpace →L[ℝ] DeformationTarget := mkDeformationCLM 0 equationComponent equationSpinorComponent
def fieldDiagonal (α β γ : ℝ) : FieldSpace →L[ℝ] FieldSpace := mkFieldCLM ![α • connectionComponent 0, β • connectionComponent 1, α • connectionComponent 2, β • connectionComponent 3] (γ • spinorComponent)
def equationDiagonal (α β γ : ℝ) : EquationSpace →L[ℝ] EquationSpace := mkEquationCLM ![β • equationComponent 0, α • equationComponent 1, β • equationComponent 2] (γ • equationSpinorComponent)
def fieldCouplingScale (a : GaugeFactor 2 2 → ℝ) : FieldSpace →L[ℝ] FieldSpace := mkFieldCLM (fun i => InfinitesimalGaugeAlgebra.couplingScale a ∘L connectionComponent i) spinorComponent
def equationCouplingScale (a : GaugeFactor 2 2 → ℝ) : EquationSpace →L[ℝ] EquationSpace := mkEquationCLM (fun k => InfinitesimalGaugeAlgebra.couplingScale a ∘L equationComponent k) equationSpinorComponent
def fieldInfinitesimalAction (ξ : GaugeAlgebra) : FieldSpace →L[ℝ] FieldSpace := mkFieldCLM (fun i => InfinitesimalGaugeAlgebra.bracket ξ ∘L connectionComponent i) (infinitesimalRepresentation ξ ∘L spinorComponent)
def symbol : Fin 2 → FieldSpace →L[ℝ] DeformationTarget :=
  ![mkDeformationCLM (-connectionComponent 0) ![connectionComponent 1, connectionComponent 2, connectionComponent 3] spinorComponent, mkDeformationCLM (-connectionComponent 2) ![connectionComponent 3, -connectionComponent 0, -connectionComponent 1] (-(imaginaryUnitAction 1 ∘L spinorComponent))]
def symbolAdjoint : Fin 2 → DeformationTarget →L[ℝ] FieldSpace :=
  ![mkFieldCLM ![-deformationGaugeProj, equationComponent 0 ∘L deformationEquationProj, equationComponent 1 ∘L deformationEquationProj, equationComponent 2 ∘L deformationEquationProj] (equationSpinorComponent ∘L deformationEquationProj),
    mkFieldCLM ![-(equationComponent 1 ∘L deformationEquationProj), -(equationComponent 2 ∘L deformationEquationProj), -deformationGaugeProj, equationComponent 0 ∘L deformationEquationProj] (imaginaryUnitAction 1 ∘L equationSpinorComponent ∘L deformationEquationProj)]
def fieldSymbolComplexStructure : FieldSpace →L[ℝ] FieldSpace := mkFieldCLM ![-connectionComponent 2, -connectionComponent 3, connectionComponent 0, connectionComponent 1] (imaginaryUnitAction 1 ∘L spinorComponent)
def fieldMassComplexStructure : FieldSpace →L[ℝ] FieldSpace := mkFieldCLM ![connectionComponent 2, connectionComponent 3, -connectionComponent 0, -connectionComponent 1] (imaginaryUnitAction 1 ∘L spinorComponent)
def deformationMassComplexStructure : DeformationTarget →L[ℝ] DeformationTarget := symbol 0 ∘L fieldMassComplexStructure ∘L symbolAdjoint 0
def fieldQuaternionicUnit : FieldSpace →L[ℝ] FieldSpace := mkFieldCLM ![-connectionComponent 1, connectionComponent 0, connectionComponent 3, -connectionComponent 2] (imaginaryUnitAction 0 ∘L spinorComponent)
def quaternionicSymbolAdjoint : DeformationTarget →L[ℝ] FieldSpace := fieldQuaternionicUnit ∘L symbolAdjoint 0
def fibreOne : ModelFibreAlgebra := FibreAlgebra.mk 1 1 1 1
def fibreConj (k : ModelFibreAlgebra) : ModelFibreAlgebra →L[ℝ] ModelFibreAlgebra := clmOfFun fun w => (k.mul w).mul k.star
def fibreCommutator (k : ModelFibreAlgebra) : ModelFibreAlgebra →L[ℝ] ModelFibreAlgebra := clmOfFun fun w => k.mul w - w.mul k
def fieldNegationSymmetry : FieldSpace →L[ℝ] FieldSpace := fieldSymmetryAction negationLift
def equationNegationSymmetry : EquationSpace →L[ℝ] EquationSpace := equationSymmetryAction negationLift
def gaugeNegationSymmetry : GaugeAlgebra →L[ℝ] GaugeAlgebra := InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge
def deformationNegationSymmetry : DeformationTarget →L[ℝ] DeformationTarget := deformationGaugeIncl ∘L gaugeNegationSymmetry ∘L deformationGaugeProj + deformationEquationIncl ∘L equationNegationSymmetry ∘L deformationEquationProj
def fibreNegationSymmetry : ModelFibreAlgebra →L[ℝ] ModelFibreAlgebra := fibreConj (FibreAlgebra.mk imaginaryUnitGauge (InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge) (bifundamentalDoubletFirstRep.positiveAction negationLift) (bifundamentalDoubletFirstRep.negativeAction negationLift))
def fibreTensorNegationSymmetry : FibreTensorSpace →L[ℝ] FibreTensorSpace :=
  orthogonalSumProd (pullbackTensorMap (leftRightMulCLM (star negationLift.1) (star negationLift.2.1)) fibreNegationSymmetry ∘L orthogonalSumFst _ _) (bifundamentalDoubletFirstRep.positiveAction negationLift ∘L orthogonalSumSnd _ _)

def doubledLengthScale (z : ℂ) : ℝ := lengthScale (2 * z)
def connectionWeight (z : ℂ) : ℝ := (√(coshWeight z))⁻¹ * doubledLengthScale z ^ (1 / 10 : ℝ)
def partialLogDeriv (f : ℂ → ℝ) (z : ℂ) (j : Fin 2) : ℝ := fderiv ℝ f z (coordDirection j) / f z
def modelWeight (a : ℝ) (z : ℂ) : ℝ := √(slowWeight z / lengthScale z) * doubledLengthScale z ^ a

structure CouplingPath where
  firstCoupling : ℝ
  secondCoupling : ℝ
  path : PlanarFieldEquations.ParameterPath
namespace CouplingPath
variable (D : CouplingPath)
structure IsAdmissible : Prop where
  one_le_firstCoupling : 1 ≤ D.firstCoupling
  two_lt_secondCoupling : 2 < D.secondCoupling
  path_isAdmissible : D.path.IsAdmissible
def couplings : GaugeFactor 2 2 → ℝ := doubletCouplings D.firstCoupling D.secondCoupling
def sqrtTwiceCoupling : GaugeFactor 2 2 → ℝ := fun f => √(2 * D.couplings f)
def invSqrtTwiceCoupling : GaugeFactor 2 2 → ℝ := fun f => (√(2 * D.couplings f))⁻¹
def coneExponentAt (s : ℝ) : ℝ := coneExponent (D.path.tauAt s)
def warpedMetricAt (s : ℝ) : WarpedMetric := warpedMetric (D.path.tauAt s)
def referenceConfigurationAt (s : ℝ) : ℂ → FieldSpace := referenceConfiguration (D.path.tauAt s) (D.path.exponentsAt s)
def commonWeight (s : ℝ) (z : ℂ) : ℝ := (slowWeight z * lengthScale z ^ D.coneExponentAt s * √(coshWeight z))⁻¹
def baseConnectionWeight (s : ℝ) (z : ℂ) : ℝ := D.commonWeight s z * doubledLengthScale z ^ (1 / 10 : ℝ)
def fiberConnectionWeight (s : ℝ) (z : ℂ) : ℝ := D.commonWeight s z * doubledLengthScale z ^ (D.coneExponentAt s - 1 / 10)
def spinorWeight (s : ℝ) (z : ℂ) : ℝ := D.commonWeight s z * doubledLengthScale z ^ (D.coneExponentAt s / 2)
def commonDualWeight (s : ℝ) (z : ℂ) : ℝ := slowWeight z ^ 2 * lengthScale z ^ (2 * D.coneExponentAt s) * √(coshWeight z)
def baseConnectionDualWeight (s : ℝ) (z : ℂ) : ℝ := D.commonDualWeight s z * doubledLengthScale z ^ (-(1 / 10) : ℝ)
def fiberConnectionDualWeight (s : ℝ) (z : ℂ) : ℝ := D.commonDualWeight s z * doubledLengthScale z ^ (1 / 10 - D.coneExponentAt s)
def spinorDualWeight (s : ℝ) (z : ℂ) : ℝ := D.commonDualWeight s z * doubledLengthScale z ^ (-(D.coneExponentAt s / 2))
def fieldNormalization (s : ℝ) (z : ℂ) : FieldSpace →L[ℝ] FieldSpace := fieldDiagonal (D.baseConnectionWeight s z) (D.fiberConnectionWeight s z) (D.spinorWeight s z) ∘L fieldCouplingScale D.sqrtTwiceCoupling
def equationNormalization (s : ℝ) (z : ℂ) : EquationSpace →L[ℝ] EquationSpace := equationDiagonal (D.baseConnectionDualWeight s z) (D.fiberConnectionDualWeight s z) (D.spinorDualWeight s z) ∘L equationCouplingScale D.invSqrtTwiceCoupling
def gaugeNormalization (s : ℝ) (z : ℂ) : GaugeAlgebra →L[ℝ] GaugeAlgebra := D.baseConnectionDualWeight s z • InfinitesimalGaugeAlgebra.couplingScale D.invSqrtTwiceCoupling
def variation (s : ℝ) (u : ℂ → FieldSpace) (z : ℂ) : FieldSpace := D.fieldNormalization s z (u z)
def configuration (s : ℝ) (u : ℂ → FieldSpace) : ℂ → FieldSpace := D.referenceConfigurationAt s + D.variation s u
def normalizedDeformationOperator (s : ℝ) (c u : ℂ → FieldSpace) (z : ℂ) : DeformationTarget :=
  deformationGaugeIncl (D.gaugeNormalization s z (gaugeFixingCondition D.couplings (D.warpedMetricAt s) c (D.variation s u) z)) + deformationEquationIncl (D.equationNormalization s z (linearizedEquations D.couplings (D.warpedMetricAt s) c (D.variation s u) z))
def massTerm : FieldSpace →L[ℝ] DeformationTarget :=
  mkDeformationCLM (-(InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling ∘L clmOfFun (bifundamentalDoubletFirstRep.infinitesimalActionDual basePointSpinor) ∘L spinorComponent)) (fun k => -(InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling ∘L bifundamentalDoubletFirstRep.polarizedMomentMap k basePointSpinor ∘L spinorComponent))
    (∑ i, bifundamentalDoubletFirstRep.symbol i ∘L infinitesimalRepresentation.flip basePointSpinor ∘L InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling ∘L connectionComponent i)
def basePotential (s : ℝ) (z : ℂ) : Fin 2 → GaugeAlgebra := ![potentialRe (D.warpedMetricAt s) (D.referenceConfigurationAt s) z, potentialIm (D.warpedMetricAt s) (D.referenceConfigurationAt s) z]
def symmetricModelPart (s : ℝ) (z : ℂ) : FieldSpace →L[ℝ] DeformationTarget :=
  lengthScale z • ∑ j, symbol j ∘L (fieldInfinitesimalAction (D.basePotential s z j) +
    fieldDiagonal (partialLogDeriv (modelWeight (1 / 10 - 1 / 2)) z j) (partialLogDeriv (modelWeight (1 / 2 - 1 / 10)) z j) (partialLogDeriv (modelWeight 0) z j)) +
  (lengthScale z ^ D.coneExponentAt s * (1 - diskCutoff z)) • D.massTerm
def fiberDirectionPart (s : ℝ) (z : ℂ) : FieldSpace →L[ℝ] DeformationTarget :=
  let Pt := derivAlongReal (logFirstFiberWarp (D.warpedMetricAt s)) z
  let Ph := derivAlongImag (logFirstFiberWarp (D.warpedMetricAt s)) z
  let Qt := derivAlongReal (logSecondFiberWarp (D.warpedMetricAt s)) z
  let Qh := derivAlongImag (logSecondFiberWarp (D.warpedMetricAt s)) z
  let b1 := InfinitesimalGaugeAlgebra.bracket (firstFiberPotential (D.referenceConfigurationAt s) z)
  let b3 := InfinitesimalGaugeAlgebra.bracket (secondFiberPotential (D.referenceConfigurationAt s) z)
  (lengthScale z / 2) • mkDeformationCLM (-((Pt + Qt) • connectionComponent 0 + (Ph + Qh) • connectionComponent 2))
      ![(Pt - Qt) • connectionComponent 1 + (Qh - Ph) • connectionComponent 3, -((Pt + Qt) • connectionComponent 2 - (Ph + Qh) • connectionComponent 0),
        (Qt - Pt) • connectionComponent 3 - (Ph - Qh) • connectionComponent 1] 0 +
    lengthScale z ^ D.coneExponentAt s • mkDeformationCLM (-(b1 ∘L connectionComponent 1 + b3 ∘L connectionComponent 3))
      ![-(b1 ∘L connectionComponent 0 + b3 ∘L connectionComponent 2), b3 ∘L connectionComponent 1 - b1 ∘L connectionComponent 3, -(b3 ∘L connectionComponent 0 - b1 ∘L connectionComponent 2)]
      (-((imaginaryUnitAction 0 ∘L infinitesimalRepresentation (firstFiberPotential (D.referenceConfigurationAt s) z) + imaginaryUnitAction 2 ∘L infinitesimalRepresentation (secondFiberPotential (D.referenceConfigurationAt s) z)) ∘L spinorComponent))
def remainderPart (s : ℝ) (z : ℂ) : FieldSpace →L[ℝ] DeformationTarget :=
  lengthScale z • ∑ j, symbol j ∘L fieldDiagonal
    (partialLogDeriv (fun x => Real.exp ((D.warpedMetricAt s).logConformalFactor x) * D.baseConnectionWeight s x * √((D.warpedMetricAt s).fiberWarpProduct x) / modelWeight (1 / 10 - 1 / 2) x) z j)
    (partialLogDeriv (fun x => D.fiberConnectionWeight s x * √((D.warpedMetricAt s).fiberWarpProduct x) / modelWeight (1 / 2 - 1 / 10) x) z j)
    (partialLogDeriv (fun x => D.spinorWeight s x * √(Real.exp ((D.warpedMetricAt s).logConformalFactor x) * (D.warpedMetricAt s).fiberWarpProduct x) / modelWeight 0 x) z j)
def modelCoefficient (s : ℝ) (z : ℂ) : FieldSpace →L[ℝ] DeformationTarget := D.symmetricModelPart s z + D.fiberDirectionPart s z + D.remainderPart s z
def cylinderModel (e s : ℝ) : FieldSpace →L[ℝ] FieldSpace := fieldDiagonal (e - 1) (-(1 / 10)) (-(1 / 2)) + fieldSymbolComplexStructure ∘L fieldInfinitesimalAction (torusVector (D.path.exponentsAt s))
def pairingRatio (s : ℝ) (z : ℂ) : ℝ := (slowWeight z ^ 2)⁻¹ * (D.warpedMetricAt s).fiberWarpProduct z / coshWeight z
def weightedPairingRatio (s : ℝ) (z : ℂ) : ℝ := D.pairingRatio s z * doubledLengthScale z ^ (2 / 10 : ℝ)
def conjugatedZerothOrderPart (s : ℝ) (z : ℂ) : FieldSpace →L[ℝ] DeformationTarget :=
  D.modelCoefficient s z - lengthScale z • ∑ j, symbol j ∘L fieldDiagonal (partialLogDeriv (D.weightedPairingRatio s) z j) (partialLogDeriv (D.pairingRatio s) z j) (partialLogDeriv (D.pairingRatio s) z j)
def gaugeFixingQuadratic (u v : FieldSpace) : GaugeAlgebra :=
  -∑ i, InfinitesimalGaugeAlgebra.bracket (u.fst i) (v.fst i) - (2 : ℝ) • InfinitesimalGaugeAlgebra.couplingScale D.couplings (bifundamentalDoubletFirstRep.infinitesimalActionDual u.snd v.snd)

def fibreAlgebraLimitSubspace : Submodule ℝ ModelFibreAlgebra := (fibreNegationSymmetry ∘L fibreConj (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra (torusExp D.path.exponentsStart Real.pi)) - 1).ker ⊓
  (fibreCommutator (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra (torusVector (D.path.exponentsEnd - D.path.exponentsStart)))).ker
def gaugeAlgebraLimitSubspace : Submodule ℝ GaugeAlgebra := (InfinitesimalGaugeAlgebra.adjointAction (imaginaryUnitGauge * torusExp D.path.exponentsStart Real.pi) - 1).ker ⊓ (InfinitesimalGaugeAlgebra.bracket (torusVector (D.path.exponentsEnd - D.path.exponentsStart))).ker
def fibreAlgebraAngularTransport (w : ModelFibreAlgebra) (z : ℂ) : ModelFibreAlgebra := fibreConj (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra (torusExp D.path.exponentsStart (Complex.arg z))) w
def gaugeAlgebraAngularTransport (ξ : GaugeAlgebra) (z : ℂ) : GaugeAlgebra := InfinitesimalGaugeAlgebra.adjointAction (torusExp D.path.exponentsStart (Complex.arg z)) ξ
abbrev FibreAlgebraSectionSpace : Type := OrthogonalSum ℝ D.fibreAlgebraLimitSubspace × rapidEquivariantSubmodule fibreNegationSymmetry
abbrev GaugeAlgebraSectionSpace : Type := D.gaugeAlgebraLimitSubspace × rapidEquivariantSubmodule gaugeNegationSymmetry
abbrev GaugeSliceSystem : Type := ScaledGaugeSliceSystem (rapidEquivariantSubmodule fieldNegationSymmetry) (rapidEquivariantSubmodule equationNegationSymmetry) D.GaugeAlgebraSectionSpace (rapidEquivariantSubmodule gaugeNegationSymmetry) D.FibreAlgebraSectionSpace (rapidEquivariantSubmodule fibreTensorNegationSymmetry)
variable {D}
def scalarPart (g : D.FibreAlgebraSectionSpace) : ℝ := g.1.fst
def limitValue (g : D.FibreAlgebraSectionSpace) : ModelFibreAlgebra := g.1.snd.1
def fibreAlgebraFunction (g : D.FibreAlgebraSectionSpace) (z : ℂ) : ModelFibreAlgebra := scalarPart g • fibreOne + diskCutoff z • D.fibreAlgebraAngularTransport (limitValue g) z + connectionWeight z • g.2.1 z
def gaugeAlgebraFunction (ξ : D.GaugeAlgebraSectionSpace) (z : ℂ) : GaugeAlgebra := diskCutoff z • D.gaugeAlgebraAngularTransport ξ.1.1 z + connectionWeight z • ξ.2.1 z
def gaugeTransformation (g : D.FibreAlgebraSectionSpace) (z : ℂ) : GaugeAmbientAlgebra 2 2 := (fibreAlgebraFunction g z).gaugePart
variable (D)
def gaugeCovariantDerivative (s c : ℝ) (G : ℂ → ModelFibreAlgebra) (z : ℂ) : FibreTensorSpace := WithLp.toLp 2 (WithLp.toLp 2 fun i =>
  (![D.baseConnectionWeight s z, D.fiberConnectionWeight s z, D.baseConnectionWeight s z, D.fiberConnectionWeight s z] i)⁻¹ •
    (![Real.exp (-(D.warpedMetricAt s).logConformalFactor z) • derivAlongReal G z, 0, Real.exp (-(D.warpedMetricAt s).logConformalFactor z) • derivAlongImag G z, 0] i +
      fibreCommutator (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra ((D.referenceConfigurationAt s z).fst i)) (G z)),
  (D.spinorWeight s z)⁻¹ • ((G z).positivePart (D.referenceConfigurationAt s z).snd - c • (D.referenceConfigurationAt s z).snd))
structure IsConcreteRealization (𝒮 : D.GaugeSliceSystem) : Prop where
  configScale_isStandard : IsStandardScale 𝒮.configScale
  equationScale_isStandard : IsStandardScale 𝒮.equationScale
  sliceScale_isStandard : IsStandardScale 𝒮.sliceScale
  formScale_isStandard : IsStandardScale 𝒮.formScale
  gaugeScale_eq_prod : 𝒮.infinitesimalScale = (InnerProductScale.ofInnerProductSpace D.gaugeAlgebraLimitSubspace).orthogonalProd 𝒮.sliceScale
  exists_algebraScale_eq_prod : ∃ s : InnerProductScale (rapidEquivariantSubmodule fibreNegationSymmetry), IsStandardScale s ∧ 𝒮.algebraScale = (InnerProductScale.ofInnerProductSpace (OrthogonalSum ℝ D.fibreAlgebraLimitSubspace)).orthogonalProd s
  one_eq : scalarPart 𝒮.one = 1 ∧ limitValue 𝒮.one = 0 ∧ 𝒮.one.2 = 0
  mul_eq : ∀ g h, scalarPart (𝒮.mul g h) = scalarPart g * scalarPart h ∧
    limitValue (𝒮.mul g h) = scalarPart g • limitValue h + scalarPart h • limitValue g + (limitValue g).mul (limitValue h) ∧
    ∀ z ∈ originComplement, fibreAlgebraFunction (𝒮.mul g h) z = (fibreAlgebraFunction g z).mul (fibreAlgebraFunction h z)
  star_eq : ∀ g, scalarPart (𝒮.star g) = scalarPart g ∧ limitValue (𝒮.star g) = (limitValue g).star ∧ ∀ z ∈ originComplement, (𝒮.star g).2.1 z = (g.2.1 z).star
  mem_gaugeGroup_iff : ∀ g, g ∈ 𝒮.gaugeGroup ↔ scalarPart g = 1 ∧ ∀ z ∈ originComplement, gaugeTransformation g z ∈ unitary (GaugeAmbientAlgebra 2 2) ∧ fibreAlgebraFunction g z = bifundamentalDoubletFirstRep.gaugeToFibreAlgebra (gaugeTransformation g z)
  ofInfinitesimalGauge_eq : ∀ ξ, scalarPart (𝒮.ofInfinitesimalGauge ξ) = 0 ∧ limitValue (𝒮.ofInfinitesimalGauge ξ) = bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra ξ.1.1 ∧ ∀ z ∈ originComplement, (𝒮.ofInfinitesimalGauge ξ).2.1 z = bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra (ξ.2.1 z)
  toInfinitesimalGauge_eq : ∀ g, (𝒮.toInfinitesimalGauge g).1.1 = InfinitesimalGaugeAlgebra.ofGaugeAlgebra (limitValue g).gaugePart ∧ ∀ z ∈ originComplement, (𝒮.toInfinitesimalGauge g).2.1 z = InfinitesimalGaugeAlgebra.ofGaugeAlgebra (g.2.1 z).gaugePart
  configAction_apply : ∀ g u, ∀ z ∈ originComplement, (𝒮.configAction g u).1 z = (fibreAlgebraFunction g z).actOnConfig (u.1 z)
  equationAction_apply : ∀ g u, ∀ z ∈ originComplement, (𝒮.equationAction g u).1 z = (fibreAlgebraFunction g z).actOnEquation (u.1 z)
  sliceAction_apply : ∀ g u, ∀ z ∈ originComplement, (𝒮.gaugeFixingAction g u).1 z = (fibreAlgebraFunction g z).adjointPart (u.1 z)
  gaugeAlgebraAction_apply : ∀ g ξ, (𝒮.infinitesimalGaugeAction g ξ).1.1 = scalarPart g • ξ.1.1 + (limitValue g).adjointPart ξ.1.1 ∧
    ∀ z ∈ originComplement, gaugeAlgebraFunction (𝒮.infinitesimalGaugeAction g ξ) z = (fibreAlgebraFunction g z).adjointPart (gaugeAlgebraFunction ξ z)
  covariantDerivative_apply : ∀ s g, ∀ z ∈ originComplement, (𝒮.covariantDeriv s g).1 z = D.gaugeCovariantDerivative s (scalarPart g) (fibreAlgebraFunction g) z
  formMap_apply : ∀ τ g, ∀ z ∈ originComplement, (𝒮.inhomogeneousTerm τ g).1 z =
    mkField (fun i => -InfinitesimalGaugeAlgebra.couplingScale D.invSqrtTwiceCoupling (InfinitesimalGaugeAlgebra.ofGaugeAlgebra (((τ.1 z).fst i).gaugePart * Star.star (gaugeTransformation g z)))) (scalarPart g • (τ.1 z).snd)
  rightMul_apply : ∀ g u, ∀ z ∈ originComplement, (𝒮.configRightMul g u).1 z = WithLp.toLp 2 (WithLp.toLp 2 fun i =>
    (fibreAlgebraFunction g z).mul (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra (InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling ((u.1 z).fst i))), -(fibreAlgebraFunction g z).positivePart (u.1 z).snd)
  leftMul_apply : ∀ u g, ∀ z ∈ originComplement, (𝒮.configLeftMul u g).1 z = WithLp.toLp 2 (WithLp.toLp 2 fun i =>
    (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra (InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling ((u.1 z).fst i))).mul (fibreAlgebraFunction g z), -(scalarPart g • (u.1 z).snd))
  equation_apply : ∀ s, ∀ z ∈ originComplement, (𝒮.equationConst s).1 z = D.equationNormalization s z (fieldEquations D.couplings (D.warpedMetricAt s) (D.referenceConfigurationAt s) z)
  equationLinear_apply : ∀ s u, ∀ z ∈ originComplement, (𝒮.equationLinear s u).1 z = D.equationNormalization s z (linearizedEquations D.couplings (D.warpedMetricAt s) (D.referenceConfigurationAt s) (D.variation s u.1) z)
  equationQuadratic_apply : ∀ s u v, ∀ z ∈ originComplement, (𝒮.equationQuadratic s u v).1 z = D.equationNormalization s z (bifundamentalDoubletFirstRep.equationQuadraticPart D.couplings (D.variation s u.1 z) (D.variation s v.1 z))
  gaugeFixingLinear_apply : ∀ s u, ∀ z ∈ originComplement, (𝒮.gaugeFixingLinear s u).1 z = D.gaugeNormalization s z (gaugeFixingCondition D.couplings (D.warpedMetricAt s) (D.referenceConfigurationAt s) (D.variation s u.1) z)
  gaugeFixingQuadratic_apply : ∀ s u v, ∀ z ∈ originComplement, (𝒮.gaugeFixingQuadratic s u v).1 z = D.gaugeNormalization s z (D.gaugeFixingQuadratic (D.variation s u.1 z) (D.variation s v.1 z))
end CouplingPath
end ModelDeformationComplex
end MonopoleEquations
