import MonopoleEquations.WeightedAnalysis.ModelDeformationComplex
import MonopoleEquations.WeightedAnalysis.MollifiersAndCoercivity
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

def FieldComponentProperties : Prop := (∀ a φ i, (mkField a φ).fst i = a i ∧ (mkField a φ).snd = φ) ∧ (∀ u : FieldSpace, mkField (fun i => u.fst i) u.snd = u) ∧
  (∀ u u' : FieldSpace, ⟪u, u'⟫ = ∑ i, ⟪u.fst i, u'.fst i⟫ + ⟪u.snd, u'.snd⟫) ∧
  (∀ y y' : EquationSpace, ⟪y, y'⟫ = ∑ k, ⟪y.fst k, y'.fst k⟫ + ⟪y.snd, y'.snd⟫) ∧
  (∀ w w' : DeformationTarget, ⟪w, w'⟫ = ⟪deformationGaugeProj w, deformationGaugeProj w'⟫ + ⟪deformationEquationProj w, deformationEquationProj w'⟫) ∧
  IsAdjointPair deformationGaugeIncl deformationGaugeProj ∧ IsAdjointPair deformationEquationIncl deformationEquationProj ∧ deformationEquationIncl ∘L deformationEquationProj + deformationGaugeIncl ∘L deformationGaugeProj = 1 ∧ deformationEquationProj ∘L deformationEquationIncl = 1 ∧ deformationGaugeProj ∘L deformationGaugeIncl = 1 ∧ deformationEquationProj ∘L deformationGaugeIncl = 0 ∧ deformationGaugeProj ∘L deformationEquationIncl = 0 ∧
  deformationGaugeProj ∘L deformationNegationSymmetry = gaugeNegationSymmetry ∘L deformationGaugeProj ∧ deformationEquationProj ∘L deformationNegationSymmetry = equationNegationSymmetry ∘L deformationEquationProj ∧ deformationNegationSymmetry ∘L deformationGaugeIncl = deformationGaugeIncl ∘L gaugeNegationSymmetry ∧ deformationNegationSymmetry ∘L deformationEquationIncl = deformationEquationIncl ∘L equationNegationSymmetry ∧
  (∀ u : FieldSpace, fieldNegationSymmetry u = mkField ![-gaugeNegationSymmetry (u.fst 0), gaugeNegationSymmetry (u.fst 1), -gaugeNegationSymmetry (u.fst 2), gaugeNegationSymmetry (u.fst 3)] (bifundamentalDoubletFirstRep.positiveAction negationLift u.snd)) ∧
  (∀ y : EquationSpace, (equationNegationSymmetry y).fst 0 = -gaugeNegationSymmetry (y.fst 0) ∧ (equationNegationSymmetry y).fst 1 = gaugeNegationSymmetry (y.fst 1) ∧ (equationNegationSymmetry y).fst 2 = -gaugeNegationSymmetry (y.fst 2) ∧
    (equationNegationSymmetry y).snd = -bifundamentalDoubletFirstRep.positiveAction negationLift y.snd) ∧
  bifundamentalDoubletFirstRep.positiveAction negationLift = imaginaryUnitAction 1 ∘L bifundamentalDoubletFirstRep.groupAction imaginaryUnitGauge ∧
  (∀ α β γ, fieldDiagonal α β γ ∘L fieldNegationSymmetry = fieldNegationSymmetry ∘L fieldDiagonal α β γ ∧ equationDiagonal α β γ ∘L equationNegationSymmetry = equationNegationSymmetry ∘L equationDiagonal α β γ ∧ IsAdjointPair (fieldDiagonal α β γ) (fieldDiagonal α β γ) ∧
    IsAdjointPair (equationDiagonal α β γ) (equationDiagonal α β γ) ∧ ∀ α' β' γ', fieldDiagonal α β γ ∘L fieldDiagonal α' β' γ' = fieldDiagonal (α * α') (β * β') (γ * γ') ∧
      equationDiagonal α β γ ∘L equationDiagonal α' β' γ' = equationDiagonal (α * α') (β * β') (γ * γ')) ∧ fieldDiagonal 1 1 1 = 1 ∧ equationDiagonal 1 1 1 = 1 ∧
  (∃ L : ℝ × ℝ × ℝ →L[ℝ] FieldSpace →L[ℝ] FieldSpace, ∀ q, L q = fieldDiagonal q.1 q.2.1 q.2.2) ∧
  (∃ L : ℝ × ℝ × ℝ →L[ℝ] EquationSpace →L[ℝ] EquationSpace, ∀ q, L q = equationDiagonal q.1 q.2.1 q.2.2) ∧ (∃ L : GaugeAlgebra →L[ℝ] FieldSpace →L[ℝ] FieldSpace, ∀ ξ, L ξ = fieldInfinitesimalAction ξ) ∧
  (∀ a : GaugeFactor 2 2 → ℝ, fieldCouplingScale a ∘L fieldNegationSymmetry = fieldNegationSymmetry ∘L fieldCouplingScale a ∧ equationCouplingScale a ∘L equationNegationSymmetry = equationNegationSymmetry ∘L equationCouplingScale a ∧ InfinitesimalGaugeAlgebra.couplingScale a ∘L gaugeNegationSymmetry = gaugeNegationSymmetry ∘L InfinitesimalGaugeAlgebra.couplingScale a ∧
    IsAdjointPair (InfinitesimalGaugeAlgebra.couplingScale a) (InfinitesimalGaugeAlgebra.couplingScale a) ∧ (∀ a' ξ, InfinitesimalGaugeAlgebra.couplingScale a (InfinitesimalGaugeAlgebra.couplingScale a' ξ) = InfinitesimalGaugeAlgebra.couplingScale (a * a') ξ) ∧
    (∀ ξ ζ : GaugeAlgebra, InfinitesimalGaugeAlgebra.bracket ξ (InfinitesimalGaugeAlgebra.couplingScale a ζ) = InfinitesimalGaugeAlgebra.couplingScale a (InfinitesimalGaugeAlgebra.bracket ξ ζ)) ∧
    ∀ g ∈ unitary (GaugeAmbientAlgebra 2 2), ∀ ξ : GaugeAlgebra, InfinitesimalGaugeAlgebra.adjointAction g (InfinitesimalGaugeAlgebra.couplingScale a ξ) = InfinitesimalGaugeAlgebra.couplingScale a (InfinitesimalGaugeAlgebra.adjointAction g ξ)) ∧
  (∀ k w : ModelFibreAlgebra, fibreConj k w = (k.mul w).mul k.star ∧ fibreCommutator k w = k.mul w - w.mul k) ∧
  (∃ L : ModelFibreAlgebra →L[ℝ] ModelFibreAlgebra →L[ℝ] ModelFibreAlgebra, ∀ k, L k = fibreCommutator k) ∧ ContDiff ℝ ∞ fibreConj ∧
  (∀ w w' : ModelFibreAlgebra, fibreNegationSymmetry (w.mul w') = (fibreNegationSymmetry w).mul (fibreNegationSymmetry w') ∧ fibreNegationSymmetry w.star = (fibreNegationSymmetry w).star ∧ fibreNegationSymmetry (fibreNegationSymmetry w) = w) ∧ fibreNegationSymmetry fibreOne = fibreOne ∧
  (∀ g, fibreNegationSymmetry (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g) = bifundamentalDoubletFirstRep.gaugeToFibreAlgebra (imaginaryUnitGauge * g * star imaginaryUnitGauge)) ∧ (∀ ξ, fibreNegationSymmetry (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra ξ) = bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra (gaugeNegationSymmetry ξ)) ∧
  (∀ w : ModelFibreAlgebra, (fibreNegationSymmetry w).gaugePart = imaginaryUnitGauge * w.gaugePart * star imaginaryUnitGauge ∧ InfinitesimalGaugeAlgebra.ofGaugeAlgebra (fibreNegationSymmetry w).gaugePart = gaugeNegationSymmetry (InfinitesimalGaugeAlgebra.ofGaugeAlgebra w.gaugePart) ∧
    (∀ u, (fibreNegationSymmetry w).actOnConfig (fieldNegationSymmetry u) = fieldNegationSymmetry (w.actOnConfig u)) ∧ (∀ y, (fibreNegationSymmetry w).actOnEquation (equationNegationSymmetry y) = equationNegationSymmetry (w.actOnEquation y)) ∧
    (∀ ξ, (fibreNegationSymmetry w).adjointPart (gaugeNegationSymmetry ξ) = gaugeNegationSymmetry (w.adjointPart ξ)) ∧ ∀ v, (fibreNegationSymmetry w).positivePart (bifundamentalDoubletFirstRep.positiveAction negationLift v) = bifundamentalDoubletFirstRep.positiveAction negationLift (w.positivePart v)) ∧
  (∀ τ : FibreTensorSpace, (fibreTensorNegationSymmetry τ).snd = bifundamentalDoubletFirstRep.positiveAction negationLift τ.snd ∧ ∀ i, (fibreTensorNegationSymmetry τ).fst i = (![-1, 1, -1, 1] i : ℝ) • fibreNegationSymmetry (τ.fst i)) ∧
  (∀ (w : ModelFibreAlgebra) (u : FieldSpace), w.actOnConfig u = mkField (fun i => w.adjointPart (u.fst i)) (w.positivePart u.snd)) ∧
  (∀ (w : ModelFibreAlgebra) (y : EquationSpace), (∀ k, (w.actOnEquation y).fst k = w.adjointPart (y.fst k)) ∧ (w.actOnEquation y).snd = w.negativePart y.snd) ∧
  ∀ g ∈ unitary (GaugeAmbientAlgebra 2 2), (∀ u, (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g).actOnConfig u = fieldSymmetryAction (1, 1, g) u) ∧ ∀ y, (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g).actOnEquation y = equationSymmetryAction (1, 1, g) y

def SymbolComplexStructureProperties : Prop := (∀ i, IsAdjointPair (symbol i) (symbolAdjoint i)) ∧ symbolAdjoint 0 ∘L symbol 0 = 1 ∧ symbol 0 ∘L symbolAdjoint 0 = 1 ∧
  symbol 1 = -symbol 0 ∘L fieldSymbolComplexStructure ∧ fieldNegationSymmetry ∘L fieldSymbolComplexStructure = fieldSymbolComplexStructure ∘L fieldNegationSymmetry ∧ (∀ i, symbol i ∘L fieldNegationSymmetry = -deformationNegationSymmetry ∘L symbol i ∧ symbolAdjoint i ∘L deformationNegationSymmetry = -fieldNegationSymmetry ∘L symbolAdjoint i) ∧
  IsAdjointPair fieldSymbolComplexStructure (-fieldSymbolComplexStructure) ∧ fieldSymbolComplexStructure ∘L fieldSymbolComplexStructure = -1 ∧ fieldMassComplexStructure ∘L fieldMassComplexStructure = -1 ∧ deformationMassComplexStructure ∘L deformationMassComplexStructure = -1 ∧ fieldMassComplexStructure ∘L fieldNegationSymmetry = fieldNegationSymmetry ∘L fieldMassComplexStructure ∧ deformationMassComplexStructure ∘L deformationNegationSymmetry = deformationNegationSymmetry ∘L deformationMassComplexStructure ∧
  (∀ i, symbol i ∘L fieldMassComplexStructure = deformationMassComplexStructure ∘L symbol i) ∧ (∀ α β γ, fieldDiagonal α β γ ∘L fieldMassComplexStructure = fieldMassComplexStructure ∘L fieldDiagonal α β γ ∧ fieldDiagonal α β γ ∘L fieldSymbolComplexStructure = fieldSymbolComplexStructure ∘L fieldDiagonal α β γ ∧
    fieldQuaternionicUnit ∘L fieldDiagonal α β γ = fieldDiagonal β α γ ∘L fieldQuaternionicUnit) ∧
  (∀ ξ, IsAdjointPair (fieldInfinitesimalAction ξ) (-fieldInfinitesimalAction ξ) ∧ fieldInfinitesimalAction ξ ∘L fieldMassComplexStructure = fieldMassComplexStructure ∘L fieldInfinitesimalAction ξ ∧ fieldInfinitesimalAction ξ ∘L fieldSymbolComplexStructure = fieldSymbolComplexStructure ∘L fieldInfinitesimalAction ξ ∧
    fieldInfinitesimalAction ξ ∘L fieldQuaternionicUnit = fieldQuaternionicUnit ∘L fieldInfinitesimalAction ξ ∧ fieldInfinitesimalAction (gaugeNegationSymmetry ξ) ∘L fieldNegationSymmetry = fieldNegationSymmetry ∘L fieldInfinitesimalAction ξ) ∧
  quaternionicSymbolAdjoint ∘L deformationNegationSymmetry = fieldNegationSymmetry ∘L quaternionicSymbolAdjoint ∧ quaternionicSymbolAdjoint ∘L ContinuousLinearMap.adjoint (𝕜 := ℝ) quaternionicSymbolAdjoint = 1 ∧
  ContinuousLinearMap.adjoint (𝕜 := ℝ) quaternionicSymbolAdjoint ∘L quaternionicSymbolAdjoint = 1 ∧ (∀ i, IsAdjointPair (quaternionicSymbolAdjoint ∘L symbol i) (-(quaternionicSymbolAdjoint ∘L symbol i))) ∧
  quaternionicSymbolAdjoint ∘L symbol 0 = fieldQuaternionicUnit ∧ quaternionicSymbolAdjoint ∘L symbol 1 = -fieldQuaternionicUnit ∘L fieldSymbolComplexStructure ∧
  ∀ g ∈ unitary (GaugeAmbientAlgebra 2 2), (∀ u, (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g).actOnConfig (fieldMassComplexStructure u) = fieldMassComplexStructure ((bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g).actOnConfig u)) ∧
    ∀ w, deformationEquationIncl ((bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g).actOnEquation (deformationEquationProj (deformationMassComplexStructure w))) + deformationGaugeIncl ((bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g).adjointPart (deformationGaugeProj (deformationMassComplexStructure w))) =
      deformationMassComplexStructure (deformationEquationIncl ((bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g).actOnEquation (deformationEquationProj w)) + deformationGaugeIncl ((bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g).adjointPart (deformationGaugeProj w)))

def MassTermProperties : Prop := ∀ D : CouplingPath, CouplingPath.IsAdmissible D → Function.Injective D.massTerm ∧
  Function.Injective (ContinuousLinearMap.adjoint (𝕜 := ℝ) D.massTerm) ∧ D.massTerm ∘L fieldNegationSymmetry = deformationNegationSymmetry ∘L D.massTerm ∧
  (∀ i v w, ⟪symbol i v, D.massTerm w⟫ = ⟪symbol i w, D.massTerm v⟫) ∧
  (∀ i v w, ⟪symbolAdjoint i v, ContinuousLinearMap.adjoint (𝕜 := ℝ) D.massTerm w⟫ =
    ⟪symbolAdjoint i w, ContinuousLinearMap.adjoint (𝕜 := ℝ) D.massTerm v⟫) ∧
  D.massTerm ∘L fieldMassComplexStructure = deformationMassComplexStructure ∘L D.massTerm ∧ IsAdjointPair (quaternionicSymbolAdjoint ∘L D.massTerm) (quaternionicSymbolAdjoint ∘L D.massTerm) ∧
  ∀ (u : FieldSpace) (c : ℝ), deformationGaugeIncl (InfinitesimalGaugeAlgebra.couplingScale D.invSqrtTwiceCoupling (deformationGaugeProj (deformationMassPart D.couplings (c • basePointSpinor) (fieldCouplingScale D.sqrtTwiceCoupling u)))) +
    deformationEquationIncl (equationCouplingScale D.invSqrtTwiceCoupling (deformationEquationProj (deformationMassPart D.couplings (c • basePointSpinor) (fieldCouplingScale D.sqrtTwiceCoupling u)))) = c • D.massTerm u

def CrossTermsVanishFar : Prop := ∀ D : CouplingPath, CouplingPath.IsAdmissible D → ∀ s, ∀ z ∈ outsideUnitDisk, (∀ v, ⟪D.fiberDirectionPart s z v, D.massTerm v⟫ = 0) ∧
  ∀ w, ⟪ContinuousLinearMap.adjoint (𝕜 := ℝ) (D.fiberDirectionPart s z) w, ContinuousLinearMap.adjoint (𝕜 := ℝ) D.massTerm w⟫ = 0

def TipWeightNotExponent : Prop := ∀ D : CouplingPath, CouplingPath.IsAdmissible D → ∀ s e : ℝ, e = 1 / 10 ∨ e = -(1 / 10) → IsNondegenerateCylinderModel fieldNegationSymmetry fieldSymbolComplexStructure (D.cylinderModel e s)

def WeightProperties : Prop := IsWeight doubledLengthScale ∧ IsWeight coshWeight ∧ IsWeight connectionWeight ∧ IsScaledDerivBounded 0 connectionWeight ∧ (∀ a, IsWeight (modelWeight a)) ∧
  (∀ z, doubledLengthScale (-z) = doubledLengthScale z ∧ coshWeight (-z) = coshWeight z ∧ connectionWeight (-z) = connectionWeight z ∧ 0 < doubledLengthScale z ∧ doubledLengthScale z ≤ 1 ∧ (1 / 2 ≤ ‖z‖ → doubledLengthScale z = 1) ∧
    (z ≠ 0 → ‖z‖ ≤ 1 / 4 → doubledLengthScale z = 2 * ‖z‖) ∧ ∀ a, modelWeight a (-z) = modelWeight a z) ∧
  ∀ D : CouplingPath, CouplingPath.IsAdmissible D → ContDiff ℝ ∞ D.coneExponentAt ∧ ContDiff ℝ ∞ D.path.tauAt ∧ ContDiff ℝ ∞ D.path.exponentsAt ∧
    (∀ s, D.path.tauAt s ∈ Set.Icc (0 : ℝ) 1 ∧ 2 / 3 ≤ D.coneExponentAt s ∧ D.coneExponentAt s ≤ 1) ∧ (∀ f, 0 < D.couplings f ∧ D.sqrtTwiceCoupling f * D.invSqrtTwiceCoupling f = 1 ∧ D.sqrtTwiceCoupling f * D.sqrtTwiceCoupling f = 2 * D.couplings f) ∧
    (∀ s z, Real.exp ((D.warpedMetricAt s).logConformalFactor z) = lengthScale z ^ (D.coneExponentAt s - 1)) ∧
    IsWeightFamily D.baseConnectionWeight ∧ IsWeightFamily D.fiberConnectionWeight ∧ IsWeightFamily D.spinorWeight ∧ IsWeightFamily D.baseConnectionDualWeight ∧ IsWeightFamily D.fiberConnectionDualWeight ∧ IsWeightFamily D.spinorDualWeight ∧ IsWeightFamily D.weightedPairingRatio ∧ IsWeightFamily D.pairingRatio ∧
    IsWeightFamily (fun s z => (D.baseConnectionWeight s z)⁻¹) ∧ IsWeightFamily (fun s z => (D.fiberConnectionWeight s z)⁻¹) ∧ IsWeightFamily (fun s z => (D.spinorWeight s z)⁻¹) ∧
    IsWeightFamily (fun s => (D.warpedMetricAt s).firstFiberWarp) ∧ IsWeightFamily (fun s => (D.warpedMetricAt s).secondFiberWarp) ∧ IsWeightFamily (fun s => (D.warpedMetricAt s).fiberWarpProduct) ∧
    (∀ s, IsScaledDerivBounded (-2) (D.weightedPairingRatio s) ∧ IsScaledDerivBounded (-2) (D.pairingRatio s)) ∧
    ∀ s z, D.baseConnectionWeight s (-z) = D.baseConnectionWeight s z ∧ D.fiberConnectionWeight s (-z) = D.fiberConnectionWeight s z ∧ D.spinorWeight s (-z) = D.spinorWeight s z ∧ D.baseConnectionDualWeight s (-z) = D.baseConnectionDualWeight s z ∧
      D.fiberConnectionDualWeight s (-z) = D.fiberConnectionDualWeight s z ∧ D.spinorDualWeight s (-z) = D.spinorDualWeight s z ∧ D.weightedPairingRatio s (-z) = D.weightedPairingRatio s z ∧ D.pairingRatio s (-z) = D.pairingRatio s z ∧
      (D.warpedMetricAt s).logConformalFactor (-z) = (D.warpedMetricAt s).logConformalFactor z ∧ (D.warpedMetricAt s).firstFiberWarp (-z) = (D.warpedMetricAt s).firstFiberWarp z ∧ (D.warpedMetricAt s).secondFiberWarp (-z) = (D.warpedMetricAt s).secondFiberWarp z ∧
      (1 ≤ ‖z‖ → ∀ s', D.fieldNormalization s z = D.fieldNormalization s' z ∧ D.equationNormalization s z = D.equationNormalization s' z ∧ D.gaugeNormalization s z = D.gaugeNormalization s' z ∧ D.referenceConfigurationAt s z = D.referenceConfigurationAt s' z)

def CoefficientsScaledBoundedEquivariant : Prop := ∀ D : CouplingPath, CouplingPath.IsAdmissible D → IsScaledDerivBoundedFamily 0 D.symmetricModelPart ∧ IsScaledDerivBoundedFamily 0 D.fiberDirectionPart ∧ IsScaledDerivBoundedFamily (-1) D.remainderPart ∧ IsScaledDerivBoundedFamily 0 D.modelCoefficient ∧
  (∀ s, IsScaledDerivBounded 0 (D.conjugatedZerothOrderPart s)) ∧
  (∀ s, IsRapidlyDecaying fun z => diskCutoff z • D.fiberDirectionPart s z) ∧
  (∀ j, IsScaledDerivBoundedFamily 0 fun s z => lengthScale z • D.basePotential s z j) ∧ IsScaledDerivBoundedFamily 0 (fun s => firstFiberPotential (D.referenceConfigurationAt s)) ∧ IsScaledDerivBoundedFamily 0 (fun s => secondFiberPotential (D.referenceConfigurationAt s)) ∧
  ∀ s, ∀ z ∈ originComplement, D.symmetricModelPart s z ∘L fieldNegationSymmetry = deformationNegationSymmetry ∘L D.symmetricModelPart s (-z) ∧ D.fiberDirectionPart s z ∘L fieldNegationSymmetry = deformationNegationSymmetry ∘L D.fiberDirectionPart s (-z) ∧
    D.remainderPart s z ∘L fieldNegationSymmetry = deformationNegationSymmetry ∘L D.remainderPart s (-z) ∧ D.conjugatedZerothOrderPart s z ∘L fieldNegationSymmetry = deformationNegationSymmetry ∘L D.conjugatedZerothOrderPart s (-z)

def CoefficientAsymptotics : Prop := ∀ D : CouplingPath, CouplingPath.IsAdmissible D → ∀ s, ∀ ε > (0 : ℝ), ∃ R, ∀ z ∈ originComplement, R < slowWeight z →
  (z ∈ innerDisk → ‖D.symmetricModelPart s z - symbol 0 ∘L angularRotation fieldSymbolComplexStructure z ∘L D.cylinderModel (1 / 10) s‖ ≤ ε ∧ ‖D.fiberDirectionPart s z‖ ≤ ε ∧
    ‖D.conjugatedZerothOrderPart s z - symbol 0 ∘L angularRotation fieldSymbolComplexStructure z ∘L D.cylinderModel (-(1 / 10)) s‖ ≤ ε) ∧
  (z ∈ outsideUnitDisk → ‖D.symmetricModelPart s z - D.massTerm‖ ≤ ε ∧ ‖D.conjugatedZerothOrderPart s z - D.modelCoefficient s z‖ ≤ ε)

def NormalisedOperatorAtReference : Prop := ∀ D : CouplingPath, CouplingPath.IsAdmissible D → ∀ s (u : ℂ → FieldSpace), ∀ z ∈ originComplement, DifferentiableAt ℝ u z →
  D.normalizedDeformationOperator s (D.referenceConfigurationAt s) u z = slowWeight z • firstOrderOperator symbol (D.modelCoefficient s) u z

def HomotopyCoercivity : Prop := ∀ D : CouplingPath, CouplingPath.IsAdmissible D → ∀ s, IsOrthonormalAnticommuting symbol ∧ IsOrthonormalAnticommuting (fun i => -symbolAdjoint i) ∧
  (∀ (θ : ℝ) (K : ℂ → FieldSpace →L[ℝ] DeformationTarget), IsScaledDerivBounded (-1) K →
    IsGloballyCoercive fieldNegationSymmetry symbol (fun z => D.symmetricModelPart s z + θ • D.fiberDirectionPart s z + K z) ∧
    IsGloballyCoercive deformationNegationSymmetry (fun i => -symbolAdjoint i)
      (adjointZerothOrderTerm symbolAdjoint fun z => ContinuousLinearMap.adjoint (𝕜 := ℝ) (D.symmetricModelPart s z + θ • D.fiberDirectionPart s z + K z))) ∧
  IsGloballyCoercive fieldNegationSymmetry symbol (D.conjugatedZerothOrderPart s) ∧
  IsGloballyCoercive deformationNegationSymmetry (fun i => -symbolAdjoint i) (adjointZerothOrderTerm symbolAdjoint fun z => ContinuousLinearMap.adjoint (𝕜 := ℝ) (D.conjugatedZerothOrderPart s z))

def HolonomyCentraliserProperties : Prop := ∀ D : CouplingPath, CouplingPath.IsAdmissible D → ∀ s,
  (∀ ξ, ξ ∈ D.gaugeAlgebraLimitSubspace ↔ InfinitesimalGaugeAlgebra.adjointAction (imaginaryUnitGauge * torusExp (D.path.exponentsAt s) Real.pi) ξ = ξ) ∧
  (∀ w : GaugeAlgebra, (∀ p, InfinitesimalGaugeAlgebra.adjointAction (imaginaryUnitGauge * torusExp (D.path.exponentsAt s) Real.pi) p = p → ⟪p, w⟫ = 0) →
    ‖w‖ ≤ ‖InfinitesimalGaugeAlgebra.adjointAction (imaginaryUnitGauge * torusExp (D.path.exponentsAt s) Real.pi) w - w‖) ∧
  (∀ g ∈ unitary (GaugeAmbientAlgebra 2 2), g * (imaginaryUnitGauge * torusExp (D.path.exponentsAt s) Real.pi) = (imaginaryUnitGauge * torusExp (D.path.exponentsAt s) Real.pi) * g →
    bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g ∈ D.fibreAlgebraLimitSubspace) ∧
  (∀ ξ ∈ D.gaugeAlgebraLimitSubspace, ∀ (a : GaugeFactor 2 2 → ℝ), InfinitesimalGaugeAlgebra.couplingScale a ξ ∈ D.gaugeAlgebraLimitSubspace) ∧
  (∀ ξ ∈ D.gaugeAlgebraLimitSubspace, ∀ θ, InfinitesimalGaugeAlgebra.adjointAction (torusExp (D.path.exponentsAt s) θ) ξ = InfinitesimalGaugeAlgebra.adjointAction (torusExp D.path.exponentsStart θ) ξ) ∧
  ∀ w ∈ D.fibreAlgebraLimitSubspace, ∀ θ, fibreConj (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra (torusExp (D.path.exponentsAt s) θ)) w = fibreConj (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra (torusExp D.path.exponentsStart θ)) w

def TipParallelSectionProperties : Prop := ∀ D : CouplingPath, CouplingPath.IsAdmissible D → fibreOne ∈ D.fibreAlgebraLimitSubspace ∧ (∀ w ∈ D.fibreAlgebraLimitSubspace, w.star ∈ D.fibreAlgebraLimitSubspace ∧ InfinitesimalGaugeAlgebra.ofGaugeAlgebra w.gaugePart ∈ D.gaugeAlgebraLimitSubspace ∧
    (∀ w' ∈ D.fibreAlgebraLimitSubspace, w.mul w' ∈ D.fibreAlgebraLimitSubspace) ∧ (∀ ξ ∈ D.gaugeAlgebraLimitSubspace, w.adjointPart ξ ∈ D.gaugeAlgebraLimitSubspace) ∧ IsScaledDerivBounded 0 (D.fibreAlgebraAngularTransport w) ∧
    ∀ z ∈ originComplement, D.fibreAlgebraAngularTransport w z = fibreNegationSymmetry (D.fibreAlgebraAngularTransport w (-z)) ∧ fderiv ℝ (D.fibreAlgebraAngularTransport w) z z = 0 ∧
      (∀ (r θ : ℝ), 0 < r → D.fibreAlgebraAngularTransport w (r * Complex.exp (θ * Complex.I)) = fibreConj (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra (torusExp D.path.exponentsStart θ)) w) ∧
      ∀ s, fderiv ℝ (D.fibreAlgebraAngularTransport w) z (Complex.I * z) = fibreCommutator (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra (torusVector (D.path.exponentsAt s))) (D.fibreAlgebraAngularTransport w z)) ∧
  (∀ ξ ∈ D.gaugeAlgebraLimitSubspace, bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra ξ ∈ D.fibreAlgebraLimitSubspace ∧ IsScaledDerivBounded 0 (D.gaugeAlgebraAngularTransport ξ) ∧
    ∀ z ∈ originComplement, D.gaugeAlgebraAngularTransport ξ z = gaugeNegationSymmetry (D.gaugeAlgebraAngularTransport ξ (-z)) ∧ fderiv ℝ (D.gaugeAlgebraAngularTransport ξ) z z = 0 ∧
      (∀ (r θ : ℝ), 0 < r → D.gaugeAlgebraAngularTransport ξ (r * Complex.exp (θ * Complex.I)) = InfinitesimalGaugeAlgebra.adjointAction (torusExp D.path.exponentsStart θ) ξ) ∧
      ∀ s, fderiv ℝ (D.gaugeAlgebraAngularTransport ξ) z (Complex.I * z) = InfinitesimalGaugeAlgebra.bracket (torusVector (D.path.exponentsAt s)) (D.gaugeAlgebraAngularTransport ξ z)) ∧
  (∀ (w w' : ModelFibreAlgebra) (ξ : GaugeAlgebra) z, D.fibreAlgebraAngularTransport (w.mul w') z = (D.fibreAlgebraAngularTransport w z).mul (D.fibreAlgebraAngularTransport w' z) ∧
    D.fibreAlgebraAngularTransport w.star z = (D.fibreAlgebraAngularTransport w z).star ∧ D.fibreAlgebraAngularTransport fibreOne z = fibreOne ∧ D.fibreAlgebraAngularTransport (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra ξ) z = bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra (D.gaugeAlgebraAngularTransport ξ z) ∧
    D.gaugeAlgebraAngularTransport (InfinitesimalGaugeAlgebra.ofGaugeAlgebra w.gaugePart) z = InfinitesimalGaugeAlgebra.ofGaugeAlgebra (D.fibreAlgebraAngularTransport w z).gaugePart ∧ D.gaugeAlgebraAngularTransport (w.adjointPart ξ) z = (D.fibreAlgebraAngularTransport w z).adjointPart (D.gaugeAlgebraAngularTransport ξ z) ∧
    ‖D.gaugeAlgebraAngularTransport ξ z‖ = ‖ξ‖) ∧ (∃ C, ∀ w z, ‖D.fibreAlgebraAngularTransport w z‖ ≤ C * ‖w‖ ∧ ‖w‖ ≤ C * ‖D.fibreAlgebraAngularTransport w z‖) ∧
  (∀ g : D.FibreAlgebraSectionSpace, IsScaledDerivBounded 0 (fibreAlgebraFunction g) ∧ (∀ z ∈ originComplement, fibreAlgebraFunction g z = fibreNegationSymmetry (fibreAlgebraFunction g (-z))) ∧ ((∀ z ∈ originComplement, fibreAlgebraFunction g z = 0) → g = 0) ∧
    Tendsto (fun r : ℝ => fibreAlgebraFunction g r) (𝓝[>] 0) (𝓝 (scalarPart g • fibreOne + limitValue g)) ∧
    Tendsto (fibreAlgebraFunction g) (cocompact ℂ) (𝓝 (scalarPart g • fibreOne))) ∧
  (∀ ξ : D.GaugeAlgebraSectionSpace, IsScaledDerivBounded 0 (gaugeAlgebraFunction ξ) ∧ (∀ z ∈ originComplement, gaugeAlgebraFunction ξ z = gaugeNegationSymmetry (gaugeAlgebraFunction ξ (-z))) ∧ ((∀ z ∈ originComplement, gaugeAlgebraFunction ξ z = 0) → ξ = 0) ∧
    Tendsto (gaugeAlgebraFunction ξ) (cocompact ℂ) (𝓝 0)) ∧
  (∀ (g h : D.FibreAlgebraSectionSpace) (c : ℝ) z, fibreAlgebraFunction (g + h) z = fibreAlgebraFunction g z + fibreAlgebraFunction h z ∧ fibreAlgebraFunction (c • g) z = c • fibreAlgebraFunction g z) ∧
  ∀ (g h : D.GaugeAlgebraSectionSpace) (c : ℝ) z, gaugeAlgebraFunction (g + h) z = gaugeAlgebraFunction g z + gaugeAlgebraFunction h z ∧ gaugeAlgebraFunction (c • g) z = c • gaugeAlgebraFunction g z

end MonopoleEquations
