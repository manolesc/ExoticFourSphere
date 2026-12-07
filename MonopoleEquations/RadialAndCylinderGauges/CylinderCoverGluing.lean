import MonopoleEquations.RadialAndCylinderGauges.RemovableSingularities
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace PlanarFieldEquations
abbrev piMulI : ℂ := Real.pi * Complex.I
def expTwoThirds (w : ℂ) : ℂ := Complex.exp (2 / 3 * w)
def toCylinderFrameOfBranched (c : ℂ → FieldSpace) : ℂ → FieldSpace := fieldPullback expTwoThirds (fun w => rotationLift (2 / 3 * w.im) 1) c
def polynomialToCylinderFrame (e : ℂ → BoundedPolynomialMap) (w : ℂ) : BoundedPolynomialMap := (e (Complex.exp w)).conjugate (rotationLift w.im 1)
def ofCylinderFrame (f : ℂ → FieldSpace) (z : ℂ) : FieldSpace := fieldSymmetryAction (rotationLift (-Complex.arg z) 1) (f (Complex.log z))
def branchedOfCylinderFrame (f : ℂ → FieldSpace) (u : ℂ) : FieldSpace := fieldSymmetryAction (rotationLift (-Complex.arg u) 1) (f (3 / 2 * Complex.log u))
def IsGaugePeriodic (h : GaugeAmbientAlgebra 2 2) (f : ℂ → FieldSpace) : Prop := ∀ w, f w = fieldSymmetryAction (1, 1, h) (f (w + piMulI))
def SatisfiesShiftRelation (S : Set ℝ) (h γ : GaugeAmbientAlgebra 2 2) (k : ℂ → GaugeAmbientAlgebra 2 2) : Prop :=
  ∀ w : ℂ, w.re ∈ S → k w * h = γ * star imaginaryUnitGauge * k (w + piMulI)
def spinorPlaneFrame (f : ℂ → FieldSpace) (w : ℂ) : MatterSpace := bifundamentalDoubletFirstRep.quaternionMul (quaternionExpJ (w.im / 2)) (spinorField f w)
def torusExpIm (y : Fin 4 → ℝ) (w : ℂ) : GaugeAmbientAlgebra 2 2 := torusExp y w.im
def IsNegationEquivariant (g : ℂ → GaugeAmbientAlgebra 2 2) : Prop := ∀ z ∈ puncturedPlane, g z * imaginaryUnitGauge = imaginaryUnitGauge * g (-z)
end PlanarFieldEquations
open PlanarFieldEquations

def CylinderCoverProperties : Prop :=
  (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ w, (cylinderMetric τ).logConformalFactor (w + piMulI) = (cylinderMetric τ).logConformalFactor w ∧ (cylinderMetric τ).firstFiberWarp (w + piMulI) = (cylinderMetric τ).firstFiberWarp w ∧ (cylinderMetric τ).secondFiberWarp (w + piMulI) = (cylinderMetric τ).secondFiberWarp w) ∧
  (∀ c : ℂ → FieldSpace, (∀ z ∈ puncturedPlane, ofCylinderFrame (toCylinderFrame c) z = c z) ∧ (∀ w, spinorPlaneFrame (toCylinderFrame c) w = spinorField c (Complex.exp w)) ∧
    (∀ w, ‖toCylinderFrame c w‖ = ‖c (Complex.exp w)‖ ∧ firstFiberPotential (toCylinderFrame c) w = firstFiberPotential c (Complex.exp w) ∧ secondFiberPotential (toCylinderFrame c) w = secondFiberPotential c (Complex.exp w)) ∧
    (∀ τ w, potentialRe (cylinderMetric τ) (toCylinderFrame c) w = (Complex.exp w).re • potentialRe (warpedMetric τ) c (Complex.exp w) +
        (Complex.exp w).im • potentialIm (warpedMetric τ) c (Complex.exp w) ∧
      potentialIm (cylinderMetric τ) (toCylinderFrame c) w = -(Complex.exp w).im • potentialRe (warpedMetric τ) c (Complex.exp w) +
        (Complex.exp w).re • potentialIm (warpedMetric τ) c (Complex.exp w)) ∧
    (ContDiffOn ℝ ∞ c puncturedPlane → ContDiff ℝ ∞ (toCylinderFrame c)) ∧
    ((∀ z ∈ puncturedPlane, c z = fieldSymmetryAction negationLift (c (-z))) → IsGaugePeriodic (star imaginaryUnitGauge) (toCylinderFrame c))) ∧
  (∀ f : ℂ → FieldSpace, ContDiff ℝ ∞ f → IsGaugePeriodic (star imaginaryUnitGauge) f → ContDiffOn ℝ ∞ (ofCylinderFrame f) puncturedPlane ∧ toCylinderFrame (ofCylinderFrame f) = f ∧
    ∀ z ∈ puncturedPlane, ofCylinderFrame f z = fieldSymmetryAction negationLift (ofCylinderFrame f (-z))) ∧
  (∀ G : ℂ → GaugeAmbientAlgebra 2 2, IsSmoothUnitaryGauge Set.univ G → (∀ w, G w * imaginaryUnitGauge = imaginaryUnitGauge * G (w + piMulI)) →
    IsSmoothUnitaryGauge puncturedPlane (fun z => G (Complex.log z)) ∧ IsNegationEquivariant (fun z => G (Complex.log z)) ∧
    ∀ w, G (Complex.log (Complex.exp w)) = G w) ∧
  (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ (g : ℂ → GaugeAmbientAlgebra 2 2) (c : ℂ → FieldSpace), IsSmoothUnitaryGauge puncturedPlane g → ContDiffOn ℝ ∞ c puncturedPlane →
    toCylinderFrame (planarGaugeAction (warpedMetric τ) g c) = planarGaugeAction (cylinderMetric τ) (fun w => g (Complex.exp w)) (toCylinderFrame c)) ∧
  ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ (h γ : GaugeAmbientAlgebra 2 2) (k : ℂ → GaugeAmbientAlgebra 2 2) (f : ℂ → FieldSpace), h ∈ unitary (GaugeAmbientAlgebra 2 2) → γ ∈ actionKernel → IsSmoothUnitaryGauge Set.univ k →
    SatisfiesShiftRelation Set.univ h γ k → ContDiff ℝ ∞ f → IsGaugePeriodic h f →
    IsGaugePeriodic (star imaginaryUnitGauge) (planarGaugeAction (cylinderMetric τ) k f) ∧ IsGaugePeriodic (star imaginaryUnitGauge) fun w => fieldSymmetryAction (1, 1, k w) (f w)

def BranchedCylinderCoverProperties : Prop := ConformalCoordChange Set.univ (cylinderMetric 0) Set.univ branchedCoverMetric expTwoThirds (fun w => 2 / 3 * w.im) ∧
  (∀ c : ℂ → FieldSpace, (∀ u ∈ puncturedPlane, branchedOfCylinderFrame (toCylinderFrameOfBranched c) u = c u) ∧ (∀ w, ‖toCylinderFrameOfBranched c w‖ = ‖c (expTwoThirds w)‖ ∧
      spinorField c (expTwoThirds w) = bifundamentalDoubletFirstRep.quaternionMul (quaternionExpJ (-(2 / 3 * w.im) / 4)) (spinorPlaneFrame (toCylinderFrameOfBranched c) w) ∧
      firstFiberPotential (toCylinderFrameOfBranched c) w = firstFiberPotential c (expTwoThirds w) ∧ secondFiberPotential (toCylinderFrameOfBranched c) w = secondFiberPotential c (expTwoThirds w) ∧
      potentialRe (cylinderMetric 0) (toCylinderFrameOfBranched c) w = (2 / 3 : ℝ) • ((expTwoThirds w).re • potentialRe branchedCoverMetric c (expTwoThirds w) + (expTwoThirds w).im • potentialIm branchedCoverMetric c (expTwoThirds w)) ∧
      potentialIm (cylinderMetric 0) (toCylinderFrameOfBranched c) w = (2 / 3 : ℝ) • (-(expTwoThirds w).im • potentialRe branchedCoverMetric c (expTwoThirds w) + (expTwoThirds w).re • potentialIm branchedCoverMetric c (expTwoThirds w))) ∧
    (∀ w, toCylinderFrameOfBranched c (w + 3 * piMulI) = fieldSymmetryAction (1, 1, centralInvolution) (toCylinderFrameOfBranched c w)) ∧ (ContDiffOn ℝ ∞ c puncturedPlane → ContDiff ℝ ∞ (toCylinderFrameOfBranched c)) ∧
    ∀ h ∈ unitary (GaugeAmbientAlgebra 2 2), (IsThreefoldEquivariant h c → IsGaugePeriodic h (toCylinderFrameOfBranched c)) ∧
      (Continuous c → IsGaugePeriodic h (toCylinderFrameOfBranched c) → IsThreefoldEquivariant h c)) ∧
  (∀ (f : ℂ → FieldSpace) (h : GaugeAmbientAlgebra 2 2), ContDiff ℝ ∞ f → h ∈ unitary (GaugeAmbientAlgebra 2 2) → h ^ 3 * centralInvolution ∈ actionKernel → IsGaugePeriodic h f →
    ContDiffOn ℝ ∞ (branchedOfCylinderFrame f) puncturedPlane ∧ toCylinderFrameOfBranched (branchedOfCylinderFrame f) = f) ∧
  (∀ G : ℂ → GaugeAmbientAlgebra 2 2, IsSmoothUnitaryGauge Set.univ G → (∀ w, G (w + 3 * piMulI) = G w) →
    IsSmoothUnitaryGauge puncturedPlane (fun u => G (3 / 2 * Complex.log u)) ∧ ∀ w, G (3 / 2 * Complex.log (expTwoThirds w)) = G w) ∧
  ∀ (g : ℂ → GaugeAmbientAlgebra 2 2) (c : ℂ → FieldSpace), IsSmoothUnitaryGauge puncturedPlane g → ContDiffOn ℝ ∞ c puncturedPlane →
    toCylinderFrameOfBranched (planarGaugeAction branchedCoverMetric g c) = planarGaugeAction (cylinderMetric 0) (fun w => g (expTwoThirds w)) (toCylinderFrameOfBranched c)

def TorusGaugeCylinderProperties : Prop := ∀ y, SatisfiesShiftRelation Set.univ (typeIsotropy y) 1 (torusExpIm y) ∧ IsSmoothUnitaryGauge Set.univ (torusExpIm y) ∧
  ∀ c : ℂ → FieldSpace, ContDiffOn ℝ ∞ c puncturedPlane → (∀ z ∈ puncturedPlane, c z = fieldSymmetryAction negationLift (c (-z))) →
    IsGaugePeriodic (typeIsotropy y) (planarGaugeAction (cylinderMetric 0) (torusExpIm (-y)) (toCylinderFrame c)) ∧ IsGaugePeriodic (typeIsotropy y) (fun w => fieldSymmetryAction (1, 1, torusExpIm (-y) w) (toCylinderFrame c w)) ∧
    (∀ u ∈ puncturedPlane, toBranchedFrame y c u = branchedOfCylinderFrame (planarGaugeAction (cylinderMetric 0) (torusExpIm (-y)) (toCylinderFrame c)) u ∧
      toBranchedFrameVariation y c u = branchedOfCylinderFrame (fun w => fieldSymmetryAction (1, 1, torusExpIm (-y) w) (toCylinderFrame c w)) u) ∧
    (y ∈ allTypes → ContDiffOn ℝ ∞ (toBranchedFrame y c) puncturedPlane ∧ toCylinderFrameOfBranched (toBranchedFrame y c) = planarGaugeAction (cylinderMetric 0) (torusExpIm (-y)) (toCylinderFrame c) ∧
      ∀ cU, IsBranchedExtension y c cU → toCylinderFrameOfBranched cU = planarGaugeAction (cylinderMetric 0) (torusExpIm (-y)) (toCylinderFrame c) ∧ toCylinderFrame c = planarGaugeAction (cylinderMetric 0) (torusExpIm y) (toCylinderFrameOfBranched cU) ∧
        IsThreefoldEquivariant (typeIsotropy y) cU)

def EquationsChartCompatibility : Prop := ∀ (t₀ t' : ℝ) (e : ℂ → BoundedPolynomialMap) (c v : ℂ → FieldSpace), ContDiffOn ℝ ∞ c puncturedPlane → ContDiffOn ℝ ∞ v puncturedPlane →
  (∀ z, (e z).IsEquivariant) → (∀ w, (polynomialToCylinderFrame e w).IsEquivariant) ∧
  (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ w, perturbedEquations (doubletCouplings t₀ t') (cylinderMetric τ) (polynomialToCylinderFrame e) (toCylinderFrame c) w =
      equationSymmetryAction (rotationLift w.im 1) (perturbedEquations (doubletCouplings t₀ t') (warpedMetric τ) e c (Complex.exp w)) ∧
    perturbedLinearization (doubletCouplings t₀ t') (cylinderMetric τ) (polynomialToCylinderFrame e) (toCylinderFrame c) (toCylinderFrame v) w =
      equationSymmetryAction (rotationLift w.im 1) (perturbedLinearization (doubletCouplings t₀ t') (warpedMetric τ) e c v (Complex.exp w)) ∧
    gaugeFixingCondition (doubletCouplings t₀ t') (cylinderMetric τ) (toCylinderFrame c) (toCylinderFrame v) w = gaugeFixingCondition (doubletCouplings t₀ t') (warpedMetric τ) c v (Complex.exp w) ∧
    planarDefectDensity t₀ t' (cylinderMetric τ) (toCylinderFrame c) w = planarDefectDensity t₀ t' (warpedMetric τ) c (Complex.exp w) ∧
    (cylinderMetric τ).volumeDensity w = (warpedMetric τ).volumeDensity (Complex.exp w) * ‖Complex.exp w‖ ^ 2) ∧
  ((∀ z, e z = (e (-z)).conjugate (rotationLift (-Real.pi) 1)) → ∀ w,
    perturbedEquations (doubletCouplings t₀ t') (cylinderMetric 0) (polynomialToCylinderFrame e) (toCylinderFrameOfBranched c) w =
      equationSymmetryAction (rotationLift (2 / 3 * w.im) 1) (perturbedEquations (doubletCouplings t₀ t') branchedCoverMetric (polynomialToBranchedFrame e) c (expTwoThirds w)) ∧
    perturbedLinearization (doubletCouplings t₀ t') (cylinderMetric 0) (polynomialToCylinderFrame e) (toCylinderFrameOfBranched c) (toCylinderFrameOfBranched v) w =
      equationSymmetryAction (rotationLift (2 / 3 * w.im) 1) (perturbedLinearization (doubletCouplings t₀ t') branchedCoverMetric (polynomialToBranchedFrame e) c v (expTwoThirds w)) ∧
    gaugeFixingCondition (doubletCouplings t₀ t') (cylinderMetric 0) (toCylinderFrameOfBranched c) (toCylinderFrameOfBranched v) w = gaugeFixingCondition (doubletCouplings t₀ t') branchedCoverMetric c v (expTwoThirds w) ∧
    planarDefectDensity t₀ t' (cylinderMetric 0) (toCylinderFrameOfBranched c) w = planarDefectDensity t₀ t' branchedCoverMetric c (expTwoThirds w) ∧
    (cylinderMetric 0).volumeDensity w = branchedCoverMetric.volumeDensity (expTwoThirds w) * (2 / 3 * ‖expTwoThirds w‖) ^ 2)

def PlaneIntegrabilityEquivalence : Prop := ∀ F Fz Fu : ℂ → ℝ, Continuous F → (∀ w, F (w + piMulI) = F w) →
  (∀ w, F w = Fz (Complex.exp w) * ‖Complex.exp w‖ ^ 2) → (∀ w, F w = Fu (expTwoThirds w) * (2 / 3 * ‖expTwoThirds w‖) ^ 2) →
  (IntegrableOn Fz puncturedPlane ↔ Integrable Fu)

def WeightedAlgebraMapProperties : Prop := ∀ y, WeightedAlgebraMap y 1 (fun _ => 1) ∧
  (∀ l f, WeightedAlgebraMap y l f → AllDerivsBoundedAwayFromOrigin f ∧ ScaledDerivBigONearOrigin 0 1 f ∧ ScaledDerivBigONearOrigin (1 / 10) 1 (scaledCovariantDeriv y f) ∧ WeightedAlgebraMap y (star l) (star f) ∧
    ∀ l' f', WeightedAlgebraMap y l' f' → WeightedAlgebraMap y (l * l') (f * f')) ∧
  ∀ l f, ContDiffOn ℝ ∞ f puncturedPlane → IsNegationEquivariant f → (∃ ρ > 0, ScaledDerivBigONearOrigin (1 / 10) ρ fun z => f z - 1) → AllDerivsWeightedL2AwayFromOrigin (fun z => f z - l) →
    WeightedAlgebraMap y l f

def WeightedVariationCharacterization : Prop := ∀ τ ∈ Set.Icc (0 : ℝ) 1, (∀ v, WeightedVariation τ v ↔ ContDiffOn ℝ ∞ v puncturedPlane ∧ (∀ z ∈ puncturedPlane, v z = fieldSymmetryAction negationLift (v (-z))) ∧
    (∃ ρ > 0, ScaledDerivBigONearOrigin (-(9 / 10)) ρ (potentialRe (warpedMetric τ) v) ∧ ScaledDerivBigONearOrigin (-(9 / 10)) ρ (potentialIm (warpedMetric τ) v) ∧ ScaledDerivBigONearOrigin (-(1 / 10)) ρ (firstFiberPotential v) ∧
      ScaledDerivBigONearOrigin (-(1 / 10)) ρ (secondFiberPotential v) ∧ ScaledDerivBigONearOrigin (-(coneExponent τ / 2)) ρ (spinorField v)) ∧ AllDerivsWeightedL2AwayFromOrigin v) ∧
  (∀ v, ContDiffOn ℝ ∞ v puncturedPlane → (∀ z ∈ puncturedPlane, v z = fieldSymmetryAction negationLift (v (-z))) → (∃ ρ > 0, ScaledDerivBigONearOrigin 0 ρ v) → AllDerivsWeightedL2AwayFromOrigin v → WeightedVariation τ v) ∧
  ∀ y c, WeightedConfiguration τ y c → ContDiffOn ℝ ∞ c puncturedPlane ∧ (∀ z ∈ puncturedPlane, c z = fieldSymmetryAction negationLift (c (-z))) ∧ AllDerivsWeightedL2AwayFromOrigin (c - hyperbolicProductSeed) ∧ AllDerivsBoundedAwayFromOrigin c ∧
    AllDerivsWeightedL2AwayFromOrigin (potentialRe (warpedMetric τ) c) ∧ AllDerivsWeightedL2AwayFromOrigin (potentialIm (warpedMetric τ) c) ∧ Tendsto (fun z => c z - hyperbolicProductSeed z) (cocompact ℂ) (𝓝 0) ∧
    ScaledDerivBigONearOrigin (-1) (1 / 4) (potentialRe (warpedMetric τ) c) ∧ ScaledDerivBigONearOrigin (-1) (1 / 4) (potentialIm (warpedMetric τ) c) ∧
    ScaledDerivBigONearOrigin (-(9 / 10)) (1 / 4) (fun z => potentialRe (warpedMetric τ) c z - (z.im / ‖z‖ ^ 2) • torusVector y) ∧
    ScaledDerivBigONearOrigin (-(9 / 10)) (1 / 4) (fun z => potentialIm (warpedMetric τ) c z + (z.re / ‖z‖ ^ 2) • torusVector y) ∧
    ScaledDerivBigONearOrigin (-(1 / 10)) (1 / 4) (firstFiberPotential c) ∧ ScaledDerivBigONearOrigin (-(1 / 10)) (1 / 4) (secondFiberPotential c) ∧ ScaledDerivBigONearOrigin (-(coneExponent τ / 2)) (1 / 4) (spinorField c) ∧
    ∃ C, ExpBoundedOnLeftHalfPlane (1 / 10) (-2) C (potentialRe (cylinderMetric τ) (toCylinderFrame c)) ∧ ExpBoundedOnLeftHalfPlane (1 / 10) (-2) C fun w => potentialIm (cylinderMetric τ) (toCylinderFrame c) w + torusVector y

def TypeGaugeInvariance : Prop := ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ y y' c c' g, WeightedConfiguration τ y c → WeightedConfiguration τ y' c' → IsSmoothUnitaryGauge puncturedPlane g → IsNegationEquivariant g →
  (∀ z ∈ puncturedPlane, c' z = planarGaugeAction (warpedMetric τ) g c z) → Real.sin (Real.pi * y 0) = Real.sin (Real.pi * y' 0) ∧
  Real.sin (Real.pi * y 1) = Real.sin (Real.pi * y' 1) ∧ y 2 = y' 2 ∧ y 3 = y' 3

def IntertwinerIsWeightedGauge : Prop := ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ y c c' g, WeightedConfiguration τ y c → WeightedConfiguration τ y c' → IsSmoothUnitaryGauge puncturedPlane g → IsNegationEquivariant g →
  (∀ z ∈ puncturedPlane, c' z = planarGaugeAction (warpedMetric τ) g c z) → Tendsto g (cocompact ℂ) (𝓝 1) → WeightedGauge y g

def CoverIntertwinerDescends : Prop := ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ y y' c c' G, WeightedConfiguration τ y c → WeightedConfiguration τ y' c' → IsSmoothUnitaryGauge Set.univ G →
  toCylinderFrame c' = planarGaugeAction (cylinderMetric τ) G (toCylinderFrame c) → ∃ γ ∈ actionKernel, ∃ g, IsSmoothUnitaryGauge puncturedPlane g ∧ IsNegationEquivariant g ∧ (∀ w, g (Complex.exp w) = γ * G w) ∧
    (∀ z ∈ puncturedPlane, c' z = planarGaugeAction (warpedMetric τ) g c z) ∧ Tendsto g (cocompact ℂ) (𝓝 1)

def ExistsTemporalGaugeNearOrigin : Prop := ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ y c, WeightedConfiguration τ y c → ∃ g, WeightedGauge y g ∧ (∀ z : ℂ, 1 ≤ ‖z‖ → g z = 1) ∧ ∃ s₁ : ℝ,
  ∀ w : ℂ, w.re < s₁ → potentialRe (cylinderMetric τ) (toCylinderFrame (planarGaugeAction (warpedMetric τ) g c)) w = 0

def BranchedFrameDecayBounds : Prop := ∀ y ∈ allTypes, ∀ (c : ℂ → FieldSpace) (s₁ : ℝ), WeightedConfiguration 0 y c →
  (∀ w : ℂ, w.re < s₁ → potentialRe (cylinderMetric 0) (toCylinderFrame c) w = 0) → ∃ ρ > 0, ρ ≤ 1 / 8 ∧
  ScaledDerivBigONearOrigin (3 / 20 - 1) ρ (potentialRe branchedCoverMetric (toBranchedFrame y c)) ∧ ScaledDerivBigONearOrigin (3 / 20 - 1) ρ (potentialIm branchedCoverMetric (toBranchedFrame y c)) ∧ ScaledDerivBigONearOrigin (-(3 / 20)) ρ (firstFiberPotential (toBranchedFrame y c)) ∧
  ScaledDerivBigONearOrigin (-(3 / 20)) ρ (secondFiberPotential (toBranchedFrame y c)) ∧ ScaledDerivBigONearOrigin (-(1 / 2)) ρ (spinorField (toBranchedFrame y c)) ∧
  ∀ u ∈ puncturedDisc (2 * ρ), u.re • potentialRe branchedCoverMetric (toBranchedFrame y c) u + u.im • potentialIm branchedCoverMetric (toBranchedFrame y c) u = 0

def BranchedOriginRemovable : Prop := ∀ (t : GaugeFactor 2 2 → ℝ) (F : ℂ → FieldSpace) (ρ : ℝ), 0 < ρ → ρ ≤ 1 / 8 → ContDiffOn ℝ ∞ F puncturedPlane →
  ScaledDerivBigONearOrigin (3 / 20 - 1) ρ (potentialRe branchedCoverMetric F) → ScaledDerivBigONearOrigin (3 / 20 - 1) ρ (potentialIm branchedCoverMetric F) → ScaledDerivBigONearOrigin (-(3 / 20)) ρ (firstFiberPotential F) →
  ScaledDerivBigONearOrigin (-(3 / 20)) ρ (secondFiberPotential F) → ScaledDerivBigONearOrigin (-(1 / 2)) ρ (spinorField F) →
  (∀ u ∈ puncturedDisc (2 * ρ), u.re • potentialRe branchedCoverMetric F u + u.im • potentialIm branchedCoverMetric F u = 0 ∧ fieldEquations t branchedCoverMetric F u = 0) →
  ∃ cU, ContDiff ℝ ∞ cU ∧ ∀ u, u ≠ 0 → cU u = F u

def BranchedExtensionClass : Prop := ∃ δ₀ > 0, ∃ K ≥ (1 : ℝ), ∀ δ > 0, δ ≤ δ₀ → ∀ R > 0, ∀ y ∈ allTypes, ∀ c cU, WeightedConfiguration 0 y c →
  IsBranchedExtension y c cU → (∀ z : ℂ, R ≤ ‖z‖ → NearBasePointOrbit (δ / K) (c z).snd) → HasWindingClass (typeClassSign y) (R ^ (2 / 3 : ℝ)) δ fun u => (cU u).snd

def LinearizationDbarForm : Prop := ∀ t : GaugeFactor 2 2 → ℝ, ∃ J : FieldSpace →L[ℝ] FieldSpace, IsOrthogonalComplexStructure J ∧
  ∃ Z : (ℝ × ℝ) × FieldSpace × (MatterSpace →L[ℝ] EquationSpace) → (FieldSpace →L[ℝ] FieldSpace), ContDiff ℝ ∞ Z ∧
  ∀ (e : ℂ → BoundedPolynomialMap) (c v : ℂ → FieldSpace) (z : ℂ), DifferentiableAt ℝ c z → DifferentiableAt ℝ v z →
    perturbedLinearization t hyperbolicPlaneProductMetric e c v z = 0 → gaugeFixingCondition t hyperbolicPlaneProductMetric c v z = 0 →
    dbar J v z = Z ((Real.tanh z.re, Real.tanh z.im), c z, fderiv ℝ (e z).eval (c z).snd) (v z)

def KernelAllDerivsWeightedL2 : Prop := ∀ (t : GaugeFactor 2 2 → ℝ), ∀ τ ∈ Set.Icc (0 : ℝ) 1,
  ∀ (R₁ R₂ : ℝ) (e : ℂ → BoundedPolynomialMap), 2 ≤ R₁ → AdmissiblePerturbation R₁ R₂ (-Real.pi) e → ∀ y c v, WeightedConfiguration τ y c → ContDiffOn ℝ ∞ v puncturedPlane →
  (∀ z ∈ puncturedPlane, perturbedLinearization t (warpedMetric τ) e c v z = 0 ∧ gaugeFixingCondition t (warpedMetric τ) c v z = 0) →
  IntegrableOn (fun z => ‖v z‖ ^ 2 * (warpedMetric τ).volumeDensity z) puncturedPlane → AllDerivsWeightedL2AwayFromOrigin v

def ExtensionGaugeEquivalentOfWeighted : Prop := ∀ y ∈ allTypes, ∀ c c' cU cU', WeightedConfiguration 0 y c → IsBranchedExtension y c cU → IsBranchedExtension y c' cU' → WeightedGaugeEquivalent 0 y c c' → GaugeEquivalent cU cU'

def ExistsSliceGaugeAtInfinity : Prop := ∀ t₀ t' : ℝ, 1 ≤ t₀ → 2 < t' →
  ∀ (R₁ R₂ : ℝ) (e : ℂ → BoundedPolynomialMap), 2 ≤ R₁ → AdmissiblePerturbation R₁ R₂ (-Real.pi) e →
  ∀ h cU, IsEquivariantFiniteDefectSolution t₀ t' (R₁ ^ (2 / 3 : ℝ)) (polynomialToBranchedFrame e) h cU → h ^ 3 * centralInvolution ∈ actionKernel ∧
  ∀ δ > 0, ∃ (S : ℝ) (k : ℂ → GaugeAmbientAlgebra 2 2), ∃ γ ∈ actionKernel, IsSmoothUnitaryGauge {w | S < w.re} k ∧ SatisfiesShiftRelation (Set.Ioi S) h γ k ∧
    ∀ w : ℂ, S < w.re → InSlice δ (bifundamentalDoubletFirstRep.groupAction (k w) (spinorPlaneFrame (toCylinderFrameOfBranched cU) w))

def TorusGaugeGluing : Prop := ∀ (h γ : GaugeAmbientAlgebra 2 2) (S : ℝ) (k₀ : ℂ → GaugeAmbientAlgebra 2 2), h ∈ unitary (GaugeAmbientAlgebra 2 2) → γ ∈ actionKernel →
  h ^ 3 * centralInvolution ∈ actionKernel → IsSmoothUnitaryGauge {w | S < w.re} k₀ → SatisfiesShiftRelation (Set.Ioi S) h γ k₀ →
  ∃ y ∈ allTypes, ∃ p ∈ unitary (GaugeAmbientAlgebra 2 2), ∃ k, IsSmoothUnitaryGauge Set.univ k ∧ SatisfiesShiftRelation Set.univ h γ k ∧
    (∀ w : ℂ, w.re ≤ S - 1 → k w = torusExpIm y w * p) ∧ (∀ w : ℂ, S + 3 ≤ w.re → k w = k₀ w) ∧
    ∀ w, torusExpIm (-y) (w + 3 * piMulI) * k (w + 3 * piMulI) = torusExpIm (-y) w * k w

def SolutionNormalForm : Prop := ∀ t₀ t' : ℝ, 1 ≤ t₀ → 2 < t' →
  ∀ (R₁ R₂ : ℝ) (e : ℂ → BoundedPolynomialMap), 2 ≤ R₁ → AdmissiblePerturbation R₁ R₂ (-Real.pi) e →
  ∀ h cU, IsEquivariantFiniteDefectSolution t₀ t' (R₁ ^ (2 / 3 : ℝ)) (polynomialToBranchedFrame e) h cU →
  ∃ y ∈ allTypes, ∃ c cU', BoundedWeightedSolution t₀ t' 0 y R₁ e c ∧ IsBranchedExtension y c cU' ∧ GaugeEquivalent cU' cU

def ParallelSpinorGaugeToSeed : Prop := ∀ t₀ t' : ℝ, 1 ≤ t₀ → 2 < t' →
  ∀ y c, WeightedConfiguration 1 y c → (∀ z ∈ puncturedPlane, planarDefectDensity t₀ t' hyperbolicPlaneProductMetric c z = 0) →
  ∃ k, IsSmoothUnitaryGauge Set.univ k ∧ toCylinderFrame hyperbolicProductSeed = planarGaugeAction (cylinderMetric 1) k (toCylinderFrame c)

def SeedLinearizationCoercive : Prop := ∀ t₀ t' : ℝ, 1 ≤ t₀ → 2 < t' →
  ∃ μ > 0, ∀ v : ℂ → FieldSpace, ContDiff ℝ ∞ v → HasCompactSupport v →
  μ * ∫ z, ‖v z‖ ^ 2 * coshWeight z ≤
    ∫ z, (‖linearizedEquations (doubletCouplings t₀ t') hyperbolicPlaneProductMetric hyperbolicProductSeed v z‖ ^ 2 + ‖gaugeFixingCondition (doubletCouplings t₀ t') hyperbolicPlaneProductMetric hyperbolicProductSeed v z‖ ^ 2) * coshWeight z

def SeedKernelTrivial : Prop := ∀ t₀ t' : ℝ, 1 ≤ t₀ → 2 < t' →
  ∀ v : ℂ → FieldSpace, ContDiffOn ℝ ∞ v puncturedPlane →
  (∀ z ∈ puncturedPlane, linearizedEquations (doubletCouplings t₀ t') hyperbolicPlaneProductMetric hyperbolicProductSeed v z = 0 ∧ gaugeFixingCondition (doubletCouplings t₀ t') hyperbolicPlaneProductMetric hyperbolicProductSeed v z = 0) →
  (∃ C, ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 → ‖v z‖ ≤ C) → (∃ C, WeightedL2BoundAwayFromOrigin 0 0 C v) → ∀ z ∈ puncturedPlane, v z = 0
end MonopoleEquations
