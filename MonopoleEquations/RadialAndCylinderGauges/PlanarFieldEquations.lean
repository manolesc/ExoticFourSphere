import MonopoleEquations.GaugeRepresentations.NormalFormsAndComplexMoments
import MonopoleEquations.ConnectionsAndCurvature.AssociatedBundleStructure
import MonopoleEquations.SectionSpacesAndFibreAlgebras.FibreAlgebraStructure
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace PlanarFieldEquations

abbrev MatterSpace : Type := QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)
abbrev GaugeAlgebra : Type := InfinitesimalGaugeAlgebra 2 2
abbrev FieldSpace : Type := ConfigurationFibre 2 2 MatterSpace
abbrev EquationSpace : Type := EquationFibre 2 2 MatterSpace
abbrev DeformationTarget : Type := OrthogonalSum (OrthogonalSum GaugeAlgebra (SelfDualTensor GaugeAlgebra)) MatterSpace
def planeComplexCoord (x : RealFourSpace) : ℂ := ⟨x 0, x 2⟩
def complexEmbedding (z : ℂ) : RealFourSpace := WithLp.toLp 2 ![z.re, 0, z.im, 0]
structure WarpedMetric where
  logConformalFactor : ℂ → ℝ
  firstFiberWarp : ℂ → ℝ
  secondFiberWarp : ℂ → ℝ
namespace WarpedMetric
variable (m : WarpedMetric)
def frameScales (z : ℂ) : Fin 4 → ℝ := ![Real.exp (-m.logConformalFactor z), (m.firstFiberWarp z)⁻¹, Real.exp (-m.logConformalFactor z), (m.secondFiberWarp z)⁻¹]
def orthonormalFrame : Frame := fun x => piLpCLM fun i => m.frameScales (planeComplexCoord x) i • piLpProj ℝ i
def fiberWarpProduct (z : ℂ) : ℝ := m.firstFiberWarp z * m.secondFiberWarp z
def volumeDensity (z : ℂ) : ℝ := Real.exp (2 * m.logConformalFactor z) * m.fiberWarpProduct z
def scalarCurvature (z : ℂ) : ℝ := m.orthonormalFrame.scalarCurvature (complexEmbedding z)
structure IsSmoothPositiveOn (U : Set ℂ) : Prop where
  isOpen : IsOpen U
  contDiffOn_logConformalFactor : ContDiffOn ℝ ∞ m.logConformalFactor U
  contDiffOn_firstFiberWarp : ContDiffOn ℝ ∞ m.firstFiberWarp U
  contDiffOn_secondFiberWarp : ContDiffOn ℝ ∞ m.secondFiberWarp U
  fiberWarps_pos : ∀ z ∈ U, 0 < m.firstFiberWarp z ∧ 0 < m.secondFiberWarp z
end WarpedMetric
def liftedPotential (c : ℂ → FieldSpace) : GaugePotential 2 2 := fun x => (c (planeComplexCoord x)).fst
def liftedSpinor (c : ℂ → FieldSpace) : RealFourSpace → MatterSpace := fun x => (c (planeComplexCoord x)).snd
def fieldEquations (t : GaugeFactor 2 2 → ℝ) (m : WarpedMetric) (c : ℂ → FieldSpace) (z : ℂ) : EquationSpace :=
  WithLp.toLp 2 (bifundamentalDoubletFirstRep.curvatureResidual t m.orthonormalFrame (liftedPotential c) (liftedSpinor c) (complexEmbedding z), bifundamentalDoubletFirstRep.chiralOperator m.orthonormalFrame (liftedPotential c) (liftedSpinor c) (complexEmbedding z))
def gaugeFixingCondition (t : GaugeFactor 2 2 → ℝ) (m : WarpedMetric) (c v : ℂ → FieldSpace) (z : ℂ) : GaugeAlgebra :=
  (codiffSelfDualOperator m.orthonormalFrame (adjointConnection (liftedPotential c)) (liftedPotential v) (complexEmbedding z)).fst -
    (2 : ℝ) • InfinitesimalGaugeAlgebra.couplingScale t (bifundamentalDoubletFirstRep.infinitesimalActionDual (c z).snd (v z).snd)
def linearizedEquations (t : GaugeFactor 2 2 → ℝ) (m : WarpedMetric) (c v : ℂ → FieldSpace) (z : ℂ) : EquationSpace :=
  let w := bifundamentalDoubletFirstRep.deformationOperator t m.orthonormalFrame (liftedPotential c) (liftedSpinor c) (fun x => v (planeComplexCoord x)) (complexEmbedding z)
  WithLp.toLp 2 (w.fst.snd, w.snd)
def planarInfinitesimalGaugeAction (m : WarpedMetric) (c : ℂ → FieldSpace) (ξ : ℂ → GaugeAlgebra) (z : ℂ) : FieldSpace :=
  bifundamentalDoubletFirstRep.infinitesimalGaugeAction m.orthonormalFrame (liftedPotential c) (liftedSpinor c) (fun x => ξ (planeComplexCoord x)) (complexEmbedding z)
def planarGaugeAction (m : WarpedMetric) (g : ℂ → GaugeAmbientAlgebra 2 2) (c : ℂ → FieldSpace) (z : ℂ) : FieldSpace :=
  WithLp.toLp 2 (gaugeTransform m.orthonormalFrame (fun x => g (planeComplexCoord x)) (liftedPotential c) (complexEmbedding z), bifundamentalDoubletFirstRep.groupAction (g z) (c z).snd)
structure IsSmoothUnitaryGauge (U : Set ℂ) (g : ℂ → GaugeAmbientAlgebra 2 2) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ g U
  mem_unitary : ∀ z ∈ U, g z ∈ unitary (GaugeAmbientAlgebra 2 2)
def couplingWeightedNormSq (t : GaugeFactor 2 2 → ℝ) (η : SelfDualTensor GaugeAlgebra) : ℝ := ∑ a, ∑ α : GaugeAlgebraBasisIndex 2 2, (η a α) ^ 2 / t α.factor
def planarDefectDensity (t₀ t' : ℝ) (m : WarpedMetric) (c : ℂ → FieldSpace) (z : ℂ) : ℝ :=
  2 * ‖covariantDeriv m.orthonormalFrame (bifundamentalDoubletFirstRep.positiveSpinorConnection m.orthonormalFrame (liftedPotential c)) (liftedSpinor c) (complexEmbedding z)‖ ^ 2 +
    couplingWeightedNormSq (doubletCouplings t₀ t') (antiSelfDualFieldStrength m.orthonormalFrame (liftedPotential c) (complexEmbedding z)) + doubletFirstDefect t₀ t' (c z).snd +
    (‖(c z).snd‖ ^ 2 + 3 / 4 * m.scalarCurvature z) ^ 2 / 3

def fieldSymmetryAction (k : SpinGaugeMonoid 2 2) : FieldSpace →L[ℝ] FieldSpace :=
  orthogonalSumProd (pullbackTensorMap (leftRightMulCLM (star k.1) (star k.2.1)) (InfinitesimalGaugeAlgebra.adjointAction k.2.2) ∘L orthogonalSumFst _ _) (bifundamentalDoubletFirstRep.positiveAction k ∘L orthogonalSumSnd _ _)
def equationSymmetryAction (k : SpinGaugeMonoid 2 2) : EquationSpace →L[ℝ] EquationSpace :=
  orthogonalSumProd (selfDualTensorMap k.1 (InfinitesimalGaugeAlgebra.adjointAction k.2.2) ∘L orthogonalSumFst _ _) (bifundamentalDoubletFirstRep.negativeAction k ∘L orthogonalSumSnd _ _)
def quaternionExpJ (α : ℝ) : ℍ := quaternionMk (Real.cos α) 0 (Real.sin α) 0
def rotationLift (α : ℝ) (h : GaugeAmbientAlgebra 2 2) : SpinGaugeMonoid 2 2 := (quaternionExpJ (-α / 2), quaternionExpJ (α / 2), h)
def imaginaryUnitGauge : GaugeAmbientAlgebra 2 2 := (![imaginaryUnits 1, imaginaryUnits 1], 1)
def negationLift : SpinGaugeMonoid 2 2 := (imaginaryUnits 1, -imaginaryUnits 1, imaginaryUnitGauge)
def reflectionLift : SpinGaugeMonoid 2 2 := (-imaginaryUnits 0, imaginaryUnits 0, (![-imaginaryUnits 0, -imaginaryUnits 0], 1))
def basePointSpinor : MatterSpace := firstRepBasePoint 1
def diagonalBasisSum : GaugeAlgebra := InfinitesimalGaugeAlgebra.basisVector (.inl (0, 0)) + InfinitesimalGaugeAlgebra.basisVector (.inl (1, 0))
def torusVector (y : Fin 4 → ℝ) : GaugeAlgebra := y 0 • InfinitesimalGaugeAlgebra.basisVector (.inl (0, 1)) + y 1 • InfinitesimalGaugeAlgebra.basisVector (.inl (1, 1)) +
  y 2 • InfinitesimalGaugeAlgebra.basisVector (.inr 0) + y 3 • InfinitesimalGaugeAlgebra.basisVector (.inr 1)
def torusExp (y : Fin 4 → ℝ) (θ : ℝ) : GaugeAmbientAlgebra 2 2 :=
  (![quaternionExpJ (θ * y 0), quaternionExpJ (θ * y 1)], ![Complex.exp (θ * y 2 * Complex.I), Complex.exp (θ * y 3 * Complex.I)])

abbrev BoundedPolynomialMap : Type := (d : Fin 6) → ContinuousMultilinearMap ℝ (fun _ : Fin d => MatterSpace) EquationSpace
def BoundedPolynomialMap.eval (e : BoundedPolynomialMap) (v : MatterSpace) : EquationSpace := ∑ d, e d fun _ => v
def BoundedPolynomialMap.conjugate (k : SpinGaugeMonoid 2 2) (e : BoundedPolynomialMap) : BoundedPolynomialMap := fun d =>
  (equationSymmetryAction k).compContinuousMultilinearMap ((e d).compContinuousLinearMap fun _ => bifundamentalDoubletFirstRep.positiveAction (star k))
def BoundedPolynomialMap.IsEquivariant (e : BoundedPolynomialMap) : Prop := ∀ g ∈ unitary (GaugeAmbientAlgebra 2 2), e.conjugate (1, 1, g) = e
structure AdmissiblePerturbation (R₁ R₂ α : ℝ) (e : ℂ → BoundedPolynomialMap) : Prop where
  contDiff : ContDiff ℝ ∞ e
  eq_zero_of_norm_le_or_ge : ∀ z, ‖z‖ ≤ R₁ ∨ R₂ ≤ ‖z‖ → e z = 0
  isEquivariant : ∀ z, (e z).IsEquivariant
  eq_conj_rotation : ∀ z, e z = (e (Complex.exp (α * Complex.I) * z)).conjugate (rotationLift α 1)
def linearCombination {N : ℕ} (l : RealCoordinateSpace N) (e : Fin N → ℂ → BoundedPolynomialMap) (z : ℂ) : BoundedPolynomialMap := ∑ j, l j • e j z
def perturbedEquations (t : GaugeFactor 2 2 → ℝ) (m : WarpedMetric) (e : ℂ → BoundedPolynomialMap) (c : ℂ → FieldSpace) (z : ℂ) : EquationSpace :=
  fieldEquations t m c z - (e z).eval (c z).snd
def perturbedLinearization (t : GaugeFactor 2 2 → ℝ) (m : WarpedMetric) (e : ℂ → BoundedPolynomialMap) (c v : ℂ → FieldSpace) (z : ℂ) : EquationSpace :=
  linearizedEquations t m c v z - fderiv ℝ (e z).eval (c z).snd (v z).snd

def radialCutoff (z : ℂ) : ℝ := Real.smoothTransition (2 - 2 * ‖z‖)
def coneExponent (τ : ℝ) : ℝ := (2 + τ) / 3
def warpedMetric (τ : ℝ) : WarpedMetric where
  logConformalFactor z := (coneExponent τ - 1) * radialCutoff z * Real.log ‖z‖
  firstFiberWarp z := 1 + (1 - (1 - τ) * radialCutoff z) * (Real.cosh z.re - 1)
  secondFiberWarp z := 1 + (1 - (1 - τ) * radialCutoff z) * (Real.cosh z.im - 1)
def coshWeight (z : ℂ) : ℝ := Real.cosh z.re * Real.cosh z.im
def hyperbolicProductSeed (z : ℂ) : FieldSpace := WithLp.toLp 2
  (WithLp.toLp 2 ![0, (Real.tanh z.re / 2) • diagonalBasisSum, 0, (Real.tanh z.im / 2) • diagonalBasisSum], basePointSpinor)
def referenceConfiguration (τ : ℝ) (y : Fin 4 → ℝ) (z : ℂ) : FieldSpace :=
  (1 - radialCutoff z) • hyperbolicProductSeed z + WithLp.toLp 2 (WithLp.toLp 2
    ![(Real.exp (-(warpedMetric τ).logConformalFactor z) * radialCutoff z * z.im / ‖z‖ ^ 2) • torusVector y, 0,
      (-(Real.exp (-(warpedMetric τ).logConformalFactor z) * radialCutoff z * z.re / ‖z‖ ^ 2)) • torusVector y, 0], 0)
def puncturedPlane : Set ℂ := {0}ᶜ
abbrev iteratedFDerivNorm {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (j : ℕ) (f : ℂ → A) (z : ℂ) : ℝ :=
  ‖iteratedFDeriv ℝ j f z‖
def ScaledDerivBoundNearOrigin {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (a : ℝ) (j : ℕ) (C : ℝ) (f : ℂ → A) : Prop :=
  ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 → ‖z‖ ^ j * iteratedFDerivNorm j f z ≤ C * ‖z‖ ^ a
def WeightedL2BoundAwayFromOrigin {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (d : ℝ) (j : ℕ) (C : ℝ) (f : ℂ → A) : Prop :=
  IntegrableOn (fun z => coshWeight z * Real.exp (d * ‖z‖) * iteratedFDerivNorm j f z ^ 2) {z | 1 / 2 ≤ ‖z‖} ∧
    ∫ z in {z : ℂ | 1 / 2 ≤ ‖z‖}, coshWeight z * Real.exp (d * ‖z‖) * iteratedFDerivNorm j f z ^ 2 ≤ C
structure WeightedBounds (τ d : ℝ) (j : ℕ) (C : ℝ) (v : ℂ → FieldSpace) : Prop where
  base_bound_near_origin : ScaledDerivBoundNearOrigin (1 / 10 + d - coneExponent τ) j C fun z => ((v z).fst 0, (v z).fst 2)
  fibre_bound_near_origin : ScaledDerivBoundNearOrigin (-(1 / 10) + d) j C fun z => ((v z).fst 1, (v z).fst 3)
  spinor_bound_near_origin : ScaledDerivBoundNearOrigin (d - coneExponent τ / 2) j C fun z => (v z).snd
  bound_away_from_origin : WeightedL2BoundAwayFromOrigin d j C v
structure WeightedVariation (τ : ℝ) (v : ℂ → FieldSpace) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ v puncturedPlane
  eq_act_apply_neg : ∀ z ∈ puncturedPlane, v z = fieldSymmetryAction negationLift (v (-z))
  exists_weightedBounds : ∀ j, ∃ C, WeightedBounds τ 0 j C v
def WeightedConfiguration (τ : ℝ) (y : Fin 4 → ℝ) (c : ℂ → FieldSpace) : Prop := WeightedVariation τ (c - referenceConfiguration τ y)
structure WeightedSolution (t₀ t' τ : ℝ) (y : Fin 4 → ℝ) (e : ℂ → BoundedPolynomialMap) (c : ℂ → FieldSpace) : Prop where
  weightedConfiguration : WeightedConfiguration τ y c
  perturbedEquations_eq_zero : ∀ z ∈ puncturedPlane, perturbedEquations (doubletCouplings t₀ t') (warpedMetric τ) e c z = 0
def scaledCovariantDeriv (y : Fin 4 → ℝ) (f : ℂ → GaugeAmbientAlgebra 2 2) (z : ℂ) : GaugeAmbientAlgebra 2 2 × GaugeAmbientAlgebra 2 2 :=
  let Y := InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y)
  (‖z‖ • fderiv ℝ f z 1 + (z.im / ‖z‖) • (Y * f z - f z * Y),
    ‖z‖ • fderiv ℝ f z Complex.I - (z.re / ‖z‖) • (Y * f z - f z * Y))
structure WeightedAlgebraMap (y : Fin 4 → ℝ) (l : GaugeAmbientAlgebra 2 2) (f : ℂ → GaugeAmbientAlgebra 2 2) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ f puncturedPlane
  mul_eq_mul_apply_neg : ∀ z ∈ puncturedPlane, f z * imaginaryUnitGauge = imaginaryUnitGauge * f (-z)
  exists_bound_near_origin : ∀ j, ∃ C, ScaledDerivBoundNearOrigin (1 / 10) j C (scaledCovariantDeriv y f) ∧ ScaledDerivBoundNearOrigin 0 j C f
  exists_bound_away_from_origin : ∀ j, ∃ C, WeightedL2BoundAwayFromOrigin 0 j C fun z => f z - l
def WeightedGauge (y : Fin 4 → ℝ) (g : ℂ → GaugeAmbientAlgebra 2 2) : Prop := WeightedAlgebraMap y 1 g ∧ ∀ z ∈ puncturedPlane, g z ∈ unitary (GaugeAmbientAlgebra 2 2)
def WeightedInfinitesimalGauge (y : Fin 4 → ℝ) (ξ : ℂ → GaugeAlgebra) : Prop := WeightedAlgebraMap y 0 fun z => InfinitesimalGaugeAlgebra.toGaugeAlgebra (ξ z)
def HasTrivialWeightedKernel (t₀ t' τ : ℝ) (e : ℂ → BoundedPolynomialMap) (c : ℂ → FieldSpace) : Prop := ∀ v, WeightedVariation τ v →
  (∀ z ∈ puncturedPlane, perturbedLinearization (doubletCouplings t₀ t') (warpedMetric τ) e c v z = 0 ∧ gaugeFixingCondition (doubletCouplings t₀ t') (warpedMetric τ) c v z = 0) → ∀ z ∈ puncturedPlane, v z = 0
structure AdmissibleExponentsAt (τ : ℝ) (y : Fin 4 → ℝ) : Prop where
  mem_unitInterval : τ ∈ Set.Icc (0 : ℝ) 1
  spinor_exponents_separated : ∀ (n : ℤ) (s : ℝ), IsSign s → coneExponent τ / 2 ≤ |1 / 2 - (y 0 + s * y 2) + 2 * n| ∧
    coneExponent τ / 2 ≤ |1 / 2 - (y 0 + s * y 3) + 2 * n| ∧ coneExponent τ / 2 ≤ |1 / 2 - (-y 0 + 2 * y 1 + s * y 2) + 2 * n| ∧
    coneExponent τ / 2 ≤ |1 / 2 - (-y 0 - 2 * y 1 + s * y 2) + 2 * n|
  root_exponents_separated : ∀ i : Fin 4, i = 0 ∨ i = 1 → ∀ n : ℤ, 2 * y i = 2 * n + 1 ∨ 1 / 2 ≤ |2 * y i - (2 * n + 1)|
structure ParameterPath where
  tauLimit : ℝ
  exponentsStart : Fin 4 → ℝ
  exponentsEnd : Fin 4 → ℝ
namespace ParameterPath
variable (p : ParameterPath)
def tauAt (s : ℝ) : ℝ := p.tauLimit * Real.smoothTransition s
def exponentsAt (s : ℝ) : Fin 4 → ℝ := p.exponentsStart + Real.smoothTransition s • (p.exponentsEnd - p.exponentsStart)
structure IsAdmissible : Prop where
  admissibleAt : ∀ s, AdmissibleExponentsAt (p.tauAt s) (p.exponentsAt s)
  end_eq_start_of_odd : ∀ i : Fin 4, i = 0 ∨ i = 1 → ∀ (s : ℝ) (n : ℤ), 2 * p.exponentsAt s i = 2 * n + 1 → p.exponentsEnd i = p.exponentsStart i
end ParameterPath

def threeHalvesPow (u : ℂ) : ℂ := u ^ (3 / 2 : ℂ)
open Classical in
def branchedCoverMetric : WarpedMetric where
  logConformalFactor u := Real.log (3 / 2) + if u = 0 then 0 else (1 - radialCutoff (threeHalvesPow u)) * Real.log ‖u‖ / 2
  firstFiberWarp u := (warpedMetric 0).firstFiberWarp (threeHalvesPow u)
  secondFiberWarp u := (warpedMetric 0).secondFiberWarp (threeHalvesPow u)
def cubeRootOfUnity : ℂ := Complex.exp ((2 * Real.pi / 3 : ℝ) * Complex.I)
def IsThreefoldEquivariant (h : GaugeAmbientAlgebra 2 2) (c : ℂ → FieldSpace) : Prop := ∀ u, c u = fieldSymmetryAction (rotationLift (2 * Real.pi / 3) h) (c (cubeRootOfUnity * u))
structure IsEquivariantFiniteDefectSolution (t₀ t' R₁ : ℝ) (e : ℂ → BoundedPolynomialMap) (h : GaugeAmbientAlgebra 2 2) (c : ℂ → FieldSpace) : Prop where
  unitary_mem : h ∈ unitary (GaugeAmbientAlgebra 2 2)
  contDiff : ContDiff ℝ ∞ c
  isThreefoldEquivariant : IsThreefoldEquivariant h c
  eqn_eq_zero : ∀ u, perturbedEquations (doubletCouplings t₀ t') branchedCoverMetric e c u = 0
  norm_snd_le_two : ∀ u, R₁ ≤ ‖u‖ → ‖(c u).snd‖ ≤ 2
  integrable_defect : Integrable fun u => planarDefectDensity t₀ t' branchedCoverMetric c u * branchedCoverMetric.volumeDensity u
def HasWindingClass (w R δ : ℝ) (Φ : ℂ → MatterSpace) : Prop := ∃ g : ℝ → GaugeAmbientAlgebra 2 2, Continuous g ∧ (∀ θ, g θ ∈ unitary (GaugeAmbientAlgebra 2 2)) ∧
  (∀ θ ∈ Set.Icc 0 (2 * Real.pi), ‖Φ (R * Complex.exp (θ * Complex.I)) -
    bifundamentalDoubletFirstRep.quaternionMul (quaternionExpJ (-θ / 4)) (bifundamentalDoubletFirstRep.groupAction (g θ) basePointSpinor)‖ < δ) ∧
  ‖(g (2 * Real.pi)).1 1 * imaginaryUnits 1 - w • (g 0).1 1‖ < 1
def HasTrivialEquivariantKernel (t₀ t' : ℝ) (e : ℂ → BoundedPolynomialMap) (h : GaugeAmbientAlgebra 2 2) (c : ℂ → FieldSpace) : Prop := ∀ v, ContDiff ℝ ∞ v → IsThreefoldEquivariant h v →
  Integrable (fun u => ‖v u‖ ^ 2 * branchedCoverMetric.volumeDensity u) →
  (∀ u, perturbedLinearization (doubletCouplings t₀ t') branchedCoverMetric e c v u = 0 ∧ gaugeFixingCondition (doubletCouplings t₀ t') branchedCoverMetric c v u = 0) → v = 0
def GaugeEquivalent (c c' : ℂ → FieldSpace) : Prop := ∃ g, IsSmoothUnitaryGauge Set.univ g ∧ c' = planarGaugeAction branchedCoverMetric g c

end PlanarFieldEquations
end MonopoleEquations
