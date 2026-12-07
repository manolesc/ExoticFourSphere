import MonopoleEquations.APrioriEstimates.OrbitTubularNeighborhood
import MonopoleEquations.SectionSpacesAndFibreAlgebras.FibreAlgebraStructure
import MonopoleEquations.BubblingCompactness.PerturbedSolutionStatements
import MonopoleEquations.BubblingCompactness.LocalConfigurationEnergy
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Metric Set
noncomputable section
namespace MonopoleEquations

abbrev RankTwoGaugeAlgebra : Type := InfinitesimalGaugeAlgebra 2 2
def quarterComplexGradient (e : Frame) (f : RealFourSpace → ℝ) : RealFourSpace → RealFourSpace := e.scaledComplexGradient (1 / 4) f
def quarterTwistSelfDualCurvature (e : Frame) (f : RealFourSpace → ℝ) : RealFourSpace → SelfDualTensor ℝ := e.twistSelfDualCurvature (quarterComplexGradient e f)
def curvatureEquationRhs (n : RepresentationSpace → RankTwoGaugeAlgebra) (e : Frame) (f ρ lam : RealFourSpace → ℝ) (a : Fin 3) (z : RealFourSpace × RepresentationSpace) : RankTwoGaugeAlgebra :=
  (lam z.1 ^ 2 - 1) • bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings z.2 z.2 a + (ρ z.1 * (quarterTwistSelfDualCurvature e f z.1 a - lam z.1 ^ 2 * unitSelfDualI a)) • n z.2
def chiralEquationRhs (e : Frame) (f ρ : RealFourSpace → ℝ) (z : RealFourSpace × RepresentationSpace) : RepresentationSpace :=
  (1 / 4 : ℝ) • ∑ k, e.directionalDeriv k f z.1 • bifundamentalDoubletFirstRep.symbol k z.2 + ρ z.1 • ∑ i, bifundamentalDoubletFirstRep.symbol i (bifundamentalDoubletFirstRep.quaternionMul (e.connectionFormJKPart z.1 i) z.2)
def equationRhs (n : RepresentationSpace → RankTwoGaugeAlgebra) (e : Frame) (f ρ lam : RealFourSpace → ℝ) (x : RealFourSpace) (v : RepresentationSpace) : EquationFibre 2 2 RepresentationSpace :=
  WithLp.toLp 2 (WithLp.toLp 2 fun a => curvatureEquationRhs n e f ρ lam a (x, v), chiralEquationRhs e f ρ (x, v))
structure LocalConfiguration.IsPinnedSolution (D : LocalConfiguration 2 2 RepresentationSpace) (n : RepresentationSpace → RankTwoGaugeAlgebra) (f ρ lam : RealFourSpace → ℝ) : Prop where
  isSmooth : D.IsSmooth
  contDiffOn_f : ContDiffOn ℝ ∞ f D.domain
  contDiffOn_rho : ContDiffOn ℝ ∞ ρ D.domain
  contDiffOn_lam : ContDiffOn ℝ ∞ lam D.domain
  curvatureResidual_eq : ∀ a, ∀ x ∈ D.domain, D.curvatureResidual bifundamentalDoubletFirstRep firstRepCouplings a x = curvatureEquationRhs n D.frame f ρ lam a (x, D.spinor x)
  chiralOperator_eq : ∀ x ∈ D.domain, bifundamentalDoubletFirstRep.chiralOperator D.frame D.potential D.spinor x = chiralEquationRhs D.frame f ρ (x, D.spinor x)
def seedPotential (e : Frame) (f : RealFourSpace → ℝ) : GaugePotential 2 2 := fun x =>
  WithLp.toLp 2 fun i => (e.connectionFormICoeff x i + quarterComplexGradient e f x i) • diagonalImagUnit
def seedCovariantDeriv (e : Frame) (f : RealFourSpace → ℝ) (φ : RealFourSpace → RepresentationSpace) : RealFourSpace → CotangentTensor RepresentationSpace :=
  covariantDeriv e (bifundamentalDoubletFirstRep.twistedConnection e (seedPotential e f) (quarterComplexGradient e f)) φ
def twistedCovariantDeriv (e : Frame) (f : RealFourSpace → ℝ) (A : GaugePotential 2 2) (Ψ : RealFourSpace → RepresentationSpace) : RealFourSpace → CotangentTensor RepresentationSpace :=
  covariantDeriv e (bifundamentalDoubletFirstRep.twistedConnection e A (quarterComplexGradient e f)) Ψ
structure IsUnitaryGauge (e : Frame) (U : Set RealFourSpace) (f : RealFourSpace → ℝ) (a : GaugePotential 2 2) (φ : RealFourSpace → RepresentationSpace) : Prop where
  frame_isSmoothOn : e.IsSmoothOn U
  contDiffOn_f : ContDiffOn ℝ ∞ f U
  contDiffOn_potential : ContDiffOn ℝ ∞ a U
  contDiffOn_spinor : ContDiffOn ℝ ∞ φ U
  mem_normalSlice : ∀ x ∈ U, φ x ∈ normalSlice
structure IsUnitaryGaugeSolution (e : Frame) (U : Set RealFourSpace) (f lam : RealFourSpace → ℝ) (a : GaugePotential 2 2) (φ : RealFourSpace → RepresentationSpace) : Prop where
  isUnitaryGauge : IsUnitaryGauge e U f a φ
  one_le_lam : ∀ x ∈ U, 1 ≤ lam x
  principalSymbol_eq_zero : ∀ x ∈ U, principalSymbol bifundamentalDoubletFirstRep.symbol (twistedCovariantDeriv e f (fun y => seedPotential e f y + a y) (fun y => firstRepBasePointAtOne + φ y) x) = 0
  selfDualFieldStrength_eq : ∀ x ∈ U, ∀ b, selfDualFieldStrength e (fun y => seedPotential e f y + a y) x b = quarterTwistSelfDualCurvature e f x b • diagonalImagUnit +
    lam x ^ 2 • (bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings (firstRepBasePointAtOne + φ x) (firstRepBasePointAtOne + φ x) b - unitSelfDualI b • diagonalImagUnit)

def SeedAndUnitaryGaugeReduction : Prop := ∀ (e : Frame) (U : Set RealFourSpace) (f : RealFourSpace → ℝ), e.IsSmoothOn U → ContDiffOn ℝ ∞ f U →
  ContDiffOn ℝ ∞ (quarterComplexGradient e f) U ∧ ContDiffOn ℝ ∞ (quarterTwistSelfDualCurvature e f) U ∧ ContDiffOn ℝ ∞ e.connectionFormJKPart U ∧
  ContDiffOn ℝ ∞ (seedPotential e f) U ∧
  (∀ x ∈ U, (∀ b, selfDualFieldStrength e (seedPotential e f) x b = quarterTwistSelfDualCurvature e f x b • diagonalImagUnit ∧
      antiSelfDualFieldStrength e (seedPotential e f) x b = e.twistAntiSelfDualCurvature (quarterComplexGradient e f) x b • diagonalImagUnit) ∧ seedCovariantDeriv e f (fun _ => firstRepBasePointAtOne) x = 0 ∧
    (∀ b, bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings firstRepBasePointAtOne firstRepBasePointAtOne b = unitSelfDualI b • diagonalImagUnit) ∧
    ‖quarterComplexGradient e f x‖ = ‖covariantDeriv e (0 : Connection ℝ) f x‖ / 4) ∧
  (∀ a φ, IsUnitaryGauge e U f a φ → ∀ x ∈ U, (∀ i, seedCovariantDeriv e f φ x i ∈ normalSlice) ∧
    ∀ i, twistedCovariantDeriv e f (fun y => seedPotential e f y + a y) (fun y => firstRepBasePointAtOne + φ y) x i =
      seedCovariantDeriv e f φ x i + bifundamentalDoubletFirstRep.infinitesimalAction (a x i) (firstRepBasePointAtOne + φ x)) ∧
  (∀ (A : GaugePotential 2 2) (Ψ : RealFourSpace → RepresentationSpace) x, principalSymbol bifundamentalDoubletFirstRep.symbol (twistedCovariantDeriv e f A Ψ x) =
    bifundamentalDoubletFirstRep.chiralOperator e A Ψ x - chiralEquationRhs e f (fun _ => 1) (x, Ψ x)) ∧
  ∀ δ₀ n ρ lam a φ, OrbitTubularNeighborhood δ₀ n → IsUnitaryGauge e U f a φ → (∀ x ∈ U, ‖φ x‖ < δ₀ ∧ ρ x = 1 ∧ 1 ≤ lam x) →
    LocalConfiguration.IsPinnedSolution ⟨U, e, fun y => seedPotential e f y + a y, fun y => firstRepBasePointAtOne + φ y⟩ n f ρ lam → IsUnitaryGaugeSolution e U f lam a φ

def UnitaryGaugeNormComparison : Prop := ∃ δ₁ > 0, ∃ K > 0, ∀ (a : CotangentTensor RankTwoGaugeAlgebra) (φ : RepresentationSpace) (B B' : CotangentTensor RepresentationSpace), φ ∈ normalSlice → ‖φ‖ ≤ δ₁ →
  (∀ i, B i ∈ normalSlice) → (∀ i, B' i = B i + bifundamentalDoubletFirstRep.infinitesimalAction (a i) (firstRepBasePointAtOne + φ)) →
  ‖a‖ + ‖B‖ ≤ K * ‖B'‖ ∧ ‖B'‖ ≤ K * (‖a‖ + ‖B‖) ∧ (principalSymbol bifundamentalDoubletFirstRep.symbol B' = 0 → ‖a‖ ≤ K * ‖B‖)

def DivCovariantDerivCurvatureEstimate : Prop := ∃ K > 0, ∀ (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] (P : QuaternionicRepresentation r s V) (e : Frame) (U : Set RealFourSpace) (A : GaugePotential r s) (θ : RealFourSpace → RealFourSpace) (Ψ : RealFourSpace → V),
  P.IsQuaternionicUnitary → e.IsSmoothOn U → ContDiffOn ℝ ∞ A U → ContDiffOn ℝ ∞ θ U → ContDiffOn ℝ ∞ Ψ U →
  (∀ x ∈ U, covariantFirstOrderOperator e (P.twistedConnection e A θ) P.symbol Ψ x = 0) → ∀ x ∈ U,
  ‖divCovariantDeriv e (P.twistedConnection e A θ) Ψ x -
      ∑ a, P.quaternionMul (imaginaryUnits a) (P.infinitesimalAction (selfDualFieldStrength e A x a) (Ψ x) + e.twistSelfDualCurvature θ x a • P.quaternionMul (imaginaryUnits 0) (Ψ x))‖ ≤
    K * (‖θ x‖ + ‖e.connectionFormJKPart x‖) * ‖covariantDeriv e (P.twistedConnection e A θ) Ψ x‖

def NormSqDivCovariantDerivLowerBound : Prop := ∃ δ₁ > 0, ∃ m > 0, ∃ K > 0, ∀ e U f lam a φ, IsUnitaryGaugeSolution e U f lam a φ → ∀ x ∈ U,
  ‖φ x‖ ≤ δ₁ → m * ‖seedCovariantDeriv e f φ x‖ ^ 2 + (m * lam x ^ 2 -
      K * (‖quarterComplexGradient e f x‖ ^ 2 + ‖e.connectionFormJKPart x‖ ^ 2 + ‖quarterTwistSelfDualCurvature e f x‖)) * ‖φ x‖ ^ 2 ≤
    divCovariantDeriv e (0 : Connection ℝ) (fun y => ‖φ y‖ ^ 2) x

def symbolPairingCurrent (a : CotangentTensor RankTwoGaugeAlgebra) (φ : RepresentationSpace) : RealFourSpace :=
  WithLp.toLp 2 fun i => ⟪bifundamentalDoubletFirstRep.symbol i φ, ∑ j, bifundamentalDoubletFirstRep.symbol j (bifundamentalDoubletFirstRep.infinitesimalAction (a j) firstRepBasePointAtOne)⟫
def selfDualCurrentNonlinearPart (w : ℝ) (B' B : CotangentTensor RepresentationSpace) (φ : RepresentationSpace) : RealFourSpace :=
  w • ((bifundamentalDoubletFirstRep.selfDualCurrent 1 B' (firstRepBasePointAtOne + φ) + bifundamentalDoubletFirstRep.selfDualCurrent 2 B' (firstRepBasePointAtOne + φ)) - (bifundamentalDoubletFirstRep.selfDualCurrent 1 B firstRepBasePointAtOne + bifundamentalDoubletFirstRep.selfDualCurrent 2 B firstRepBasePointAtOne))
def polarizedMomentMapJKNorm (φ : RepresentationSpace) : ℝ := √(‖bifundamentalDoubletFirstRep.polarizedMomentMap 1 firstRepBasePointAtOne φ‖ ^ 2 + ‖bifundamentalDoubletFirstRep.polarizedMomentMap 2 firstRepBasePointAtOne φ‖ ^ 2)

def DivergenceCurrentCoercivity : Prop := ∃ δ₁ > 0, ∃ m > 0, ∃ K > 0, ∀ e U f lam a φ, IsUnitaryGaugeSolution e U f lam a φ →
  ContDiffOn ℝ ∞ (fun y => symbolPairingCurrent (a y) (φ y)) U ∧ ∀ x ∈ U, ‖φ x‖ ≤ δ₁ →
  ‖symbolPairingCurrent (a x) (φ x)‖ ≤ K * ‖a x‖ * ‖φ x‖ ∧ polarizedMomentMapJKNorm (φ x) ≤ K * ‖φ x‖ ∧
  m * (‖a x‖ ^ 2 + lam x ^ 2 * ‖φ x‖ ^ 2) ≤ -divergence e (0 : Connection ℝ) (fun y => symbolPairingCurrent (a y) (φ y)) x +
    K * ‖a x‖ * (‖quarterComplexGradient e f x‖ * polarizedMomentMapJKNorm (φ x) + ‖e.connectionFormJKPart x‖ * ‖φ x‖)

def SelfDualCurrentDivergenceBound : Prop := ∃ δ₁ > 0, ∃ m > 0, ∃ K > 0, ∀ e U f lam a φ, IsUnitaryGaugeSolution e U f lam a φ →
  let J : RealFourSpace → RealFourSpace := fun y => selfDualCurrentNonlinearPart (Real.exp (-(f y) / 2))
    (twistedCovariantDeriv e f (fun z => seedPotential e f z + a z) (fun z => firstRepBasePointAtOne + φ z) y) (seedCovariantDeriv e f φ y) (φ y)
  ContDiffOn ℝ ∞ J U ∧ ∀ x ∈ U, ‖φ x‖ ≤ δ₁ →
  ‖J x‖ ≤ K * Real.exp (-(f x) / 2) * (‖a x‖ + ‖seedCovariantDeriv e f φ x‖) * ‖φ x‖ ∧
  Real.exp (-(f x) / 2) * (m * lam x ^ 2 * polarizedMomentMapJKNorm (φ x) ^ 2) ≤ divergence e (0 : Connection ℝ) J x +
    K * Real.exp (-(f x) / 2) * (lam x ^ 2 * ‖φ x‖ ^ 4 + (|quarterTwistSelfDualCurvature e f x 1| + |quarterTwistSelfDualCurvature e f x 2|) * ‖φ x‖ ^ 2 +
      ‖e.connectionFormJKPart x‖ * (‖a x‖ + ‖seedCovariantDeriv e f φ x‖ * ‖φ x‖))

def SmallAntiSelfDualEnergyRegularity : Prop := ForallRepresentation fun r s V _ _ P τ => ∃ ε₀ > 0, ∀ K₃ ρ₀ : ℝ, 0 < ρ₀ → ∃ r₀ > 0, r₀ ≤ ρ₀ ∧
  ∀ (k : ℕ) (K : ℝ), ∃ t : ℝ, ∀ (D : LocalConfiguration r s V) NF ND (x : RealFourSpace), D.domain = ball x ρ₀ →
  D.IsPerturbedSolution P τ NF ND 8 K₃ → D.IsPerturbedSolution P τ NF ND (k + 3) K → K₃ ≤ K → (∀ y ∈ D.domain, 2 * ‖D.spinor y‖ ≤ K₃) →
  (∀ ρ < ρ₀, (∫ y in ball x ρ, ‖antiSelfDualFieldStrength D.frame D.potential y‖ ^ 2 * D.frame.volumeDensity y) ≤ ε₀) → ∀ y ∈ ball x r₀, D.FieldJetBound P k y t

def AntiSelfDualEnergySmallNearSeed : Prop := ∀ ε > 0, ∃ δ₁ > 0, ∀ K ρ₀ : ℝ, 0 < ρ₀ → ∃ r > 0, r ≤ ρ₀ ∧
  ∀ e f lam a φ (x : RealFourSpace), IsUnitaryGaugeSolution e (ball x ρ₀) f lam a φ → FrameBoundedOn e (ball x ρ₀) 4 K →
  IteratedFDerivBoundedOn f (ball x ρ₀) 4 K → (∀ y ∈ ball x ρ₀, lam y ≤ K ∧ ‖φ y‖ ≤ δ₁) →
  (∫ y in ball x r, ‖antiSelfDualFieldStrength e (fun z => seedPotential e f z + a z) y‖ ^ 2 * e.volumeDensity y) ≤ ε

def normCutoff {V : Type} [NormedAddCommGroup V] (K₀ : ℝ) (v : V) : ℝ := Real.smoothTransition (K₀ ^ 2 + 1 - ‖v‖ ^ 2)
def CutoffPerturbedSolutionBounds : Prop := ∀ δ₀ n, OrbitTubularNeighborhood δ₀ n → ∀ (K₀ : ℝ) (d : ℕ) (K : ℝ), ∃ K', K ≤ K' ∧ 2 * K₀ ≤ K' ∧
  ∀ K'', K' ≤ K'' → ∀ (D : LocalConfiguration 2 2 RepresentationSpace) f ρ lam,
  D.IsPinnedSolution n f ρ lam → FrameBoundedOn D.frame D.domain (d + 2) K → IteratedFDerivBoundedOn f D.domain (d + 2) K → IteratedFDerivBoundedOn ρ D.domain d K →
  IteratedFDerivBoundedOn lam D.domain d K → (∀ x ∈ D.domain, ‖D.spinor x‖ ≤ K₀) →
  D.IsPerturbedSolution bifundamentalDoubletFirstRep firstRepCouplings (fun a z => normCutoff K₀ z.2 • curvatureEquationRhs n D.frame f ρ lam a z)
    (fun z => normCutoff K₀ z.2 • chiralEquationRhs D.frame f ρ z) d K''

def LocalConfiguration.IsLocallyGaugeEquivalent (D : LocalConfiguration 2 2 RepresentationSpace) (A' : GaugePotential 2 2) (Ψ' : RealFourSpace → RepresentationSpace) : Prop := ∀ y ∈ D.domain, ∃ r > 0, ∃ g : RealFourSpace → GaugeAmbientAlgebra 2 2,
  ball y r ⊆ D.domain ∧ IsSmoothUnitaryOn g (ball y r) ∧
    ∀ z ∈ ball y r, (D.applyGaugeTransform bifundamentalDoubletFirstRep g).potential z = A' z ∧ (D.applyGaugeTransform bifundamentalDoubletFirstRep g).spinor z = Ψ' z
def LocalUnitaryGaugeExistsUnique : Prop := ∀ δ₀ n, OrbitTubularNeighborhood δ₀ n → ∀ (D : LocalConfiguration 2 2 RepresentationSpace) (f : RealFourSpace → ℝ), D.IsSmooth → ContDiffOn ℝ ∞ f D.domain →
  ((∀ y ∈ D.domain, distSeedOrbit (D.spinor y) < δ₀) → ∃ (a : GaugePotential 2 2) (φ : RealFourSpace → RepresentationSpace), IsUnitaryGauge D.frame D.domain f a φ ∧ (∀ y ∈ D.domain, ‖φ y‖ < δ₀) ∧
    D.IsLocallyGaugeEquivalent (fun y => seedPotential D.frame f y + a y) fun y => firstRepBasePointAtOne + φ y) ∧
  (∀ a φ a' φ', IsUnitaryGauge D.frame D.domain f a φ → IsUnitaryGauge D.frame D.domain f a' φ' → (∀ y ∈ D.domain, ‖φ y‖ < δ₀ ∧ ‖φ' y‖ < δ₀) →
    D.IsLocallyGaugeEquivalent (fun y => seedPotential D.frame f y + a y) (fun y => firstRepBasePointAtOne + φ y) →
    D.IsLocallyGaugeEquivalent (fun y => seedPotential D.frame f y + a' y) (fun y => firstRepBasePointAtOne + φ' y) → ∀ y ∈ D.domain, a y = a' y ∧ φ y = φ' y) ∧
  ∀ (A' : GaugePotential 2 2) (Ψ' : RealFourSpace → RepresentationSpace), D.IsLocallyGaugeEquivalent A' Ψ' → LocalConfiguration.IsSmooth ⟨D.domain, D.frame, A', Ψ'⟩ ∧
    (∀ ρ lam, D.IsPinnedSolution n f ρ lam → LocalConfiguration.IsPinnedSolution ⟨D.domain, D.frame, A', Ψ'⟩ n f ρ lam) ∧
    ∀ y ∈ D.domain, distSeedOrbit (Ψ' y) = distSeedOrbit (D.spinor y) ∧ ‖Ψ' y‖ = ‖D.spinor y‖ ∧ doubletFirstDefect 1 3 (Ψ' y) = doubletFirstDefect 1 3 (D.spinor y) ∧
      ‖twistedCovariantDeriv D.frame f A' Ψ' y‖ = ‖twistedCovariantDeriv D.frame f D.potential D.spinor y‖ ∧ ‖antiSelfDualFieldStrength D.frame A' y‖ = ‖antiSelfDualFieldStrength D.frame D.potential y‖ ∧
      ‖selfDualFieldStrength D.frame A' y‖ = ‖selfDualFieldStrength D.frame D.potential y‖ ∧ (∀ c, topologicalChargeDensity c (fieldStrength D.frame A' y) = topologicalChargeDensity c (fieldStrength D.frame D.potential y)) ∧
      ∀ d t, LocalConfiguration.FieldJetBound bifundamentalDoubletFirstRep ⟨D.domain, D.frame, A', Ψ'⟩ d y t ↔ D.FieldJetBound bifundamentalDoubletFirstRep d y t

def NearSeedJetBounds : Prop := ∃ δ₁ > 0, ∀ δ₀ n, OrbitTubularNeighborhood δ₀ n → ∀ K₃ ρ₀ : ℝ, 0 < ρ₀ → ∃ r₀ > 0, r₀ ≤ ρ₀ ∧
  ∀ (k : ℕ) (K : ℝ), ∃ t : ℝ, ∀ (D : LocalConfiguration 2 2 RepresentationSpace) f lam (x : RealFourSpace), D.domain = ball x ρ₀ →
  D.IsPinnedSolution n f (fun _ => 1) lam → (∀ y ∈ D.domain, 1 ≤ lam y ∧ distSeedOrbit (D.spinor y) < δ₀ ∧ distSeedOrbit (D.spinor y) ≤ δ₁) →
  FrameBoundedOn D.frame D.domain 10 K₃ → IteratedFDerivBoundedOn f D.domain 10 K₃ → IteratedFDerivBoundedOn lam D.domain 10 K₃ →
  FrameBoundedOn D.frame D.domain (k + 10) K → IteratedFDerivBoundedOn f D.domain (k + 10) K → IteratedFDerivBoundedOn lam D.domain (k + 10) K →
  ∀ y ∈ ball x r₀, D.FieldJetBound bifundamentalDoubletFirstRep k y t

def defectDensity (e : Frame) (f : RealFourSpace → ℝ) (A : GaugePotential 2 2) (Ψ : RealFourSpace → RepresentationSpace) (x : RealFourSpace) : ℝ :=
  ‖twistedCovariantDeriv e f A Ψ x‖ ^ 2 + seedOrbitPolynomial (Ψ x) + ‖antiSelfDualFieldStrength e A x‖ ^ 2

def SmallDefectNearSeed : Prop := ∀ δ₀ n, OrbitTubularNeighborhood δ₀ n → ∀ K δ : ℝ, 0 < δ → ∃ η > 0, ∀ (D : LocalConfiguration 2 2 RepresentationSpace) f (σ : ℝ),
  0 ≤ σ → σ ≤ 1 → D.domain = ball 0 1 → D.IsPinnedSolution n f (fun _ => σ) (fun _ => 1) → FrameBoundedOn D.frame D.domain 12 K → IteratedFDerivBoundedOn f D.domain 12 K →
  (∀ y ∈ D.domain, ‖D.spinor y‖ ≤ K ∧ D.frame.IsApproxParallelComplexStructureAt f η y) →
  (∀ ρ < 1, (∫ y in ball 0 ρ, defectDensity D.frame f D.potential D.spinor y * D.frame.volumeDensity y) ≤ η) → distSeedOrbit (D.spinor 0) < δ

def NearSeedMeanValueInequality : Prop := ∃ δ₁ > 0, ∀ δ₀ n, OrbitTubularNeighborhood δ₀ n → ∀ K δ : ℝ, 0 < δ → δ ≤ δ₁ → δ ≤ δ₀ → ∃ η > 0,
  ∀ (D : LocalConfiguration 2 2 RepresentationSpace) f lam, D.domain = ball 0 1 → D.IsPinnedSolution n f (fun _ => 1) lam → FrameBoundedOn D.frame D.domain 12 K →
  IteratedFDerivBoundedOn f D.domain 12 K → (∀ y ∈ D.domain, 1 ≤ lam y ∧ distSeedOrbit (D.spinor y) < δ) →
  (∀ ρ < 1, (∫ y in ball 0 ρ, distSeedOrbit (D.spinor y) ^ 2 * D.frame.volumeDensity y) ≤ η) → distSeedOrbit (D.spinor 0) ≤ δ / 2

def SpinorNormBoundAtLocalMax : Prop := ∀ K : ℝ, ∃ K' : ℝ, ∀ δ₀ n, OrbitTubularNeighborhood δ₀ n → ∀ (D : LocalConfiguration 2 2 RepresentationSpace) f ρ, D.domain = ball 0 1 →
  FrameBoundedOn D.frame D.domain 12 K → IteratedFDerivBoundedOn f D.domain 12 K → IteratedFDerivBoundedOn ρ D.domain 12 K → D.IsSmooth → ∀ r > 0, r ≤ 1 →
  (D.restrict (ball 0 r)).IsPinnedSolution n f ρ (fun _ => 1) → IsLocalMax (fun y => ‖D.spinor y‖) 0 → ‖D.spinor 0‖ ≤ K'

end MonopoleEquations
