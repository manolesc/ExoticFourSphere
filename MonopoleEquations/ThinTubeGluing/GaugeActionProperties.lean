import MonopoleEquations.ThinTubeGluing.GaugeEquivariantOperators
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Set
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions

abbrev DeckPeriodicTubeSolutions.IsSmoothRightHandSideOn (N : RealFourSpace → MatterSpace → EquationSpace) (U : Set RealFourSpace) : Prop := ContDiffOn ℝ ∞ (fun q : RealFourSpace × MatterSpace => N q.1 q.2) (U ×ˢ univ)

def InfinitesimalGaugeActionProperties : Prop := ∀ (e : Frame) (U : Set RealFourSpace) (N : RealFourSpace → MatterSpace → EquationSpace) (c : RealFourSpace → FieldSpace),
  Frame.IsSmoothOn e U → IsSmoothRightHandSideOn N U → ContDiffOn ℝ ∞ c U →
  (∀ x ∈ U, ∀ g ∈ unitary (GaugeAmbientAlgebra 2 2), ∀ v, N x (bifundamentalDoubletFirstRep.groupAction g v) = equationSymmetryAction (1, 1, g) (N x v)) →
  (∀ ξ, ContDiffOn ℝ ∞ ξ U → ContDiffOn ℝ ∞ (infinitesimalGaugeAction e c ξ) U ∧
    (SolvesOn e N U c → ∀ x ∈ U, periodicLinearizedEquations e N c (infinitesimalGaugeAction e c ξ) x = 0))

def GaugeTransformProperties : Prop := ∀ (e : Frame) (U : Set RealFourSpace) (N : RealFourSpace → MatterSpace → EquationSpace) (c : RealFourSpace → FieldSpace),
  Frame.IsSmoothOn e U → IsSmoothRightHandSideOn N U → ContDiffOn ℝ ∞ c U →
  (∀ x ∈ U, ∀ g ∈ unitary (GaugeAmbientAlgebra 2 2), ∀ v, N x (bifundamentalDoubletFirstRep.groupAction g v) = equationSymmetryAction (1, 1, g) (N x v)) →
  (∀ g, IsSmoothUnitaryOn g U → ContDiffOn ℝ ∞ (fieldGaugeTransform e g c) U ∧ (SolvesOn e N U c → SolvesOn e N U (fieldGaugeTransform e g c)) ∧
    (∀ x ∈ U, frameDefectDensity e (fieldGaugeTransform e g c) x = frameDefectDensity e c x ∧ ‖antiSelfDualFieldStrength e (potentialPart (fieldGaugeTransform e g c)) x‖ = ‖antiSelfDualFieldStrength e (potentialPart c) x‖ ∧
      ∀ c' : RealFourSpace → FieldSpace, fieldGaugeTransform e g c' x - fieldGaugeTransform e g c x = fieldSymmetryAction (1, 1, g x) (c' x - c x)) ∧
    (∀ g', IsSmoothUnitaryOn g' U → EqOn (fieldGaugeTransform e g' (fieldGaugeTransform e g c)) (fieldGaugeTransform e (fun x => g' x * g x) c) U) ∧
    (∀ γ ∈ ineffectiveKernel, EqOn (fieldGaugeTransform e (fun x => γ * g x) c) (fieldGaugeTransform e g c) U ∧ EqOn (fieldGaugeTransform e (fun _ => γ) c) c U) ∧
    ∀ v, ContDiffOn ℝ ∞ v U → ∀ x ∈ U,
      ‖deformationOperator e N (fieldGaugeTransform e g c) (fun y => fieldSymmetryAction (1, 1, g y) (v y)) x‖ = ‖deformationOperator e N c v x‖)

def EquationExpansionProperties : Prop := ∀ (e : Frame) (U : Set RealFourSpace) (N : RealFourSpace → MatterSpace → EquationSpace) (c : RealFourSpace → FieldSpace),
  Frame.IsSmoothOn e U → IsSmoothRightHandSideOn N U → ContDiffOn ℝ ∞ c U →
  (∀ x ∈ U, ∀ g ∈ unitary (GaugeAmbientAlgebra 2 2), ∀ v, N x (bifundamentalDoubletFirstRep.groupAction g v) = equationSymmetryAction (1, 1, g) (N x v)) →
  (ContDiffOn ℝ ∞ (periodicFieldEquations e c) U ∧ ContDiffOn ℝ ∞ (frameDefectDensity e c) U ∧
  ∀ v, ContDiffOn ℝ ∞ v U → ∀ x ∈ U,
      ‖deformationOperator e N c v x‖ ^ 2 = ‖balancedGaugeCondition e c v x‖ ^ 2 + ‖periodicLinearizedEquations e N c v x‖ ^ 2 ∧
      periodicFieldEquations e (c + v) x = periodicFieldEquations e c x + periodicLinearizedEquations e 0 c v x + bifundamentalDoubletFirstRep.equationQuadraticPart firstRepCouplings (v x) (v x) ∧
      periodicLinearizedEquations e N c v x = periodicLinearizedEquations e 0 c v x - fderiv ℝ (N x) (c x).snd (v x).snd)

def DeckEquivariantJetBound : Prop := ∀ (L : DeckLattice) (ρ : ℝ) (e : Frame) (N : RealFourSpace → MatterSpace → EquationSpace), IsTubeBackground L ρ e N →
  ∀ h ∈ unitary (GaugeAmbientAlgebra 2 2), ∀ c : RealFourSpace → FieldSpace, ContDiffOn ℝ ∞ c (tube ρ) → IsDeckEquivariantField L ρ h c →
  ∀ d t, ∀ x ∈ tube ρ, (LocalConfiguration.FieldJetBound bifundamentalDoubletFirstRep ⟨tube ρ, e, potentialPart c, spinorPart c⟩ d (L.screwMotion x) t ∨
      LocalConfiguration.FieldJetBound bifundamentalDoubletFirstRep ⟨tube ρ, e, potentialPart c, spinorPart c⟩ d (L.translation x) t) → LocalConfiguration.FieldJetBound bifundamentalDoubletFirstRep ⟨tube ρ, e, potentialPart c, spinorPart c⟩ d x (100 * t)

def DeckEquivariantGaugeProperties : Prop := ∀ (L : DeckLattice) (ρ : ℝ) (e : Frame) (N : RealFourSpace → MatterSpace → EquationSpace), IsTubeBackground L ρ e N →
  ∀ h ∈ unitary (GaugeAmbientAlgebra 2 2), ∀ c : RealFourSpace → FieldSpace, ContDiffOn ℝ ∞ c (tube ρ) → IsDeckEquivariantField L ρ h c →
  ∀ h' ∈ unitary (GaugeAmbientAlgebra 2 2), ∀ g, IsDeckGaugeIntertwiner L ρ h h' g → IsDeckEquivariantField L ρ h' (fieldGaugeTransform e g c) ∧
    IsDeckGaugeIntertwiner L ρ h' h (fun x => star (g x)) ∧
    ∀ h'' g', IsDeckGaugeIntertwiner L ρ h' h'' g' → IsDeckGaugeIntertwiner L ρ h h'' fun x => g' x * g x

end MonopoleEquations
