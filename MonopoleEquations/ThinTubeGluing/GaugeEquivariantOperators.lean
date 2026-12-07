import MonopoleEquations.ThinTubeGluing.DeformationOperatorProperties
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Set
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
def OperatorsGaugeEquivariant : Prop := ∀ (e : Frame) (U : Set RealFourSpace) (N : RealFourSpace → MatterSpace → EquationSpace) (c v : RealFourSpace → FieldSpace) (ξ : RealFourSpace → GaugeAlgebra) (g : RealFourSpace → GaugeAmbientAlgebra 2 2),
  e.IsSmoothOn U → ContDiffOn ℝ ∞ (fun p : RealFourSpace × MatterSpace => N p.1 p.2) (U ×ˢ univ) →
  (∀ x ∈ U, ∀ g ∈ unitary (GaugeAmbientAlgebra 2 2), ∀ v, N x (bifundamentalDoubletFirstRep.groupAction g v) = equationSymmetryAction (1, 1, g) (N x v)) →
  ContDiffOn ℝ ∞ c U → ContDiffOn ℝ ∞ v U → ContDiffOn ℝ ∞ ξ U → IsSmoothUnitaryOn g U → ∀ x ∈ U,
  infinitesimalGaugeAction e (fieldGaugeTransform e g c) (fun y => InfinitesimalGaugeAlgebra.adjointAction (g y) (ξ y)) x = fieldSymmetryAction (1, 1, g x) (infinitesimalGaugeAction e c ξ x) ∧
  balancedGaugeCondition e (fieldGaugeTransform e g c) (fun y => fieldSymmetryAction (1, 1, g y) (v y)) x = InfinitesimalGaugeAlgebra.adjointAction (g x) (balancedGaugeCondition e c v x) ∧
  periodicLinearizedEquations e N (fieldGaugeTransform e g c) (fun y => fieldSymmetryAction (1, 1, g y) (v y)) x = equationSymmetryAction (1, 1, g x) (periodicLinearizedEquations e N c v x) ∧
  periodicFieldEquations e (fieldGaugeTransform e g c) x = equationSymmetryAction (1, 1, g x) (periodicFieldEquations e c x)
end MonopoleEquations
