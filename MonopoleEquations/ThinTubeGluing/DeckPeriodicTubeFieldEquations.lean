import MonopoleEquations.ThinTubeGluing.AnalyticEstimateStatements
import MonopoleEquations.RadialAndCylinderGauges.BranchedExtensionAndTypes
import MonopoleEquations.APrioriEstimates.UnitaryGaugeSolution
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations
namespace DeckPeriodicTubeSolutions

def threeHalvesRadius (x : RealFourSpace) : ℝ := ‖threeHalvesPow (planeComplexCoord x)‖
def tube (ρ : ℝ) : Set RealFourSpace := {x | threeHalvesRadius x < ρ}
def box (a ρ : ℝ) : Set RealFourSpace := {x | |x 1| ≤ a ∧ |x 3| ≤ a ∧ threeHalvesRadius x ≤ ρ}
def annularBox (a ρ₁ ρ₂ : ℝ) : Set RealFourSpace := {x | |x 1| ≤ a ∧ |x 3| ≤ a ∧ ρ₁ ≤ threeHalvesRadius x ∧ threeHalvesRadius x ≤ ρ₂}
def ofCoords (u : ℂ) (δ μ : ℝ) : RealFourSpace := WithLp.toLp 2 ![u.re, δ, u.im, μ]
structure DeckLattice where
  screwShift : ℝ
  translationPeriod : ℝ
  screwShift_ne_zero : screwShift ≠ 0
  translationPeriod_pos : 0 < translationPeriod
namespace DeckLattice
variable (L : DeckLattice)
def deckTransform (a b : ℤ) (x : RealFourSpace) : RealFourSpace := ofCoords (cubeRootOfUnity ^ a * planeComplexCoord x) (x 1 + a * L.screwShift) (x 3 + b * L.translationPeriod)
def screwMotion : RealFourSpace → RealFourSpace := L.deckTransform 1 0
def translation : RealFourSpace → RealFourSpace := L.deckTransform 0 1
def area : ℝ := |L.screwShift| * L.translationPeriod
def mesh : ℝ := max |L.screwShift| L.translationPeriod
def fundamentalCell : Set RealFourSpace := {x | x 1 / L.screwShift ∈ Ico (0 : ℝ) 1 ∧ x 3 / L.translationPeriod ∈ Ico (0 : ℝ) 1}
def normalizedIntegral (ρ₁ ρ₂ : ℝ) (u : RealFourSpace → ℝ) : ℝ :=
  L.area⁻¹ * ∫ x in L.fundamentalCell ∩ {x | ρ₁ ≤ threeHalvesRadius x ∧ threeHalvesRadius x < ρ₂}, u x * branchedCoverMetric.volumeDensity (planeComplexCoord x)
end DeckLattice
def thirdTurnAngle : ℝ := 2 * Real.pi / 3
def ineffectiveKernel : Set (GaugeAmbientAlgebra 2 2) := {γ | γ ∈ unitary (GaugeAmbientAlgebra 2 2) ∧ bifundamentalDoubletFirstRep.groupAction γ = 1}
def cutoffArgForm (κ R : ℝ) (x : RealFourSpace) : RealFourSpace →L[ℝ] ℝ :=
  (κ * Real.smoothTransition (threeHalvesRadius x - R) / ‖planeComplexCoord x‖ ^ 2) • (x 0 • piLpProj ℝ 2 - x 2 • piLpProj ℝ 0)
def twistedOrthonormalFrame (κ R : ℝ) : Frame := fun x =>
  (ContinuousLinearMap.id ℝ RealFourSpace - (cutoffArgForm κ R x).smulRight (EuclideanSpace.single 1 1)) ∘L branchedCoverMetric.orthonormalFrame x

def potentialPart (c : RealFourSpace → FieldSpace) : GaugePotential 2 2 := fun x => (c x).fst
def spinorPart (c : RealFourSpace → FieldSpace) : RealFourSpace → MatterSpace := fun x => (c x).snd
def pullback (c : ℂ → FieldSpace) : RealFourSpace → FieldSpace := fun x => c (planeComplexCoord x)
def periodicFieldEquations (e : Frame) (c : RealFourSpace → FieldSpace) (x : RealFourSpace) : EquationSpace :=
  WithLp.toLp 2 (bifundamentalDoubletFirstRep.curvatureResidual firstRepCouplings e (potentialPart c) (spinorPart c) x, bifundamentalDoubletFirstRep.chiralOperator e (potentialPart c) (spinorPart c) x)
def SolvesOn (e : Frame) (N : RealFourSpace → MatterSpace → EquationSpace) (U : Set RealFourSpace) (c : RealFourSpace → FieldSpace) : Prop :=
  ContDiffOn ℝ ∞ c U ∧ ∀ x ∈ U, periodicFieldEquations e c x = N x (c x).snd
def periodicLinearizedEquations (e : Frame) (N : RealFourSpace → MatterSpace → EquationSpace) (c v : RealFourSpace → FieldSpace) (x : RealFourSpace) : EquationSpace :=
  let w := bifundamentalDoubletFirstRep.deformationOperator firstRepCouplings e (potentialPart c) (spinorPart c) v x
  WithLp.toLp 2 (w.fst.snd, w.snd) - fderiv ℝ (N x) (c x).snd (v x).snd
def balancedGaugeCondition (e : Frame) (c v : RealFourSpace → FieldSpace) (x : RealFourSpace) : GaugeAlgebra :=
  (codiffSelfDualOperator e (adjointConnection (potentialPart c)) (potentialPart v) x).fst - (2 : ℝ) • InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings (bifundamentalDoubletFirstRep.infinitesimalActionDual (c x).snd (v x).snd)
def deformationOperator (e : Frame) (N : RealFourSpace → MatterSpace → EquationSpace) (c v : RealFourSpace → FieldSpace) (x : RealFourSpace) : DeformationTarget :=
  WithLp.toLp 2 (WithLp.toLp 2 (balancedGaugeCondition e c v x, (periodicLinearizedEquations e N c v x).fst), (periodicLinearizedEquations e N c v x).snd)
def infinitesimalGaugeAction (e : Frame) (c : RealFourSpace → FieldSpace) (ξ : RealFourSpace → GaugeAlgebra) (x : RealFourSpace) : FieldSpace := bifundamentalDoubletFirstRep.infinitesimalGaugeAction e (potentialPart c) (spinorPart c) ξ x
def fieldGaugeTransform (e : Frame) (g : RealFourSpace → GaugeAmbientAlgebra 2 2) (c : RealFourSpace → FieldSpace) (x : RealFourSpace) : FieldSpace :=
  WithLp.toLp 2 (gaugeTransform e g (potentialPart c) x, bifundamentalDoubletFirstRep.groupAction (g x) (c x).snd)
def deformationSymbol (i : Fin 4) : FieldSpace →L[ℝ] DeformationTarget := orthogonalSumProd (codiffSelfDualSymbol GaugeAlgebra i ∘L orthogonalSumFst _ _) (bifundamentalDoubletFirstRep.symbol i ∘L orthogonalSumSnd _ _)
def frameDefectDensity (e : Frame) (c : RealFourSpace → FieldSpace) (x : RealFourSpace) : ℝ :=
  ‖covariantDeriv e (bifundamentalDoubletFirstRep.positiveSpinorConnection e (potentialPart c)) (spinorPart c) x‖ ^ 2 + ‖antiSelfDualFieldStrength e (potentialPart c) x‖ ^ 2 + doubletFirstDefect 1 3 (c x).snd +
    (‖(c x).snd‖ ^ 2 - 3) ^ 2
def mixedIntegralJetNormSq (K : Set RealFourSpace) (k : ℕ) (v : RealFourSpace → FieldSpace) : ℝ := integralJetNormSq K k (potentialPart v) + integralJetNormSq K (k + 1) (spinorPart v)

def IsDeckEquivariantField (L : DeckLattice) (ρ : ℝ) (h : GaugeAmbientAlgebra 2 2) (c : RealFourSpace → FieldSpace) : Prop :=
  ∀ x ∈ tube ρ, c x = fieldSymmetryAction (rotationLift thirdTurnAngle h) (c (L.screwMotion x)) ∧ c x = c (L.translation x)
def IsDeckEquivariantGaugeAlgebra (L : DeckLattice) (ρ : ℝ) (h : GaugeAmbientAlgebra 2 2) (ξ : RealFourSpace → GaugeAlgebra) : Prop :=
  ∀ x ∈ tube ρ, ξ x = InfinitesimalGaugeAlgebra.adjointAction h (ξ (L.screwMotion x)) ∧ ξ x = ξ (L.translation x)
structure IsDeckGaugeIntertwiner (L : DeckLattice) (ρ : ℝ) (h h' : GaugeAmbientAlgebra 2 2) (g : RealFourSpace → GaugeAmbientAlgebra 2 2) : Prop where
  isSmoothUnitaryOn : IsSmoothUnitaryOn g (tube ρ)
  exists_kernel_intertwining : ∃ γ ∈ ineffectiveKernel, ∃ γ' ∈ ineffectiveKernel, ∀ x ∈ tube ρ, g x * h = γ * h' * g (L.screwMotion x) ∧ g x = γ' * g (L.translation x)
def IsDeckInvariant (L : DeckLattice) (ρ : ℝ) (u : RealFourSpace → ℝ) : Prop := ∀ x ∈ tube ρ, u (L.screwMotion x) = u x ∧ u (L.translation x) = u x
structure IsTubeBackground (L : DeckLattice) (ρ : ℝ) (e : Frame) (N : RealFourSpace → MatterSpace → EquationSpace) : Prop where
  isTransition_screw : IsTransition e (tube ρ) e (tube ρ) L.screwMotion fun _ => (rotationLift thirdTurnAngle 1 : SpinGaugeMonoid 2 2)
  isTransition_translation : IsTransition e (tube ρ) e (tube ρ) L.translation fun _ => (1 : SpinGaugeMonoid 2 2)
  volumeDensity_eq : ∀ x ∈ tube ρ, e.volumeDensity x = branchedCoverMetric.volumeDensity (planeComplexCoord x)
  norm_covariantDeriv_radius_le_one : ∀ x ∈ tube ρ, 1 < threeHalvesRadius x → ‖covariantDeriv e (0 : Connection ℝ) threeHalvesRadius x‖ ≤ 1
  contDiffOn_rhs : ContDiffOn ℝ ∞ (fun p : RealFourSpace × MatterSpace => N p.1 p.2) (tube ρ ×ˢ univ)
  map_groupAction : ∀ x ∈ tube ρ, ∀ g ∈ unitary (GaugeAmbientAlgebra 2 2), ∀ v, N x (bifundamentalDoubletFirstRep.groupAction g v) = equationSymmetryAction (1, 1, g) (N x v)
  map_screwLift : ∀ x ∈ tube ρ, ∀ v, N x (bifundamentalDoubletFirstRep.positiveAction (rotationLift thirdTurnAngle 1) v) = equationSymmetryAction (rotationLift thirdTurnAngle 1) (N (L.screwMotion x) v)
  eq_comp_translation : ∀ x ∈ tube ρ, ∀ v, N x v = N (L.translation x) v
structure IsCloseToModel (k : ℕ) (θ J : ℝ) (N₀ : RealFourSpace → MatterSpace → EquationSpace) (L : DeckLattice) (e : Frame) (N : RealFourSpace → MatterSpace → EquationSpace) : Prop where
  mesh_le : L.mesh ≤ θ
  norm_iteratedFDeriv_frame_sub_le : ∀ x ∈ box 4 J, ∀ j ≤ k, ‖iteratedFDeriv ℝ j (fun y => e y - branchedCoverMetric.orthonormalFrame y) x‖ ≤ θ
  norm_iteratedFDeriv_rhs_sub_le : ∀ x ∈ box 4 J, ∀ v : MatterSpace, ∀ j ≤ k,
    ‖iteratedFDeriv ℝ j (fun p : RealFourSpace × MatterSpace => N p.1 p.2 - N₀ p.1 p.2) (x, v)‖ ≤ θ
def JetNormLeOn {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (K : Set RealFourSpace) (k : ℕ) (θ : ℝ) (f : RealFourSpace → W) : Prop :=
  ∀ x ∈ K, ∀ j ≤ k, ‖iteratedFDeriv ℝ j f x‖ ≤ θ

def spinFrameChange (u : ℂ) : SpinGaugeMonoid 2 2 := rotationLift (Complex.arg u / 2) 1
def toZetaFrame (x : RealFourSpace) (v : MatterSpace) : MatterSpace := bifundamentalDoubletFirstRep.positiveAction (star (spinFrameChange (planeComplexCoord x))) v
def framedDistSeedOrbit (x : RealFourSpace) (v : MatterSpace) : ℝ := distSeedOrbit (toZetaFrame x v)
def rhsFromZetaFrame (N : ℂ → MatterSpace → EquationSpace) (x : RealFourSpace) (v : MatterSpace) : EquationSpace := equationSymmetryAction (spinFrameChange (planeComplexCoord x)) (N (threeHalvesPow (planeComplexCoord x)) (toZetaFrame x v))
structure AnnularEquivariantPerturbation (R₁ R₂ : ℝ) (N : ℂ → MatterSpace → EquationSpace) : Prop where
  contDiff : ContDiff ℝ ∞ fun p : ℂ × MatterSpace => N p.1 p.2
  eq_zero_of_outside_annulus : ∀ z v, ‖z‖ ≤ R₁ ∨ R₂ ≤ ‖z‖ ∨ 10 ≤ ‖v‖ → N z v = 0
  map_groupAction : ∀ z, ∀ g ∈ unitary (GaugeAmbientAlgebra 2 2), ∀ v, N z (bifundamentalDoubletFirstRep.groupAction g v) = equationSymmetryAction (1, 1, g) (N z v)
  map_negationLift : ∀ z v, N z (bifundamentalDoubletFirstRep.positiveAction negationLift v) = equationSymmetryAction negationLift (N (-z) v)
def JetBoundedBy (k : ℕ) (om : ℂ → ℝ) (N : ℂ → MatterSpace → EquationSpace) : Prop :=
  ∀ z v, ∀ j ≤ k, ‖iteratedFDeriv ℝ j (fun p : ℂ × MatterSpace => N p.1 p.2) (z, v)‖ ≤ om z
def fibreCutoffPolynomial (e : ℂ → BoundedPolynomialMap) (z : ℂ) (v : MatterSpace) : EquationSpace := Real.smoothTransition (10 - ‖v‖ ^ 2) • (e z).eval v
def rotatingSeedOfType (y : Fin 4 → ℝ) (x : RealFourSpace) : MatterSpace := bifundamentalDoubletFirstRep.positiveAction (branchedFrameChange y (planeComplexCoord x)) basePointSpinor
def IsUnitaryGaugeOfType (y : Fin 4 → ℝ) (δ : ℝ) (x : RealFourSpace) (v : MatterSpace) : Prop :=
  ∃ φ ∈ normalSlice, ‖φ‖ < δ ∧ v = bifundamentalDoubletFirstRep.positiveAction (branchedFrameChange y (planeComplexCoord x)) (firstRepBasePointAtOne + φ)

end DeckPeriodicTubeSolutions
end MonopoleEquations
