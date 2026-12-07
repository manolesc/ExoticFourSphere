import MonopoleEquations.ThinTubeGluing.DeformationOperatorProperties
import MonopoleEquations.ConnectionsAndCurvature.GeometricHypothesisInstances
import MonopoleEquations.ConnectionsAndCurvature.SolutionHypothesisInstances
import MonopoleEquations.BubblingCompactness.ConvergenceHypothesesLocalAnalysis
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentations
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentation
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace TubeSymmetryEquivariance

theorem directionalDeriv_const {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (e : Frame) (a : A) (i : Fin 4)
    (x : RealFourSpace) : e.directionalDeriv i (fun _ => a) x = 0 := by simp [Frame.directionalDeriv]

theorem fieldSymmetryAction_fst (k : SpinGaugeMonoid 2 2) (v : FieldSpace) :
    (fieldSymmetryAction k v).fst = pullbackTensorMap (leftRightMulCLM (star k.1) (star k.2.1)) (InfinitesimalGaugeAlgebra.adjointAction k.2.2) v.fst := rfl
theorem fieldSymmetryAction_snd (k : SpinGaugeMonoid 2 2) (v : FieldSpace) : (fieldSymmetryAction k v).snd = bifundamentalDoubletFirstRep.positiveAction k v.snd := rfl
theorem equationSymmetryAction_fst (k : SpinGaugeMonoid 2 2) (v : EquationSpace) : (equationSymmetryAction k v).fst = selfDualTensorMap k.1 (InfinitesimalGaugeAlgebra.adjointAction k.2.2) v.fst := rfl
theorem equationSymmetryAction_snd (k : SpinGaugeMonoid 2 2) (v : EquationSpace) : (equationSymmetryAction k v).snd = bifundamentalDoubletFirstRep.negativeAction k v.snd := rfl

theorem transitionPotential_const (e : Frame) (ψ : RealFourSpace → RealFourSpace) (k : SpinGaugeMonoid 2 2) (A : GaugePotential 2 2) (x : RealFourSpace) :
    transitionPotential e ψ (fun _ => k) A x = pullbackTensorMap (leftRightMulCLM (star k.1) (star k.2.1)) (InfinitesimalGaugeAlgebra.adjointAction k.2.2) (A (ψ x)) := by
  ext i
  have : e.directionalDeriv i (SpinGaugeMonoid.gaugePart fun _ : RealFourSpace => k) x = 0 := directionalDeriv_const e k.2.2 i x
  simp only [transitionPotential, gaugeTransform, pullbackPotential, this, zero_mul, map_zero, sub_zero]
  simp [SpinGaugeMonoid.gaugePart, SpinGaugeMonoid.frameChange, pullbackTensorMap, map_sum, map_smul, piLpProj]

section
variable {e : Frame} {U : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace} {k : SpinGaugeMonoid 2 2} {c : RealFourSpace → FieldSpace}

theorem contDiffOn_potentialPart (hcs : ContDiffOn ℝ ∞ c U) : ContDiffOn ℝ ∞ (potentialPart c) U :=
  (WithLp.fstL 2 ℝ (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn hcs
theorem contDiffOn_spinorPart (hcs : ContDiffOn ℝ ∞ c U) : ContDiffOn ℝ ∞ (spinorPart c) U :=
  (WithLp.sndL 2 ℝ (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn hcs

theorem potentialPart_eq_transitionPotential_of_invariant (hc : ∀ x ∈ U, c x = fieldSymmetryAction k (c (ψ x))) :
    ∀ x ∈ U, potentialPart c x = transitionPotential e ψ (fun _ => k) (potentialPart c) x := by
  intro x hx
  rw [transitionPotential_const]
  show (c x).fst = _
  rw [hc x hx]; rfl

theorem spinorPart_eq_positiveAction_of_invariant (hc : ∀ x ∈ U, c x = fieldSymmetryAction k (c (ψ x))) :
    ∀ x ∈ U, spinorPart c x = bifundamentalDoubletFirstRep.positiveAction k (spinorPart c (ψ x)) := by
  intro x hx
  show (c x).snd = _
  rw [hc x hx]; rfl

theorem isQuaternionicUnitary_bifundamentalDoubletFirstRep : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)

theorem norm_snd_eq_of_invariant [Fact FieldEquationTransitionCovariance] (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (hc : ∀ x ∈ U, c x = fieldSymmetryAction k (c (ψ x))) :
    ∀ x ∈ U, ‖(c x).snd‖ = ‖(c (ψ x)).snd‖ := by
  intro x hx
  rw [hc x hx, fieldSymmetryAction_snd]
  exact ((Fact.out : FieldEquationTransitionCovariance).norm_action_of_mem_unitary isQuaternionicUnitary_bifundamentalDoubletFirstRep hk).1 _

theorem covariantDeriv_eq_cotangentTensorMap_of_invariant [Fact ConnectionTransitionCovariance] [Fact NaturalUnderLocalIsometry] (htr : IsTransition e U e U ψ (fun _ => k))
    (hcs : ContDiffOn ℝ ∞ c U) (hc : ∀ x ∈ U, c x = fieldSymmetryAction k (c (ψ x))) :
    ∀ x ∈ U, covariantDeriv e (bifundamentalDoubletFirstRep.positiveSpinorConnection e (potentialPart c)) (spinorPart c) x =
      pullbackTensorMap (SpinGaugeMonoid.frameChange (fun _ => k) x) (bifundamentalDoubletFirstRep.positiveAction k) (covariantDeriv e (bifundamentalDoubletFirstRep.positiveSpinorConnection e (potentialPart c)) (spinorPart c) (ψ x)) := by
  intro x hx
  have hpar := ((Fact.out : ConnectionTransitionCovariance).isParallel_pullback_spinor_adjoint isQuaternionicUnitary_bifundamentalDoubletFirstRep htr (potentialPart_eq_transitionPotential_of_invariant hc)).1
  have hsm : ContDiffOn ℝ ∞ (bifundamentalDoubletFirstRep.positiveSpinorConnection e (potentialPart c)) U :=
    ((Fact.out : GaugeConnectionIdentities).connections_isMetricOn isQuaternionicUnitary_bifundamentalDoubletFirstRep htr.isLocalIsometry.source_smoothOn (contDiffOn_potentialPart hcs)).2.1.contDiffOn
  exact ((Fact.out : NaturalUnderLocalIsometry).covariantDeriv_eq_of_isParallel htr.isLocalIsometry hpar hsm (contDiffOn_spinorPart hcs) (spinorPart_eq_positiveAction_of_invariant hc) x hx).1

theorem norm_covariantDeriv_eq_of_invariant [Fact ConnectionTransitionCovariance] [Fact NaturalUnderLocalIsometry] [Fact FieldEquationTransitionCovariance] (hk : k ∈ unitary (SpinGaugeMonoid 2 2))
    (htr : IsTransition e U e U ψ (fun _ => k))
    (hcs : ContDiffOn ℝ ∞ c U) (hc : ∀ x ∈ U, c x = fieldSymmetryAction k (c (ψ x))) :
    ∀ x ∈ U, ‖covariantDeriv e (bifundamentalDoubletFirstRep.positiveSpinorConnection e (potentialPart c)) (spinorPart c) x‖ = ‖covariantDeriv e (bifundamentalDoubletFirstRep.positiveSpinorConnection e (potentialPart c)) (spinorPart c) (ψ x)‖ := by
  intro x hx
  rw [covariantDeriv_eq_cotangentTensorMap_of_invariant htr hcs hc x hx]
  exact ((Fact.out : LocalIsometryNaturality).norm_cotangentTensorMap (htr.isLocalIsometry.norm_frameChange_apply x hx)
    ((Fact.out : FieldEquationTransitionCovariance).norm_action_of_mem_unitary isQuaternionicUnitary_bifundamentalDoubletFirstRep hk).1).1 _

theorem norm_antiSelfDualFieldStrength_eq_of_invariant [Fact FieldEquationTransitionCovariance] (htr : IsTransition e U e U ψ (fun _ => k))
    (hcs : ContDiffOn ℝ ∞ c U) (hc : ∀ x ∈ U, c x = fieldSymmetryAction k (c (ψ x))) :
    ∀ x ∈ U, ‖antiSelfDualFieldStrength e (potentialPart c) x‖ = ‖antiSelfDualFieldStrength e (potentialPart c) (ψ x)‖ := by
  intro x hx
  exact ((Fact.out : FieldEquationTransitionCovariance).fieldStrength_transition htr (contDiffOn_potentialPart hcs) (potentialPart_eq_transitionPotential_of_invariant hc) x hx).2.2.2.2.2.1

theorem density_eq_of_invariant [Fact ConnectionTransitionCovariance] [Fact NaturalUnderLocalIsometry] [Fact FieldEquationTransitionCovariance] [Fact FrameChangeActionProperties] (hk : k ∈ unitary (SpinGaugeMonoid 2 2))
    (htr : IsTransition e U e U ψ (fun _ => k))
    (hcs : ContDiffOn ℝ ∞ c U) (hc : ∀ x ∈ U, c x = fieldSymmetryAction k (c (ψ x))) :
    ∀ x ∈ U, frameDefectDensity e c x = frameDefectDensity e c (ψ x) := by
  intro x hx
  have hq := ((Fact.out : FrameChangeActionProperties).1 k k hk hk).2.2.2.2.2.2.2.2
  simp only [frameDefectDensity]
  rw [norm_covariantDeriv_eq_of_invariant hk htr hcs hc x hx, norm_antiSelfDualFieldStrength_eq_of_invariant htr hcs hc x hx, norm_snd_eq_of_invariant hk hc x hx]
  congr 2
  rw [hc x hx, fieldSymmetryAction_snd, hq]
end
end TubeSymmetryEquivariance
end MonopoleEquations
