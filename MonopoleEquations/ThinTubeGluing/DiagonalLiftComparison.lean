import MonopoleEquations.ThinTubeGluing.DiagonalLiftSign
import MonopoleEquations.RadialAndCylinderGauges.CentralElementReflectionLifts
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations.PullbackDiagonalLift
open MonopoleEquations PlanarFieldEquations DeckPeriodicTubeSolutions QuasiChartPullback LeftRightQuaternionMul

theorem fieldSymmetryAction_congr {k k' : SpinGaugeMonoid 2 2}
    (hO : leftRightMulCLM (star k.1) (star k.2.1) = leftRightMulCLM (star k'.1) (star k'.2.1))
    (hA : InfinitesimalGaugeAlgebra.adjointAction k.2.2 = InfinitesimalGaugeAlgebra.adjointAction k'.2.2) (hP : bifundamentalDoubletFirstRep.positiveAction k = bifundamentalDoubletFirstRep.positiveAction k') (v : FieldSpace) :
    fieldSymmetryAction k v = fieldSymmetryAction k' v := by
  refine SymmetryGroupAction.fieldSpace_ext ?_ ?_
  · rw [SymmetryGroupAction.fieldSymmetryAction_fst, SymmetryGroupAction.fieldSymmetryAction_fst, hO, hA]
  · rw [SymmetryGroupAction.fieldSymmetryAction_snd, SymmetryGroupAction.fieldSymmetryAction_snd, hP]

theorem equationSymmetryAction_congr {k k' : SpinGaugeMonoid 2 2} (h1 : k.1 = k'.1 ∨ k.1 = -k'.1)
    (hA : InfinitesimalGaugeAlgebra.adjointAction k.2.2 = InfinitesimalGaugeAlgebra.adjointAction k'.2.2) (hM : bifundamentalDoubletFirstRep.negativeAction k = bifundamentalDoubletFirstRep.negativeAction k') (y : EquationSpace) :
    equationSymmetryAction k y = equationSymmetryAction k' y := by
  refine SymmetryGroupAction.equationSpace_ext ?_ ?_
  · rw [SymmetryGroupAction.equationSymmetryAction_fst, SymmetryGroupAction.equationSymmetryAction_fst, hA]
    rcases h1 with h | h
    · rw [h]
    · rw [h, ((Fact.out : FieldEquationTransitionCovariance).selfDualTensorMap_comp (W := GaugeAlgebra) k'.1 k'.1 (InfinitesimalGaugeAlgebra.adjointAction k'.2.2) (InfinitesimalGaugeAlgebra.adjointAction k'.2.2)).2.2.1]
  · rw [SymmetryGroupAction.equationSymmetryAction_snd, SymmetryGroupAction.equationSymmetryAction_snd, hM]

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}
  {M : CompatibleMetric B} {Ω : Set X} {L : DeckLattice} {ρ : ℝ} (T : TubeCoveringChart M Ω L ρ)

theorem chosenLift_comparison_of_diagonalLift (hB : B.HasDiagonalTransitions) {b : Fin 𝒜.numCharts} {W : Set RealFourSpace} {k : RealFourSpace → SpinGaugeMonoid 2 2} (hL : T.DiagonalLift b W k)
    {x : RealFourSpace} (hx : x ∈ W) :
    let a := T.chartIndex x
    let m := B.liftedTransition a b (𝒜.chart a (T.coveringMap x))
    𝒜.chart a (T.coveringMap x) ∈ 𝒜.overlap a b ∧ 𝒜.transition a b (𝒜.chart a (T.coveringMap x)) = 𝒜.chart b (T.coveringMap x) ∧
    (∀ A : GaugePotential 2 2, transitionPotential branchedCoverMetric.orthonormalFrame (𝒜.chart a ∘ T.coveringMap) (T.chosenLift x) (transitionPotential (M.frame a) (𝒜.transition a b) (B.liftedTransition a b) A) x =
      transitionPotential branchedCoverMetric.orthonormalFrame (𝒜.chart b ∘ T.coveringMap) k A x) ∧
    bifundamentalDoubletFirstRep.positiveAction (k x) = bifundamentalDoubletFirstRep.positiveAction (T.chosenLift x x * m) ∧ (∀ v, fieldSymmetryAction (k x) v = fieldSymmetryAction (T.chosenLift x x * m) v) ∧
    (∀ y, equationSymmetryAction (k x) y = equationSymmetryAction (T.chosenLift x x * m) y) ∧ InfinitesimalGaugeAlgebra.adjointAction (k x).2.2 = InfinitesimalGaugeAlgebra.adjointAction ((T.chosenLift x x).2.2 * m.2.2) ∧
    (∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ k x = diagonalGaugeElement (ε : ℍ) (ε : ℍ) * (T.chosenLift x x * m)) ∧
    T.chosenLift x x ∈ unitary (SpinGaugeMonoid 2 2) ∧ m ∈ unitary (SpinGaugeMonoid 2 2) := by
  intro a m
  have hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary
  have hxT : x ∈ tube ρ := (hL.subset hx).1
  obtain ⟨W', hL', hx'⟩ := exists_diagonalLift_chosenLift T hxT
  obtain ⟨ε, hε, hev, hcomp, hψy⟩ := exists_sign_diagonalLift_eq T hB hL' hL ⟨hx', hx⟩
  have hK := (Fact.out : TransitionGroupoidLaws).transition_eq_of_isIneffectiveCentral (e := branchedCoverMetric.orthonormalFrame) hV (isIneffectiveCentral_diagonalGaugeElement_of_sign hε) hev hψy.symm
  have hsa : T.coveringMap x ∈ (𝒜.chart a).source := coveringMap_mem_chart_chartIndex_source T x
  have hsb : T.coveringMap x ∈ (𝒜.chart b).source := (hL.subset hx).2
  have hov := chart_apply_mem_overlap hsa hsb
  have hkx : k x = diagonalGaugeElement (ε : ℍ) (ε : ℍ) * (T.chosenLift x x * m) := hev.self_of_nhds
  refine ⟨hov, transition_apply_chart hsa, fun A => ?_, hK.2.1, fun v => ?_, fun y => ?_, ?_, ⟨ε, hε, hkx⟩,
    hL'.transition.mem_unitary x hx', B.liftedTransition_mem_unitary a b _ hov⟩
  · rw [hcomp A, hK.1 A]
  · exact fieldSymmetryAction_congr hK.2.2.2.1 hK.2.2.2.2.1 hK.2.1 v
  · exact equationSymmetryAction_congr hK.2.2.2.2.2.1 hK.2.2.2.2.1 hK.2.2.1 y
  · rw [InfinitesimalGaugeAlgebra.adjointAction_mul]
    have := hK.2.2.2.2.1
    simp only [SpinGaugeMonoid.gaugePart] at this
    rw [this]
    show InfinitesimalGaugeAlgebra.adjointAction ((T.chosenLift x x).2.2 * m.2.2) = _
    rw [InfinitesimalGaugeAlgebra.adjointAction_mul]

end
end MonopoleEquations.PullbackDiagonalLift
