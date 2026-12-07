import MonopoleEquations.ThinTubeGluing.PullbackFamilyDiagonalLift
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations.PullbackDiagonalLift
open MonopoleEquations PlanarFieldEquations DeckPeriodicTubeSolutions QuasiChartPullback LeftRightQuaternionMul

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}
  {M : CompatibleMetric B} {Ω : Set X} {L : DeckLattice} {ρ : ℝ} (T : TubeCoveringChart M Ω L ρ)
  (hB : B.HasDiagonalTransitions) {b : Fin 𝒜.numCharts} {W : Set RealFourSpace} {k : RealFourSpace → SpinGaugeMonoid 2 2} (hL : T.DiagonalLift b W k)
  {x : RealFourSpace} (hx : x ∈ W)
include hB hL hx

theorem pullbackGauge_eq_conj (g : 𝒜.LocalFamily (GaugeAmbientAlgebra 2 2)) (hg : B.IsGaugeTransformation g) :
    T.pullbackGauge g x = (k x).2.2 * g b (𝒜.chart b (T.coveringMap x)) * star (k x).2.2 := by
  obtain ⟨hov, hψ, -, -, -, -, -, ⟨ε, hε, hkx⟩, -, hm⟩ := chosenLift_comparison_of_diagonalLift T hB hL hx
  set a := T.chartIndex x
  set m := B.liftedTransition a b (𝒜.chart a (T.coveringMap x)) with hmdef
  have hmu : m.2.2 * star m.2.2 = 1 :=
    congrArg (fun z : SpinGaugeMonoid 2 2 => z.2.2) (Unitary.mem_iff.1 hm).2
  have hc : g a (𝒜.chart a (T.coveringMap x)) * m.2.2 = m.2.2 * g b (𝒜.transition a b (𝒜.chart a (T.coveringMap x))) :=
    hg.mul_gaugePart_eq a b _ hov
  have hga : g a (𝒜.chart a (T.coveringMap x)) = m.2.2 * g b (𝒜.chart b (T.coveringMap x)) * star m.2.2 := by
    rw [← hψ]
    calc g a (𝒜.chart a (T.coveringMap x)) = g a (𝒜.chart a (T.coveringMap x)) * (m.2.2 * star m.2.2) := by rw [hmu, mul_one]
      _ = (g a (𝒜.chart a (T.coveringMap x)) * m.2.2) * star m.2.2 := by rw [mul_assoc]
      _ = _ := by rw [hc]
  have hK := isIneffectiveCentral_diagonalGaugeElement_of_sign hε
  set z := diagonalGaugeElement (ε : ℍ) (ε : ℍ)
  have hz2 : ∀ h : GaugeAmbientAlgebra 2 2, z.2.2 * h = h * z.2.2 := fun h => by
    have := congrArg (fun w : SpinGaugeMonoid 2 2 => w.2.2) (hK.2.1 (1, 1, h))
    simpa using this
  have hzu : z.2.2 * star z.2.2 = 1 :=
    congrArg (fun w : SpinGaugeMonoid 2 2 => w.2.2) (Unitary.mem_iff.1 hK.1).2
  have e : ∀ Q : GaugeAmbientAlgebra 2 2, z.2.2 * Q * star z.2.2 = Q := fun Q => by
    rw [hz2 Q, mul_assoc, hzu, mul_one]
  simp only [TubeCoveringChart.pullbackGauge, TubeCoveringChart.chartCoord]
  rw [hga, hkx]
  simp only [Prod.snd_mul, star_mul]
  rw [← e ((T.chosenLift x x).2.2 * (m.2.2 * g b (𝒜.chart b (T.coveringMap x)) * star m.2.2) * star (T.chosenLift x x).2.2)]
  simp only [mul_assoc]

theorem pullbackPerturbation_positiveAction (N : 𝒜.LocalFamily (RepresentationSpace → EquationSpace)) (hN : IsEquivariantPointwisePerturbation B (fun _ => N)) (v : RepresentationSpace) :
    T.pullbackPerturbation N x (bifundamentalDoubletFirstRep.positiveAction (k x) v) = equationSymmetryAction (k x) (N b (𝒜.chart b (T.coveringMap x)) v) := by
  obtain ⟨hov, hψ, -, hP, -, hYY, -, -, hu, -⟩ := chosenLift_comparison_of_diagonalLift T hB hL hx
  set a := T.chartIndex x
  set m := B.liftedTransition a b (𝒜.chart a (T.coveringMap x)) with hmdef
  have h1 : N a (𝒜.chart a (T.coveringMap x)) (bifundamentalDoubletFirstRep.positiveAction m v) = equationSymmetryAction m (N b (𝒜.transition a b (𝒜.chart a (T.coveringMap x))) v) :=
    hN.isSmoothFibreMapFamily.apply_transition_eq 0 a b _ hov v
  have h2 : bifundamentalDoubletFirstRep.positiveAction (star (T.chosenLift x x)) (bifundamentalDoubletFirstRep.positiveAction (T.chosenLift x x * m) v) = bifundamentalDoubletFirstRep.positiveAction m v := by
    rw [SymmetryGroupAction.positiveAction_mul]
    exact SymmetryGroupAction.positiveAction_star_apply_positiveAction hu _
  simp only [TubeCoveringChart.pullbackPerturbation, TubeCoveringChart.chartCoord]
  rw [hP, h2, h1, ← SymmetryGroupAction.equationSymmetryAction_mul, ← hYY, hψ]

theorem normalizesImagI_and_framedDistSeedOrbit_eq_of_one_lt [Fact ExistsOrbitTubularNeighborhood] (hs : 1 < threeHalvesRadius x) :
    NormalizesImagI (star (spinFrameChange (planeComplexCoord x)).1 * (k x).1) ∧ ∀ v, framedDistSeedOrbit x (bifundamentalDoubletFirstRep.positiveAction (k x) v) = distSeedOrbit v := by
  have hxs := hL.subset hx
  have hI := isLocalIsometry_restrict (T.isLocalIsometry b) (isOpen_of_diagonalLift T hL) hL.subset (T.isLocalIsometry b).target_smoothOn.isOpen subset_rfl
    ((T.isLocalIsometry b).mapsTo.mono_left hL.subset) (fun _ _ => rfl)
  have hO : T.frameChange b x = SpinGaugeMonoid.frameChange k x := frameChange_eq_of_isLocalIsometry hI hL.transition.isLocalIsometry (fun _ _ => rfl) hx
  have hNJ := T.normalizesComplexStructure_of_one_lt_threeHalvesRadius b x hxs hs
  rw [hO] at hNJ
  obtain ⟨u1, u2, u3⟩ := SelfDualCurrentCovariance.norm_eq_one_and_mem_unitary_of_isTransition hL.transition hx
  set s := spinFrameChange (planeComplexCoord x) with hsdef
  have hs1 : ‖s.1‖ = 1 := SymmetryGroupAction.norm_quaternionExpJ _
  have hs2 : ‖s.2.1‖ = 1 := SymmetryGroupAction.norm_quaternionExpJ _
  have e : SpinGaugeMonoid.frameChange k x ∘L leftRightMulCLM s.1 s.2.1 =
      leftRightMulCLM (star (star s.1 * (k x).1)) (star (star s.2.1 * (k x).2.1)) := by
    rw [star_mul, star_mul, star_star, star_star]
    exact ((Fact.out : LeftRightMulIsDoubleCover).1 _ _ _ _).symm
  rw [e] at hNJ
  have hNI := normalizesImagI_of_normalizesComplexStructure (by rw [norm_mul, norm_star, hs2, u2, one_mul]) hNJ
  refine ⟨hNI, fun v => ?_⟩
  obtain ⟨δ₀, n, -, hT⟩ := (Fact.out : ExistsOrbitTubularNeighborhood) 1 one_pos
  have h3 : bifundamentalDoubletFirstRep.positiveAction (star s) (bifundamentalDoubletFirstRep.positiveAction (k x) v) =
      bifundamentalDoubletFirstRep.quaternionMul (star s.1 * (k x).1) (bifundamentalDoubletFirstRep.groupAction (k x).2.2 v) := by
    have : bifundamentalDoubletFirstRep.positiveAction (star s) (bifundamentalDoubletFirstRep.positiveAction (k x) v) = bifundamentalDoubletFirstRep.positiveAction (star s * k x) v := by
      rw [SymmetryGroupAction.positiveAction_mul]; rfl
    have h4 : (star s * k x).2.2 = (k x).2.2 := by
      show star (1 : GaugeAmbientAlgebra 2 2) * (k x).2.2 = (k x).2.2
      rw [star_one, one_mul]
    rw [this, SymmetryGroupAction.positiveAction_apply, h4]
    rfl
  simp only [framedDistSeedOrbit, DeckPeriodicTubeSolutions.toZetaFrame]
  rw [h3, (hT.distSeedOrbit_invariant _).2.2 _ (by rw [norm_mul, norm_star, hs1, u1, one_mul]) hNI, (hT.distSeedOrbit_invariant v).1 _ u3]

end
end MonopoleEquations.PullbackDiagonalLift
