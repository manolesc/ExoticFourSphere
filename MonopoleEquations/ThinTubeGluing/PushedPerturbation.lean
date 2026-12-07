import MonopoleEquations.ThinTubeGluing.TransportedRightHandSideSmoothness
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Filter Set Metric
noncomputable section
namespace MonopoleEquations.CoveringPushforward
open MonopoleEquations PlanarFieldEquations DeckPeriodicTubeSolutions QuasiChartPullback

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜} {M : CompatibleMetric B}
  {Ω : Set X} {L : DeckLattice} {ρ : ℝ} (T : TubeCoveringChart M Ω L ρ)
variable [Fact FrameChangeActionProperties] [Fact TubeChartPullbackViaAnyLift] [Fact TubeChartRadiusProperties] [Fact TubeChartPullbackOperatorProperties] [Fact CoverCoordinateDeckProperties] [Fact OrthonormalFrameIsTubeBackground] [Fact FieldEquationTransitionCovariance]

theorem norm_equationSymmetryAction {k : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (y : EquationSpace) : ‖equationSymmetryAction k y‖ = ‖y‖ :=
  ((Fact.out : FrameChangeActionProperties).1 k k hk hk).2.2.2.2.1 y

theorem norm_positiveAction {k : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (v : MatterSpace) : ‖bifundamentalDoubletFirstRep.positiveAction k v‖ = ‖v‖ :=
  ((Fact.out : FieldEquationTransitionCovariance).norm_action_of_mem_unitary bifundamentalDoubletFirstRep_isQuaternionicUnitary hk).1 v

theorem pushedPerturbation_spec (hB : B.HasDiagonalTransitions) (Q : RealFourSpace → MatterSpace → EquationSpace) (hQc : ContDiff ℝ ∞ fun p : RealFourSpace × MatterSpace => Q p.1 p.2)
    (hQ : IsTubeBackground L ρ branchedCoverMetric.orthonormalFrame Q) (R₂ : ℝ) (hR : R₂ < ρ) (hu : screwMotionLift ∈ unitary (GaugeAmbientAlgebra 2 2))
    (hvan : ∀ x v, R₂ ≤ threeHalvesRadius x → Q x v = 0) :
    let Xp : 𝒜.LocalFamily (RepresentationSpace → EquationSpace) := fun a y => pushForward T 0 (rhsTransportedByLift Q) a y
    (∀ {a y x W k}, LiftAtPreimage T a y x W k → Xp a y = rhsTransportedByLift Q (k x) x) ∧
    (∀ {a y}, ¬ (∃ x W k, LiftAtPreimage T a y x W k) → Xp a y = 0) ∧ IsEquivariantPointwisePerturbation B (fun _ => Xp) := by
  intro Xp
  have ht := (Fact.out : TubeChartRadiusProperties) X 𝒜 B M Ω L ρ T hB
  have hF := rhsTransportedByLift_isDeckInvariant (L := L) (ρ := ρ) hQ hu
  have val : ∀ {a y x W k}, LiftAtPreimage T a y x W k → Xp a y = rhsTransportedByLift Q (k x) x := fun h => pushForward_eq_of_liftAtPreimage T 0 hF h
  have none : ∀ {a y}, ¬ (∃ x W k, LiftAtPreimage T a y x W k) → Xp a y = 0 := fun h => pushForward_eq_default_of_not_exists T 0 _ h
  refine ⟨val, none, ⟨⟨fun a => ?_, fun t a b x hx v => ?_⟩, fun t a x hx g hg v => ?_⟩⟩
  · refine contDiffOn_of_locally_contDiffOn fun z hz => ?_
    obtain ⟨-, hy, -⟩ := hz
    by_cases hs : R₂ < T.radius ((𝒜.chart a).symm z.2.1)
    · refine ⟨univ ×ˢ ((𝒜.chartTarget a ∩ (𝒜.chart a).symm ⁻¹' {p | R₂ < T.radius p}) ×ˢ univ),
        isOpen_univ.prod (((𝒜.chart a).continuousOn_symm.isOpen_inter_preimage (𝒜.chart a).open_target
          (isOpen_lt continuous_const ht.2.2.1)).prod isOpen_univ), ⟨mem_univ _, ⟨hy, hs⟩, mem_univ _⟩, ?_⟩
      refine (contDiffOn_const (c := (0 : EquationSpace))).congr fun w hw => ?_
      obtain ⟨-, ⟨hw1, hw2⟩, -⟩ := hw.2
      by_cases hd : ∃ x W k, LiftAtPreimage T a w.2.1 x W k
      · obtain ⟨x, W, k, h⟩ := hd
        rw [val h]; simp only [rhsTransportedByLift]
        have hw3 : R₂ < T.radius ((𝒜.chart a).symm w.2.1) := hw2
        rw [h.chart_symm_eq, ht.1 x h.mem_tube] at hw3
        rw [hvan x _ (le_of_lt hw3), map_zero]
      · rw [none hd]; rfl
    · obtain ⟨V, W, k, σ, oV, hyV, -, hσ, hmap, hd⟩ :=
        exists_smooth_local_liftAtPreimage T hB ⟨hy, mem_image_tube_of_radius_lt T hB (lt_of_le_of_lt (not_lt.1 hs) hR)⟩
      refine ⟨univ ×ˢ (V ×ˢ univ), isOpen_univ.prod (oV.prod isOpen_univ), ⟨mem_univ _, hyV, mem_univ _⟩, ?_⟩
      have hL := (hd _ hyV).diagonalLift
      have hσ' : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace × MatterSpace => σ z.2.1) (univ ×ˢ (V ×ˢ univ)) :=
        hσ.comp (contDiff_fst.comp contDiff_snd).contDiffOn fun w hw => hw.2.1
      have hk' : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace × MatterSpace => k (σ z.2.1)) (univ ×ˢ (V ×ˢ univ)) :=
        hL.transition.contDiffOn.comp hσ' fun w hw => hmap hw.2.1
      refine ((contDiffOn_rhsTransportedByLift_comp hQc hk' hσ').mono inter_subset_right).congr fun w hw => ?_
      rw [val (hd _ hw.2.2.1)]
  · show Xp a x (bifundamentalDoubletFirstRep.positiveAction (B.liftedTransition a b x) v) = equationSymmetryAction (B.liftedTransition a b x) (Xp b (𝒜.transition a b x) v)
    by_cases hd : ∃ x' W k, LiftAtPreimage T a x x' W k
    · obtain ⟨x₀, W, k, h⟩ := hd
      have h' := liftAtPreimage_transition T hB h hx
      rw [val h, val h']
      have e : (𝒜.chart a ∘ T.coveringMap) x₀ = x := h.chart_coveringMap_eq
      simp only [e]
      exact rhsTransportedByLift_positiveAction_eq_mul h.mem_unitary (B.liftedTransition_mem_unitary a b x hx) x₀ v
    · rw [none hd, none (not_exists_liftAtPreimage_transition T hB hx hd)]
      simp
  · show Xp a x (bifundamentalDoubletFirstRep.groupAction g v) = (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g).actOnEquation (Xp a x v)
    by_cases hd : ∃ x' W k, LiftAtPreimage T a x x' W k
    · obtain ⟨x₀, W, k, h⟩ := hd
      rw [val h]
      exact rhsTransportedByLift_apply_groupAction hQ h.mem_unitary h.mem_tube hg v
    · rw [none hd]; simp [gaugeToFibreAlgebra_actOnEquation_eq]
end

end MonopoleEquations.CoveringPushforward
