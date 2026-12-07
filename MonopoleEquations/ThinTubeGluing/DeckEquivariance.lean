import MonopoleEquations.ThinTubeGluing.TubeBackgroundMonotone
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
open TubeSymmetryEquivariance

theorem deckEquivarianceProperties [Fact CoverCoordinateDeckProperties] [Fact RightHandSideProperties] [Fact FrameChangeActionProperties] [Fact FieldEquationTransitionCovariance] [Fact ConnectionTransitionCovariance]
    [Fact PrincipalSymbolEquivariance] [Fact NaturalUnderLocalIsometry] [Fact EquationExpansionProperties] [Fact DeckEquivariantJetBound] [Fact DeckEquivariantGaugeProperties] : DeformationOperatorDeckEquivariance := by
  intro L ρ e N hB
  refine ⟨isTubeBackground_of_le hB, fun h hh c hcs hX => ?_⟩
  have hu := rotationLift_mem_unitary hh
  have tz := isTransition_screwMotion hB hu
  have tm := hB.isTransition_translation
  have h1u : (1 : SpinGaugeMonoid 2 2) ∈ unitary (SpinGaugeMonoid 2 2) := one_mem _
  have hcz : ∀ x ∈ tube ρ, c x = fieldSymmetryAction (rotationLift thirdTurnAngle h) (c (L.screwMotion x)) := fun x hx => (hX x hx).1
  have hcm : ∀ x ∈ tube ρ, c x = fieldSymmetryAction 1 (c (L.translation x)) := fun x hx => by
    rw [fieldSymmetryAction_one]; exact (hX x hx).2
  have quR := (Fact.out : RightHandSideProperties).2.2.2.2.2.2.2.1
  have hAct := (Fact.out : FrameChangeActionProperties).1
  have hω : cubeRootOfUnity ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_cubeRootOfUnity]; norm_num)
  refine ⟨fun x hx => ⟨(density_eq_of_invariant hu tz hcs hcz x hx).symm, (density_eq_of_invariant h1u tm hcs hcm x hx).symm⟩,
    fun x hx => ⟨by beta_reduce; rw [norm_antiSelfDualFieldStrength_eq_of_invariant tz hcs hcz x hx],
      by beta_reduce; rw [norm_antiSelfDualFieldStrength_eq_of_invariant tm hcs hcm x hx]⟩,
    fun x hx => ⟨(norm_snd_eq_of_invariant hu hcz x hx).symm, (norm_snd_eq_of_invariant h1u hcm x hx).symm⟩, ?_, ?_,
    (Fact.out : DeckEquivariantJetBound) L ρ e N hB h hh c hcs hX, ?_, ?_,
    (Fact.out : DeckEquivariantGaugeProperties) L ρ e N hB h hh c hcs hX⟩
  · intro x hx
    refine ⟨?_, ?_⟩
    · show (if planeComplexCoord (L.screwMotion x) = 0 then 0 else framedDistSeedOrbit (L.screwMotion x) (c (L.screwMotion x)).snd)
          = if planeComplexCoord x = 0 then 0 else framedDistSeedOrbit x (c x).snd
      by_cases h0 : planeComplexCoord x = 0
      · have h0' : planeComplexCoord (L.screwMotion x) = 0 := by rw [complexCoord_screwMotion, h0, mul_zero]
        rw [if_pos h0, if_pos h0']
      · have h0' : planeComplexCoord (L.screwMotion x) ≠ 0 := by rw [complexCoord_screwMotion]; exact mul_ne_zero hω h0
        rw [if_neg h0, if_neg h0', hcz x hx, fieldSymmetryAction_snd, (quR L x _ h hh).1 h0]
    · show (if planeComplexCoord (L.translation x) = 0 then 0 else framedDistSeedOrbit (L.translation x) (c (L.translation x)).snd)
          = if planeComplexCoord x = 0 then 0 else framedDistSeedOrbit x (c x).snd
      rw [complexCoord_translation]
      by_cases h0 : planeComplexCoord x = 0
      · rw [if_pos h0, if_pos h0]
      · rw [if_neg h0, if_neg h0, (quR L x _ h hh).2, ← (hX x hx).2]
  · intro γ hγ x hx
    refine ⟨?_, (hX x hx).2⟩
    have hg := ineffectiveKernel_spec γ hγ
    have hrot : rotationLift thirdTurnAngle (γ * h) = ((1, 1, γ) : SpinGaugeMonoid 2 2) * rotationLift thirdTurnAngle h := by
      show ((quaternionExpJ (-thirdTurnAngle / 2), quaternionExpJ (thirdTurnAngle / 2), γ * h) : SpinGaugeMonoid 2 2)
        = (1 * quaternionExpJ (-thirdTurnAngle / 2), 1 * quaternionExpJ (thirdTurnAngle / 2), γ * h)
      rw [one_mul, one_mul]
    rw [hrot, (hAct _ _ (mk_one_one_mem_unitary hγ.1) hu).1, hg.2.2.2.2.2.2.1]
    exact (hX x hx).1
  · intro v hvs hv
    have hvz : ∀ x ∈ tube ρ, v x = fieldSymmetryAction (rotationLift thirdTurnAngle h) (v (L.screwMotion x)) := fun x hx => (hv x hx).1
    have hvm : ∀ x ∈ tube ρ, v x = fieldSymmetryAction 1 (v (L.translation x)) := fun x hx => by
      rw [fieldSymmetryAction_one]; exact (hv x hx).2
    have hop := ((Fact.out : EquationExpansionProperties) e (tube ρ) N c hB.isTransition_screw.isLocalIsometry.source_smoothOn hB.contDiffOn_rhs hcs hB.map_groupAction).2.2 v hvs
    have lz := linearizedEquations_eq_of_invariant hu tz hcs hcz hvs hvz hB.contDiffOn_rhs (screwMotion_equivariant_of_isTubeBackground hB hh)
    have lm := linearizedEquations_eq_of_invariant h1u tm hcs hcm hvs hvm hB.contDiffOn_rhs (translation_equivariant_of_isTubeBackground hB)
    have gz := gaugeFixing_eq_of_invariant hu tz hcs hcz hvs hvz
    have gm : ∀ x ∈ tube ρ, balancedGaugeCondition e c v x = balancedGaugeCondition e c v (L.translation x) := fun x hx => by
      rw [gaugeFixing_eq_of_invariant h1u tm hcs hcm hvs hvm x hx]
      show InfinitesimalGaugeAlgebra.adjointAction 1 _ = _
      rw [InfinitesimalGaugeAlgebra.adjointAction_one]; rfl
    have nYz := (hAct _ _ hu hu).2.2.2.2.1
    have nY1 := (hAct _ _ h1u h1u).2.2.2.2.1
    have nXz := (hAct _ _ hu hu).2.2.2.1
    have nX1 := (hAct _ _ h1u h1u).2.2.2.1
    refine ⟨fun x hx => ⟨by beta_reduce; rw [hvz x hx, nXz], by beta_reduce; rw [hvm x hx, nX1]⟩,
      fun x hx => ⟨?_, ?_⟩,
      fun x hx => ⟨by beta_reduce; rw [lz x hx, nYz], by beta_reduce; rw [lm x hx, nY1]⟩,
      fun x hx => ⟨gz x hx, gm x hx⟩⟩
    · beta_reduce
      rw [(hop x hx).1, (hop (L.screwMotion x) (screwMotion_mem_tube hx)).1, lz x hx, nYz, gz x hx,
        InfinitesimalGaugeAlgebra.norm_adjointAction_of_mem_unitary (g := (rotationLift thirdTurnAngle h).2.2) hh]
    · beta_reduce
      rw [(hop x hx).1, (hop (L.translation x) (translation_mem_tube hx)).1, lm x hx, nY1, gm x hx]
  · intro ξ hξs hξ x hx
    refine ⟨infinitesimalGaugeAction_eq_of_invariant hu tz hcs hcz hξs (fun y hy => (hξ y hy).1) x hx, ?_⟩
    have hξ1 : ∀ y ∈ tube ρ, ξ y = InfinitesimalGaugeAlgebra.adjointAction (1 : SpinGaugeMonoid 2 2).2.2 (ξ (L.translation y)) := fun y hy => by
      show ξ y = InfinitesimalGaugeAlgebra.adjointAction 1 (ξ (L.translation y))
      rw [InfinitesimalGaugeAlgebra.adjointAction_one]; exact (hξ y hy).2
    rw [infinitesimalGaugeAction_eq_of_invariant h1u tm hcs hcm hξs hξ1 x hx, fieldSymmetryAction_one]

instance instFactDeformationOperatorDeckEquivariance
    [Fact CoverCoordinateDeckProperties] [Fact RightHandSideProperties] [Fact FrameChangeActionProperties] [Fact FieldEquationTransitionCovariance] [Fact ConnectionTransitionCovariance]
    [Fact PrincipalSymbolEquivariance] [Fact NaturalUnderLocalIsometry] [Fact EquationExpansionProperties] [Fact DeckEquivariantJetBound] [Fact DeckEquivariantGaugeProperties] : Fact DeformationOperatorDeckEquivariance :=
  ⟨deckEquivarianceProperties⟩

end MonopoleEquations
