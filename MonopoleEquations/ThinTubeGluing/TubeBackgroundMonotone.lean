import MonopoleEquations.ThinTubeGluing.TubeScrewMotionSymmetry
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace TubeSymmetryEquivariance
variable {L : DeckLattice} {ρ : ℝ} {e : Frame} {N : RealFourSpace → MatterSpace → EquationSpace}

theorem isTubeBackground_of_le [Fact CoverCoordinateDeckProperties] (hB : IsTubeBackground L ρ e N) : ∀ ρ' ≤ ρ, IsTubeBackground L ρ' e N := by
  intro ρ' hρ
  have sub : tube ρ' ⊆ tube ρ := fun x hx => lt_of_lt_of_le hx hρ
  have hU := isOpen_tube ρ'
  exact
  { isTransition_screw := ⟨⟨hB.isTransition_screw.isLocalIsometry.source_smoothOn.mono hU sub, hB.isTransition_screw.isLocalIsometry.target_smoothOn.mono hU sub, hB.isTransition_screw.isLocalIsometry.contDiffOn.mono sub,
      fun x hx => screwMotion_mem_tube hx, fun x hx => hB.isTransition_screw.isLocalIsometry.norm_frameChange_apply x (sub hx), fun x hx => hB.isTransition_screw.isLocalIsometry.fderiv_comp_frame_eq x (sub hx)⟩,
      contDiffOn_const, fun x hx => hB.isTransition_screw.mem_unitary x (sub hx)⟩
    isTransition_translation := ⟨⟨hB.isTransition_translation.isLocalIsometry.source_smoothOn.mono hU sub, hB.isTransition_translation.isLocalIsometry.target_smoothOn.mono hU sub, hB.isTransition_translation.isLocalIsometry.contDiffOn.mono sub,
      fun x hx => translation_mem_tube hx, fun x hx => hB.isTransition_translation.isLocalIsometry.norm_frameChange_apply x (sub hx), fun x hx => hB.isTransition_translation.isLocalIsometry.fderiv_comp_frame_eq x (sub hx)⟩,
      contDiffOn_const, fun x hx => hB.isTransition_translation.mem_unitary x (sub hx)⟩
    volumeDensity_eq := fun x hx => hB.volumeDensity_eq x (sub hx)
    norm_covariantDeriv_radius_le_one := fun x hx => hB.norm_covariantDeriv_radius_le_one x (sub hx)
    contDiffOn_rhs := hB.contDiffOn_rhs.mono (Set.prod_mono sub subset_rfl)
    map_groupAction := fun x hx => hB.map_groupAction x (sub hx)
    map_screwLift := fun x hx => hB.map_screwLift x (sub hx)
    eq_comp_translation := fun x hx => hB.eq_comp_translation x (sub hx) }

end TubeSymmetryEquivariance
end MonopoleEquations
