import MonopoleEquations.ThickenedFiniteIndexSystems.OrbitTangentSpaceRange

noncomputable section

namespace MonopoleEquations

open OrbitTangentSpace

theorem orbitDirectionsEquivariant_of_hasLocalSlices [Fact HasLocalSlices] : OrbitDirectionsEquivariant := by
  intro X Y L L' G _ _ _ _ _ _ _ _ _ _ _ _ _ 𝒢 h
  exact ⟨contDiff_infinitesimalAction_uncurry h, contDiff_configurationAction_expMap h, contDiff_action_uncurry h, continuousOn_deformationOperator h, fun t x hz =>
    ⟨linearizedEquation_comp_infinitesimalAction_of_eq_zero h t x hz, fun g => ⟨range_infinitesimalAction_action h t x g hz, deformationOperator_action h t x g hz⟩⟩⟩

instance instFactOrbitDirectionsEquivariant [Fact HasLocalSlices] : Fact OrbitDirectionsEquivariant := ⟨orbitDirectionsEquivariant_of_hasLocalSlices⟩

end MonopoleEquations
