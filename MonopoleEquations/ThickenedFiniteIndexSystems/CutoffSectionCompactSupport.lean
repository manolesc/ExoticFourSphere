import MonopoleEquations.ThickenedFiniteIndexSystems.CutoffCoordinateSectionSmoothness
import MonopoleEquations.ThickenedFiniteIndexSystems.CutoffCoordinateSectionZeros
noncomputable section
namespace MonopoleEquations
open CutoffCoordSection

theorem cutoffSectionCompactSupport [Fact ThickeningIsAdmissible] [Fact OrthonormalFrameProperties] [Fact OrbitMapOpenSeparated] : CutoffSectionCompactSupport := by
  intro X Y L L' G _ _ _ _ _ _ _ _ _ _ _ _ _ 𝒢 h𝒢 Λ H _ _ _ _ _ _ Θ r hΘ R hR D W K cen ψ fr hK
    O τ χ hτ hχ hcpt hsup
  refine ⟨negCutoffCoordSection K ψ fr τ χ, ⟨isSmoothFamily_negCutoffCoordSection h𝒢 hΘ hK hτ hχ hsup, negCutoffCoordSection_eq_transition h𝒢 hΘ hK hτ hsup,
    ⟨tsupport χ, hcpt, fun i y _ hy => negCutoffCoordSection_eq_zero_of_not_mem_tsupport τ χ i y hy⟩⟩, isCutoffSectionCoordinates_negCutoffCoordSection τ χ, fun y w _ hy => ?_⟩
  exact localSection_add_negCutoffCoordSection_eq_zero_iff h𝒢 hΘ hK hτ hsup y w hy

instance instFactFiniteDimensionalReductionCutoff
    [Fact ThickeningIsAdmissible] [Fact OrthonormalFrameProperties] [Fact OrbitMapOpenSeparated] : Fact CutoffSectionCompactSupport := ⟨cutoffSectionCompactSupport⟩

end MonopoleEquations
