import MonopoleEquations.RadialAndCylinderGauges.PuncturedDiscLinearDerivBounds
open scoped ContDiff
open Metric
noncomputable section
namespace MonopoleEquations

open PlanarFieldEquations in
theorem linearFirstOrderSystemExtension_holds : LinearFirstOrderSystemExtension := by
  intro A _ _ _ ρ G L₁ L₂ hρ hG hB hE
  exact ⟨fun h₁ h₂ => PuncturedDiscSmoothExtension.scaledDerivBigONearOrigin_zero_of_linear_deriv ρ G L₁ L₂ hρ hG hB hE h₁ h₂,
    fun h₁ h₂ => PuncturedDiscSmoothExtension.extendsSmoothlyOverOrigin_of_bounded_linear_system ρ G L₁ L₂ hρ hG hB hE h₁ h₂⟩

instance instFactLinearFirstOrderSystemExtension : Fact LinearFirstOrderSystemExtension := ⟨linearFirstOrderSystemExtension_holds⟩

end MonopoleEquations
