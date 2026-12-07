import MonopoleEquations.ConnectionsAndCurvature.SpinCoverLiftAndCocycles
import MonopoleEquations.GaugeRepresentations.QuaternionCoordinates

namespace MonopoleEquations
namespace QuaternionLinearIdentification

theorem eq_of_comp_eq_comp_of_isInvertible {e f g : RealFourSpace →L[ℝ] RealFourSpace} (he : e.IsInvertible) (h : e ∘L f = e ∘L g) : f = g := by
  obtain ⟨E, rfl⟩ := he
  have := congrArg (fun t => (E.symm : RealFourSpace →L[ℝ] RealFourSpace) ∘L t) h
  simpa [← ContinuousLinearMap.comp_assoc] using this

end QuaternionLinearIdentification
end MonopoleEquations
