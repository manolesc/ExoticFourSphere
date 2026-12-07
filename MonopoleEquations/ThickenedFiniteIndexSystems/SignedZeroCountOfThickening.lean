import MonopoleEquations.ThickenedFiniteIndexSystems.SignedZeroCountRegularSlice

noncomputable section

namespace MonopoleEquations

open SignedZeroCount

theorem signedZeroCountOfThickening_holds [Fact ThickeningIsAdmissible] [Fact OrthonormalFrameProperties] [Fact ConstantReferenceSignProperties] [Fact ThickenedReferenceOperatorProperties] [Fact OrbitMapOpenSeparated]
    [Fact OrbitDirectionsEquivariant] [Fact RelativeSignCalculus] [Fact ApproximableIsClosedIdeal] [Fact IndexCalculus] [Fact IndexStability] : SignedZeroCountOfThickening := by
  intro X Y L L' G _ _ _ _ _ _ _ _ _ _ _ _ _ 𝒢 h𝒢 Λ H _ _ _ _ _ _ Θ r hΘ R hR D W K cen ψ fr hK
  exact ⟨fun y w _ hy => norm_localSection_sq_eq_innerProduct h𝒢 hΘ hK y w hy, fun i v hv h0 => fieldEquation_eq_zero_and_sign_sliceDetFDeriv_eq_relativeSign h𝒢 hΘ hR hK i hv h0,
    fun a S hS hS2 hS3 => isRegularSlice_and_signedZeroCount_eq_sum_relativeSign h𝒢 hΘ hR hK a S hS hS2 hS3⟩

instance instFactThickenedModelCount
    [Fact ThickeningIsAdmissible] [Fact OrthonormalFrameProperties] [Fact ConstantReferenceSignProperties] [Fact ThickenedReferenceOperatorProperties] [Fact OrbitMapOpenSeparated]
    [Fact OrbitDirectionsEquivariant] [Fact RelativeSignCalculus] [Fact ApproximableIsClosedIdeal] [Fact IndexCalculus] [Fact IndexStability] : Fact SignedZeroCountOfThickening :=
  ⟨signedZeroCountOfThickening_holds⟩

end MonopoleEquations
