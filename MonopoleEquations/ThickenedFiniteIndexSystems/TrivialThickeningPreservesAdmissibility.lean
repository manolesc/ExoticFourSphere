import MonopoleEquations.ThickenedFiniteIndexSystems.TrivialThickeningOrientationSign
noncomputable section
namespace MonopoleEquations
open ParametrizedGaugeSystem TrivialThickeningValidity

theorem trivialThickeningPreservesAdmissibility_holds [Fact ApproximableIsClosedIdeal] [Fact IndexCalculus] [Fact IndexStability] [Fact RelativeSignCalculus] [Fact OrbitDirectionsEquivariant]
    [Fact BasisSignWellDefined] : TrivialThickeningPreservesAdmissibility := by
  intro X Y L L' G _ _ _ _ _ _ _ _ _ _ _ _ _ 𝒢 N σ O ε hO hOΩ hP
  have hC : ApproximableIsClosedIdeal := Fact.out
  have hI : IndexCalculus := Fact.out
  have hS : IndexStability := Fact.out
  have hRs : RelativeSignCalculus := Fact.out
  have hOT : OrbitDirectionsEquivariant := Fact.out
  have hSg : BasisSignWellDefined := Fact.out
  refine ⟨fun hW => isWeaklyAdmissible_trivialThickening 𝒢 σ O ε hC hI hS hO hOΩ hP hW, fun hV =>
    ⟨isAdmissible_trivialThickening 𝒢 σ O ε hC hI hS hO hOΩ hP hV,
      fun t x l h => index_deformationOperator_trivialThickening 𝒢 σ O ε hC hI hS hO hOΩ hP hV t x l h,
      fun R hOri => ⟨invariantOrientation_trivialThickening 𝒢 σ O ε hC hI hS hRs hO hOΩ hP hV R hOri,
        fun t x v hz hsurj hB => det_ne_zero_and_orientationSign_trivialThickening_eq 𝒢 σ O ε hC hI hS hRs hOT hSg hO hOΩ hP hV R hOri t x v hz hsurj hB⟩⟩⟩

instance instFactTrivialThickeningPreservesAdmissibility
    [Fact ApproximableIsClosedIdeal] [Fact IndexCalculus] [Fact IndexStability] [Fact RelativeSignCalculus] [Fact OrbitDirectionsEquivariant] [Fact BasisSignWellDefined] :
    Fact TrivialThickeningPreservesAdmissibility := ⟨trivialThickeningPreservesAdmissibility_holds⟩

end MonopoleEquations
