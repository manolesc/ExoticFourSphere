import MonopoleEquations.ThickenedFiniteIndexSystems.AddFieldEquationOperation
import MonopoleEquations.ThickenedFiniteIndexSystems.ReparametrizeOperation
import MonopoleEquations.ThickenedFiniteIndexSystems.LinearPerturbationOperation
noncomputable section
namespace MonopoleEquations
open EquationFamilyOperations

theorem operationsPreserveAdmissibility_holds [Fact ApproximableIsClosedIdeal] [Fact IndexStability] : OperationsPreserveAdmissibility := by
  intro X Y L L' G _ _ _ _ _ _ _ _ _ _ _ _ _ 𝒢 h
  refine ⟨isWeaklyAdmissible_of_isAdmissible 𝒢 h, fun O hO => ⟨restrictDomain_isAdmissible 𝒢 h O hO, fun ha => restrictDomain_admitsCutoffPerturbation 𝒢 ha O,
    fun r R hR => restrictDomain_invariantOrientation 𝒢 O r R hR⟩, fun O σ hO hsub hP => ⟨withFieldEquation_add_isAdmissible 𝒢 h O σ hO hsub hP,
    fun ha => withFieldEquation_add_admitsCutoffPerturbation 𝒢 ha O σ hsub, fun r R hR => withFieldEquation_add_invariantOrientation 𝒢 h O σ hO hsub hP r R hR⟩,
    fun β hβ => ⟨reparametrize_isAdmissible 𝒢 h β hβ, fun ha => reparametrize_admitsCutoffPerturbation 𝒢 ha β hβ,
      fun r R hR => reparametrize_invariantOrientation 𝒢 β hβ r R hR, fun hs g => reparametrize_actsTrivially_iff 𝒢 β hs g⟩,
    fun t σ O hO hinv hΩ hσ heq hc => ⟨linearPerturbationAt_isAdmissible 𝒢 t σ O h hO hinv hΩ hσ heq hc,
      fun ha => linearPerturbationAt_admitsCutoffPerturbation 𝒢 t σ O ha hΩ, fun r R hR => linearPerturbationAt_invariantOrientation 𝒢 t σ O h hO hΩ hσ hc r R hR,
      fun hne g => linearPerturbationAt_actsTrivially_iff 𝒢 t σ O h hΩ hne g⟩⟩

instance instFactOperationsPreserveAdmissibility [Fact ApproximableIsClosedIdeal] [Fact IndexStability] : Fact OperationsPreserveAdmissibility :=
  ⟨operationsPreserveAdmissibility_holds⟩

end MonopoleEquations
