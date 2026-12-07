import Mathlib
import MonopoleEquations.ThickenedFiniteIndexSystems.CompactPerturbationSignProdMap
open scoped Topology
noncomputable section
namespace MonopoleEquations

open InvertibleCompactPerturbationPaths in
theorem signIsLocallyConstantHom_of_signFiniteRankEqDetSign [Fact ApproximableIsClosedIdeal] [Fact SignFiniteRankEqDetSign] : SignIsLocallyConstantHom := by
  have hC : ApproximableIsClosedIdeal := Fact.out
  have hF : SignFiniteRankEqDetSign := Fact.out
  intro E _ _ _
  refine ⟨fun S hS T hT => ⟨comp_mem_invertibleCompactPerturbations hC hS hT, compactPerturbationSign_comp hC hF hS hT⟩,
    fun T hT => ⟨inverse_mem_invertibleCompactPerturbations hC hT, compactPerturbationSign_inverse hC hF hT⟩,
    fun T hT => eventually_compactPerturbationSign_eq hC hT,
    fun F _ _ _ a T hT => ⟨conjugate_mem_invertibleCompactPerturbations hC a hT, compactPerturbationSign_conjugate hC a hT⟩,
    fun F _ _ _ T hT S hS => ⟨prodMap_mem_invertibleCompactPerturbations hC hT hS, compactPerturbationSign_prodMap hC hF hT hS⟩⟩

instance instFactSignIsLocallyConstantHom [Fact ApproximableIsClosedIdeal] [Fact SignFiniteRankEqDetSign] : Fact SignIsLocallyConstantHom :=
  ⟨signIsLocallyConstantHom_of_signFiniteRankEqDetSign⟩

end MonopoleEquations
