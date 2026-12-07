import MonopoleEquations.BundlePairOrientation.DoubletBlockSign
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations

open IdempotentBlockMap

theorem complexBlockSignEqOne [Fact BundlePairAxioms] [Fact LocalComplexStructureSignOne] : ComplexBlockSignEqOne := by
  intro X _ _ _ _ _ _ _ 𝒜 r s V _ _ _ P B M hP k b π g hb hg
  have hiso := isIso_groupAction_mul_add_one_sub hP B M π hb.proj_mul_proj hb.commute_quaternionMul hb.commute_groupAction g hg
  refine ⟨hiso, ?_⟩
  have hC := ((Fact.out : BundlePairAxioms) X 𝒜 r s V P B M hP).1
  have hJπ : π * P.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector (.inr b)) = P.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector (.inr b)) :=
    (hb.commute_infinitesimalAction _).trans hb.basisVector_mul_proj
  have hJc := comm_positiveAction_and_negativeAction P (P.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector (.inr b))) (fun a => hP.infinitesimalAction_mul_quaternionMul_comm _ a) hb.basisVector_commute_groupAction
  have hπc := comm_positiveAction_and_negativeAction P π hb.commute_quaternionMul hb.commute_groupAction
  refine (Fact.out : LocalComplexStructureSignOne) X 𝒜 M.frameGeometry V V B.spinorPair hC Set.univ Set.univ π π
    (fun _ _ => P.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector (.inr b))) (fun _ _ => P.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector (.inr b))) _ _ k ?_ hiso
    isClosed_univ subset_rfl ?_ ?_
  · refine ⟨isOpen_univ, ⟨hb.proj_mul_proj, hb.proj_mul_proj⟩,
      ⟨fun a b x _ => ((hπc _).1).symm, fun a b x _ => ((hπc _).2).symm⟩,
      fun i => hb.commute_quaternionMul _, fun a => ⟨contDiffOn_const, contDiffOn_const⟩,
      fun a b' x _ => ⟨(hJc _).1, (hJc _).2⟩,
      fun a x _ => ⟨hb.basisVector_mul_self_eq_neg_proj, hb.basisVector_mul_proj, hJπ, hb.basisVector_mul_self_eq_neg_proj, hb.basisVector_mul_proj, hJπ⟩,
      fun a x _ i => hP.infinitesimalAction_mul_quaternionMul_comm _ _⟩
  · intro a x _
    exact ⟨mul_add_one_sub_mul_one_sub π _ hb.proj_mul_proj, mul_add_one_sub_comm_idempotent π _ hb.proj_mul_proj (hb.commute_groupAction _), mul_add_one_sub_mul_one_sub π _ hb.proj_mul_proj,
      mul_add_one_sub_comm_idempotent π _ hb.proj_mul_proj (hb.commute_groupAction _), fun h => absurd (Set.mem_univ _) h⟩
  · intro a x _
    have e := mul_add_one_sub_comm_mul_idempotent π (P.groupAction (g a x)) (P.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector (.inr b))) hb.proj_mul_proj (hb.commute_groupAction _)
      (hb.commute_infinitesimalAction _) (hb.basisVector_commute_groupAction _).symm
    rw [hb.basisVector_mul_proj] at e
    exact ⟨e, e⟩

instance instFactComplexBlockSignEqOne [Fact BundlePairAxioms] [Fact LocalComplexStructureSignOne] : Fact ComplexBlockSignEqOne :=
  ⟨complexBlockSignEqOne⟩

end MonopoleEquations
