import MonopoleEquations.GaugeRepresentations.InvariantSubmoduleDichotomy
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace QuaternionicInvariantSubspace
open UnitChargeBlockCriterion

theorem bifundamentalRep_isIrreducibleOn : bifundamentalRep.IsIrreducibleOn 1 :=
  isIrreducibleOn_of_block bifundamentalRep 1 toLpLinearMap (fun v i => v i) (fun v => PiLp.ext fun i => rfl) (fun a w => PiLp.ext fun i => rfl)
    (fun ξ w i => bifundamentalAction (ξ.spComponent 0) (ξ.spComponent 1) (ξ (.inr 0)) w i)
    (fun ξ w => PiLp.ext fun i => QuaternionicRepresentationFacts.bifundamentalRepInfinitesimalActionEq ξ (toLpLinearMap w) i)
    (fun N hN => submodule_trivial_or_top_of_bifundamentalAction_mem 0 1 (by decide) 0 N hN)

theorem bifundamentalDoubletFirstRep_isIrreducibleOn_projInl : bifundamentalDoubletFirstRep.IsIrreducibleOn QuaternionInnerProductSpace.projInl :=
  isIrreducibleOn_of_block bifundamentalDoubletFirstRep QuaternionInnerProductSpace.projInl inlLinearMap (fun v i => v (.inl i))
    (fun v => ext_inl_inr (fun i => by simp [projInl_apply_inl]) (fun i => by simp [projInl_apply_inr]))
    (fun a w => ext_inl_inr (fun i => by simp [bifundamentalDoubletFirstRep, QuaternionicRepresentation.ofMatrix, QuaternionInnerProductSpace.leftMul_apply])
      (fun i => by simp [bifundamentalDoubletFirstRep, QuaternionicRepresentation.ofMatrix, QuaternionInnerProductSpace.leftMul_apply]))
    (fun ξ w i => bifundamentalAction (ξ.spComponent 0) (ξ.spComponent 1) (ξ (.inr 0)) w i)
    (fun ξ w => ext_inl_inr (fun i => (QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepInfinitesimalActionEq ξ (inlLinearMap w)).1 i)
      (fun a => by rw [(QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepInfinitesimalActionEq ξ (inlLinearMap w)).2 a]; simpa using doubletAction_zero_right _ _ a))
    (fun N hN => submodule_trivial_or_top_of_bifundamentalAction_mem 0 1 (by decide) 0 N hN)

theorem bifundamentalDoubletFirstRep_isIrreducibleOn_projInr : bifundamentalDoubletFirstRep.IsIrreducibleOn QuaternionInnerProductSpace.projInr :=
  isIrreducibleOn_of_block bifundamentalDoubletFirstRep QuaternionInnerProductSpace.projInr inrLinearMap (fun v i => v (.inr i))
    (fun v => ext_inl_inr (fun i => by simp [projInr_apply_inl]) (fun i => by simp [projInr_inr]))
    (fun a w => ext_inl_inr (fun i => by simp [bifundamentalDoubletFirstRep, QuaternionicRepresentation.ofMatrix, QuaternionInnerProductSpace.leftMul_apply])
      (fun i => by simp [bifundamentalDoubletFirstRep, QuaternionicRepresentation.ofMatrix, QuaternionInnerProductSpace.leftMul_apply]))
    (fun ξ w a => doubletAction (ξ.spComponent 0) (ξ (.inr 1)) w a)
    (fun ξ w => ext_inl_inr (fun i => by rw [(QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepInfinitesimalActionEq ξ (inrLinearMap w)).1 i]; simpa using bifundamentalAction_zero _ _ _ i)
      (fun a => (QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepInfinitesimalActionEq ξ (inrLinearMap w)).2 a))
    (fun N hN => submodule_trivial_or_top_of_doubletAction_mem 0 1 N hN)

theorem bifundamentalDoubletSecondRep_isIrreducibleOn_projInl : bifundamentalDoubletSecondRep.IsIrreducibleOn QuaternionInnerProductSpace.projInl :=
  isIrreducibleOn_of_block bifundamentalDoubletSecondRep QuaternionInnerProductSpace.projInl inlLinearMap (fun v i => v (.inl i))
    (fun v => ext_inl_inr (fun i => by simp [projInl_apply_inl]) (fun i => by simp [projInl_apply_inr]))
    (fun a w => ext_inl_inr (fun i => by simp [bifundamentalDoubletSecondRep, QuaternionicRepresentation.ofMatrix, QuaternionInnerProductSpace.leftMul_apply])
      (fun i => by simp [bifundamentalDoubletSecondRep, QuaternionicRepresentation.ofMatrix, QuaternionInnerProductSpace.leftMul_apply]))
    (fun ξ w i => bifundamentalAction (ξ.spComponent 0) (ξ.spComponent 1) (ξ (.inr 0)) w i)
    (fun ξ w => ext_inl_inr (fun i => (QuaternionicRepresentationFacts.bifundamentalDoubletSecondRepInfinitesimalActionEq ξ (inlLinearMap w)).1 i)
      (fun a => by rw [(QuaternionicRepresentationFacts.bifundamentalDoubletSecondRepInfinitesimalActionEq ξ (inlLinearMap w)).2 a]; simpa using doubletAction_zero_right _ _ a))
    (fun N hN => submodule_trivial_or_top_of_bifundamentalAction_mem 0 1 (by decide) 0 N hN)

theorem bifundamentalDoubletSecondRep_isIrreducibleOn_projInr : bifundamentalDoubletSecondRep.IsIrreducibleOn QuaternionInnerProductSpace.projInr :=
  isIrreducibleOn_of_block bifundamentalDoubletSecondRep QuaternionInnerProductSpace.projInr inrLinearMap (fun v i => v (.inr i))
    (fun v => ext_inl_inr (fun i => by simp [projInr_apply_inl]) (fun i => by simp [projInr_inr]))
    (fun a w => ext_inl_inr (fun i => by simp [bifundamentalDoubletSecondRep, QuaternionicRepresentation.ofMatrix, QuaternionInnerProductSpace.leftMul_apply])
      (fun i => by simp [bifundamentalDoubletSecondRep, QuaternionicRepresentation.ofMatrix, QuaternionInnerProductSpace.leftMul_apply]))
    (fun ξ w a => doubletAction (ξ.spComponent 1) (ξ (.inr 1)) w a)
    (fun ξ w => ext_inl_inr (fun i => by rw [(QuaternionicRepresentationFacts.bifundamentalDoubletSecondRepInfinitesimalActionEq ξ (inrLinearMap w)).1 i]; simpa using bifundamentalAction_zero _ _ _ i)
      (fun a => (QuaternionicRepresentationFacts.bifundamentalDoubletSecondRepInfinitesimalActionEq ξ (inrLinearMap w)).2 a))
    (fun N hN => submodule_trivial_or_top_of_doubletAction_mem 1 1 N hN)

theorem bifundamentalTrifundamentalRep_isIrreducibleOn_projInl : bifundamentalTrifundamentalRep.IsIrreducibleOn QuaternionInnerProductSpace.projInl :=
  isIrreducibleOn_of_block bifundamentalTrifundamentalRep QuaternionInnerProductSpace.projInl inlLinearMap (fun v i => v (.inl i))
    (fun v => ext_inl_inr (fun i => by simp [projInl_apply_inl]) (fun i => by simp [projInl_apply_inr]))
    (fun a w => ext_inl_inr (fun i => by simp [bifundamentalTrifundamentalRep, QuaternionicRepresentation.ofMatrix, QuaternionInnerProductSpace.leftMul_apply])
      (fun i => by simp [bifundamentalTrifundamentalRep, QuaternionicRepresentation.ofMatrix, QuaternionInnerProductSpace.leftMul_apply]))
    (fun ξ w i => bifundamentalAction (ξ.spComponent 0) (ξ.spComponent 1) (ξ (.inr 0)) w i)
    (fun ξ w => ext_inl_inr (fun i => (QuaternionicRepresentationFacts.bifundamentalTrifundamentalRepInfinitesimalActionEq ξ (inlLinearMap w)).1 i)
      (fun a => by rw [(QuaternionicRepresentationFacts.bifundamentalTrifundamentalRepInfinitesimalActionEq ξ (inlLinearMap w)).2 a]; simpa using trifundamentalAction_zero_right _ _ _ a))
    (fun N hN => submodule_trivial_or_top_of_bifundamentalAction_mem 0 1 (by decide) 0 N hN)

theorem bifundamentalTrifundamentalRep_isIrreducibleOn_projInr : bifundamentalTrifundamentalRep.IsIrreducibleOn QuaternionInnerProductSpace.projInr :=
  isIrreducibleOn_of_block bifundamentalTrifundamentalRep QuaternionInnerProductSpace.projInr inrLinearMap (fun v i => v (.inr i))
    (fun v => ext_inl_inr (fun i => by simp [projInr_apply_inl]) (fun i => by simp [projInr_inr]))
    (fun a w => ext_inl_inr (fun i => by simp [bifundamentalTrifundamentalRep, QuaternionicRepresentation.ofMatrix, QuaternionInnerProductSpace.leftMul_apply])
      (fun i => by simp [bifundamentalTrifundamentalRep, QuaternionicRepresentation.ofMatrix, QuaternionInnerProductSpace.leftMul_apply]))
    (fun ξ w m => trifundamentalAction (ξ.spComponent 0) (ξ.spComponent 1) (ξ.spComponent 2) w m)
    (fun ξ w => ext_inl_inr (fun i => by rw [(QuaternionicRepresentationFacts.bifundamentalTrifundamentalRepInfinitesimalActionEq ξ (inrLinearMap w)).1 i]; simpa using bifundamentalAction_zero _ _ _ i)
      (fun m => (QuaternionicRepresentationFacts.bifundamentalTrifundamentalRepInfinitesimalActionEq ξ (inrLinearMap w)).2 m))
    (fun N hN => submodule_trivial_or_top_of_trifundamentalAction_mem 0 1 2 (by decide) (by decide) (by decide) N hN)

theorem trifundamentalRep_isIrreducibleOn : trifundamentalRep.IsIrreducibleOn 1 :=
  isIrreducibleOn_of_block trifundamentalRep 1 toLpLinearMap (fun v i => v i) (fun v => PiLp.ext fun i => rfl) (fun a w => PiLp.ext fun i => rfl)
    (fun ξ w m => trifundamentalAction (ξ.spComponent 0) (ξ.spComponent 1) (ξ.spComponent 2) w m)
    (fun ξ w => PiLp.ext fun m => BifundamentalSubrepresentations.trifundamentalRep_infinitesimalAction_apply ξ (toLpLinearMap w) m)
    (fun N hN => submodule_trivial_or_top_of_trifundamentalAction_mem 0 1 2 (by decide) (by decide) (by decide) N hN)

theorem circleQuaternionRep_isIrreducibleOn : circleQuaternionRep.IsIrreducibleOn 1 :=
  isIrreducibleOn_of_block circleQuaternionRep 1 toLpLinearMap (fun v i => v i) (fun v => PiLp.ext fun i => rfl) (fun a w => PiLp.ext fun i => rfl)
    (fun ξ w i => -(ξ (.inr 0) • (w i * imaginaryUnits 0)))
    (fun ξ w => PiLp.ext fun i => QuaternionicRepresentationFacts.circleQuaternionRepInfinitesimalActionEq ξ (toLpLinearMap w) i)
    (fun N hN => eq_zero_or_eq_full_of_fin_one N fun w hw => (hN w hw).1)

end QuaternionicInvariantSubspace

open QuaternionicInvariantSubspace in
theorem irreducibleOnSummands : IrreducibleOnSummands :=
  ⟨bifundamentalRep_isIrreducibleOn, bifundamentalDoubletFirstRep_isIrreducibleOn_projInl, bifundamentalDoubletFirstRep_isIrreducibleOn_projInr, bifundamentalDoubletSecondRep_isIrreducibleOn_projInl, bifundamentalDoubletSecondRep_isIrreducibleOn_projInr, bifundamentalTrifundamentalRep_isIrreducibleOn_projInl, bifundamentalTrifundamentalRep_isIrreducibleOn_projInr, trifundamentalRep_isIrreducibleOn, circleQuaternionRep_isIrreducibleOn⟩

instance instFactIrreducibleOnSummands : Fact IrreducibleOnSummands := ⟨irreducibleOnSummands⟩
end MonopoleEquations
