import MonopoleEquations.WeightedAnalysis.NegationSymmetryIntertwining
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex FibreNegationSymmetry

theorem fieldComponentProperties_holds : FieldComponentProperties := by
  obtain ⟨p5, p6, p7, p8, p9, p10, p11, p12⟩ := deformationTarget_inner_eq_add_and_incl_proj_relations
  obtain ⟨s1, s2, s3, s4⟩ := deformationNegationSymmetry_comm_proj_incl
  obtain ⟨l1, l2, l3⟩ := exists_continuousLinear_diagonal_infinitesimalAction
  obtain ⟨c1, c2, c3⟩ := fibreConj_contDiff_fibreCommutator_bilinear
  obtain ⟨a1, a2, a3, a4⟩ := fibreNegationSymmetry_map_mul_star_involutive
  obtain ⟨r1, r2, r3⟩ := actOnConfig_actOnEquation_apply_gaugeToFibreAlgebra
  exact ⟨fun a φ i => ⟨rfl, rfl⟩, fun u => fieldSpace_ext (fun _ => rfl) rfl, fieldSpace_inner, equationSpace_inner,
    p5, p6, p7, p8, p9, p10, p11, p12, s1, s2, s3, s4, fieldNegationSymmetry_eq, equationNegationSymmetry_components, positiveAction_negationLift, diagonal_comm_negationSymmetry_isAdjointPair_mul, fieldDiagonal_one_and_equationDiagonal_one.1, fieldDiagonal_one_and_equationDiagonal_one.2,
    l1, l2, l3, couplingScale_comm_negationSymmetry_bracket_adjointAction, c1, c2, c3, a1, a2, a3, a4, fibreNegationSymmetry_parts_intertwine, fun τ => ⟨fibreTensorNegationSymmetry_snd τ, fibreTensorNegationSymmetry_fst τ⟩, r1, r2, r3⟩

instance instFactFieldComponentProperties : Fact FieldComponentProperties := ⟨fieldComponentProperties_holds⟩

end MonopoleEquations
