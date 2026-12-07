import MonopoleEquations.ProductDecompositionDegree.ThreeSummandIrreducibleDecomposition
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace ThreeSummandRepresentation
open UnitChargeBlockCriterion ActionKernel

theorem doublet_groupAction_mulSingle_one (z : ℂ) : jointTrifundamentalDoubletRep.groupAction (1, Pi.mulSingle 1 z) =
    (1 - 1) + z.re • 1 + z.im • jointTrifundamentalDoubletRep.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector (.inr 1)) := by
  have hA : jointTrifundamentalDoubletRep.groupAction (1, Pi.mulSingle 1 z) = QuaternionInnerProductSpace.rightMatrixAction (doubletMatrix 1 z) := by
    change QuaternionInnerProductSpace.rightMatrixAction _ = _
    simp [jointTrifundamentalDoubletRep, QuaternionicRepresentation.ofMatrix]
  ext1 v; refine PiLp.ext fun a => ?_
  have hr := jointTrifundamentalDoubletRep_infinitesimalAction_apply (InfinitesimalGaugeAlgebra.basisVector (.inr 1)) v a
  simp only [spComponent_basisVector_inr_eq_zero, basisVector_inr_apply_inr, doubletAction_zero_eq_smul_sum] at hr
  rw [hA, QuaternionInnerProductSpace.rightMatrixAction_apply, sum_mul_doubletMatrix_one]
  simp [hr]

theorem isUnitChargeBlock_doublet : jointTrifundamentalDoubletRep.IsUnitChargeBlock 1 1 :=
  isUnitChargeBlock_of_phase jointTrifundamentalDoubletRep jointTrifundamentalDoubletRep_isQuaternionicUnitary 1 1 (one_mul 1) (fun v w => rfl) (fun a => by rw [one_mul, mul_one])
    (fun g => by rw [one_mul, mul_one]) doublet_groupAction_mulSingle_one

theorem doublet_groupAction_centralElement (e : Fin 3 → ℝ) (z : Fin 2 → ℂ) :
    jointTrifundamentalDoubletRep.groupAction (centralElement e z) = (e 0 * (z 1).re) • 1 + (e 0 * (z 1).im) • jointTrifundamentalDoubletRep.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector (.inr 1)) := by
  ext1 v; refine PiLp.ext fun a => ?_
  have hr := jointTrifundamentalDoubletRep_infinitesimalAction_apply (InfinitesimalGaugeAlgebra.basisVector (.inr 1)) v a
  simp only [spComponent_basisVector_inr_eq_zero, basisVector_inr_apply_inr, doubletAction_zero_eq_smul_sum] at hr
  have h1 : jointTrifundamentalDoubletRep.groupAction (centralElement e z) v a = ∑ b, v b * doubletMatrix (e 0 : ℍ) (z 1) a b := rfl
  rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply,
    PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, h1, hr]
  fin_cases a <;> simp [doubletMatrix, complexMulMatrix, Fin.sum_univ_two, Quaternion.star_coe, mul_smul_comm,
    Quaternion.mul_coe_eq_smul, smul_smul] <;> module

def sp1PartAction : GaugeAmbientAlgebra 3 1 →L[ℝ] QuaternionInnerProductSpace (Fin 2) →L[ℝ] QuaternionInnerProductSpace (Fin 2) := LinearMap.toContinuousLinearMap
  { toFun := fun h => QuaternionInnerProductSpace.rightMatrixAction (doubletMatrix (h.1 0) 1)
    map_add' := fun x y => by
      ext1 v; ext1 a; simp [QuaternionInnerProductSpace.rightMatrixAction_apply, doubletMatrix, add_smul, mul_add, Finset.sum_add_distrib]
    map_smul' := fun c x => by
      ext1 v; ext1 a
      simp only [QuaternionInnerProductSpace.rightMatrixAction_apply, doubletMatrix, Prod.smul_fst, Pi.smul_apply, star_smul, star_trivial,
        ContinuousLinearMap.coe_smul', PiLp.smul_apply, Finset.smul_sum, RingHom.id_apply]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Quaternion.star_smul, smul_comm (complexMulMatrix 1 a b) c, mul_smul_comm] }

theorem isSplitWithCircleFactor : IsSplitWithCircleFactor bifundamentalTrifundamentalDoubletRep bifundamentalTrifundamentalRep ![0] firstSummandInclusion firstSummandProjection jointTrifundamentalDoubletRep inclDoublet projDoublet 1 where
  isQuaternionicUnitary := ⟨bifundamentalTrifundamentalDoubletRep_isQuaternionicUnitary, QuaternionicRepresentationFacts.bifundamentalTrifundamentalRepIsQuaternionicUnitary, jointTrifundamentalDoubletRep_isQuaternionicUnitary⟩
  isSubrepresentation_base := isSubrepresentation_bifundamentalTrifundamentalRep
  isSubrepresentation_complement := isSubrepresentation_jointTrifundamentalDoublet
  incl_proj_add_incl_proj_eq := firstSummandInclusion_add_inclDoublet
  proj_incl_complement_eq_zero := firstSummandProjection_inclDoublet
  circleIndex_isCompl_range := by
    refine ⟨fun ⟨a, ha⟩ => ?_, fun b => ?_⟩
    · fin_cases a; simp at ha
    · fin_cases b
      · right; exact ⟨0, rfl⟩
      · left; rfl
  infinitesimalAction_circle_sq_eq_neg_one := by simpa using isUnitChargeBlock_doublet.basisVector_mul_self_eq_neg_proj
  groupAction_commute_circleGenerator g := (isUnitChargeBlock_doublet.basisVector_commute_groupAction g).symm
  groupAction_eq_scalar_of_adjointAction_eq_one g hg hAd := by
    obtain ⟨-, hc⟩ := QuaternionicRepresentationFacts.unitaryCentreAndAdjointKernel 3 2 g hg
    obtain ⟨e, z, -, -, rfl⟩ := ((QuaternionicRepresentationFacts.unitaryCentreAndAdjointKernel 3 2 g hg).1).1 (hc.1 hAd)
    exact ⟨_, _, doublet_groupAction_centralElement e z⟩
  exists_groupAction_eq_restrict := ⟨sp1PartAction, fun g hg => by
    show QuaternionInnerProductSpace.rightMatrixAction (doubletMatrix (g.1 0) (g.2 1)) = QuaternionInnerProductSpace.rightMatrixAction (doubletMatrix (g.1 0) 1)
    rw [hg]⟩

theorem conjImMatrix_neg_one (k l : Fin 3) : conjImMatrix (-1) k l = if k = l then 1 else 0 := by
  simpa using conjImMatrix_ofReal (-1) k l
theorem leftRightMulMatrix_neg_one_neg_one (m n : Fin 4) : leftRightMulMatrix (-1) (-1) m n = if m = n then 1 else 0 := by
  simpa using leftRightMulMatrix_ofReal (-1) (-1) m n

end ThreeSummandRepresentation
end MonopoleEquations
