import MonopoleEquations.BundlePairOrientation.OrientationSignProperties
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
import MonopoleEquations.BundlePairOrientation.TrifundamentalAction
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations.SpinorPairIsomorphism
open UnitChargeBlockCriterion

theorem infinitesimalAction_inl_eq_bifundamentalAction (ξ : InfinitesimalGaugeAlgebra 3 1) (v : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 4)) (i : BifundamentalIndex) :
    bifundamentalTrifundamentalRep.infinitesimalAction ξ v (.inl i) = bifundamentalAction (ξ.spComponent 0) (ξ.spComponent 1) (ξ (.inr 0)) (fun j => v (.inl j)) i :=
  (QuaternionicRepresentationFacts.bifundamentalTrifundamentalRepInfinitesimalActionEq ξ v).1 i

theorem infinitesimalAction_inr_eq_trifundamentalAction (ξ : InfinitesimalGaugeAlgebra 3 1) (v : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 4)) (m : Fin 4) :
    bifundamentalTrifundamentalRep.infinitesimalAction ξ v (.inr m) = trifundamentalAction (ξ.spComponent 0) (ξ.spComponent 1) (ξ.spComponent 2) (fun n => v (.inr n)) m :=
  (QuaternionicRepresentationFacts.bifundamentalTrifundamentalRepInfinitesimalActionEq ξ v).2 m

theorem isUnitChargeBlock_projInl : bifundamentalTrifundamentalRep.IsUnitChargeBlock 0 QuaternionInnerProductSpace.projInl := QuaternionicRepresentationFacts.repsHaveUnitChargeBlocks.2.2.2.2.2.1

theorem projInr_eq_one_sub_projInl : (QuaternionInnerProductSpace.projInr : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 4) →L[ℝ] _) = 1 - QuaternionInnerProductSpace.projInl := eq_sub_of_add_eq' projInl_add_projInr

def GeneratorSqEqNegNormSq (s : ℕ) (j : Fin 3) : Prop := ∀ w : ℍ, w.re = 0 → ∀ (u : Fin 4 → ℍ) (m : Fin 4),
  trifundamentalAction ((InfinitesimalGaugeAlgebra.single j w : InfinitesimalGaugeAlgebra 3 s).spComponent 0) ((InfinitesimalGaugeAlgebra.single j w : InfinitesimalGaugeAlgebra 3 s).spComponent 1) ((InfinitesimalGaugeAlgebra.single j w : InfinitesimalGaugeAlgebra 3 s).spComponent 2)
    (fun n => trifundamentalAction ((InfinitesimalGaugeAlgebra.single j w : InfinitesimalGaugeAlgebra 3 s).spComponent 0) ((InfinitesimalGaugeAlgebra.single j w : InfinitesimalGaugeAlgebra 3 s).spComponent 1)
      ((InfinitesimalGaugeAlgebra.single j w : InfinitesimalGaugeAlgebra 3 s).spComponent 2) u n) m = -(‖w‖ ^ 2 • u m)

theorem generatorSqEqNegNormSq_zero (s : ℕ) : GeneratorSqEqNegNormSq s 0 := fun w hw u m => by
  simp only [spComponent_single _ _ (star_eq_neg_of_re_eq_zero hw)]
  simpa [Pi.single_apply] using trifundamentalAction_first_twice_of_re_eq_zero hw u m

theorem generatorSqEqNegNormSq_one (s : ℕ) : GeneratorSqEqNegNormSq s 1 := fun w hw u m => by
  simp only [spComponent_single _ _ (star_eq_neg_of_re_eq_zero hw)]
  simpa [Pi.single_apply] using trifundamentalAction_second_twice_of_re_eq_zero hw u m

theorem isDoubletProjection_projInr_of_generatorSqEqNegNormSq {j : Fin 3} (hj : GeneratorSqEqNegNormSq 1 j) : bifundamentalTrifundamentalRep.IsDoubletProjection j QuaternionInnerProductSpace.projInr where
  idempotent := by
    rw [projInr_eq_one_sub_projInl, sub_mul, one_mul, mul_sub, mul_one, isUnitChargeBlock_projInl.proj_mul_proj, sub_self, sub_zero]
  commute_quaternionMul a := by rw [projInr_eq_one_sub_projInl]; exact ((Commute.one_left _).sub_left (isUnitChargeBlock_projInl.commute_quaternionMul a : Commute _ _)).eq
  commute_groupAction g := by rw [projInr_eq_one_sub_projInl]; exact ((Commute.one_left _).sub_left (isUnitChargeBlock_projInl.commute_groupAction g : Commute _ _)).eq
  infinitesimalAction_sq_mul_eq_neg_norm_sq w hw := by
    ext1 v
    refine ext_inl_inr (fun i => ?_) (fun m => ?_)
    · simp [infinitesimalAction_inl_eq_bifundamentalAction, projInr_apply_inl, bifundamentalAction]
    · simp only [ContinuousLinearMap.mul_apply, infinitesimalAction_inr_eq_trifundamentalAction, projInr_inr]
      rw [hj w hw]
      simp [projInr_inr]

theorem isDoubletProjection_zero_projInr : bifundamentalTrifundamentalRep.IsDoubletProjection 0 QuaternionInnerProductSpace.projInr := isDoubletProjection_projInr_of_generatorSqEqNegNormSq (generatorSqEqNegNormSq_zero 1)
theorem isDoubletProjection_one_projInr : bifundamentalTrifundamentalRep.IsDoubletProjection 1 QuaternionInnerProductSpace.projInr := isDoubletProjection_projInr_of_generatorSqEqNegNormSq (generatorSqEqNegNormSq_one 1)

theorem trifundamentalRep_isDoubletProjection_of_sq {j : Fin 3} (hj : GeneratorSqEqNegNormSq 0 j) : trifundamentalRep.IsDoubletProjection j 1 where
  idempotent := one_mul 1
  commute_quaternionMul a := by rw [one_mul, mul_one]
  commute_groupAction g := by rw [one_mul, mul_one]
  infinitesimalAction_sq_mul_eq_neg_norm_sq w hw := by
    ext1 v
    refine PiLp.ext fun m => ?_
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.one_apply, BifundamentalSubrepresentations.trifundamentalRep_infinitesimalAction_apply]
    rw [hj w hw]
    simp

theorem trifundamentalRep_isDoubletProjection_zero : trifundamentalRep.IsDoubletProjection 0 1 := trifundamentalRep_isDoubletProjection_of_sq (generatorSqEqNegNormSq_zero 0)
theorem trifundamentalRep_isDoubletProjection_one : trifundamentalRep.IsDoubletProjection 1 1 := trifundamentalRep_isDoubletProjection_of_sq (generatorSqEqNegNormSq_one 0)

theorem circleQuaternionRep_groupAction_mulSingle (z : ℂ) : circleQuaternionRep.groupAction (1, Pi.mulSingle 0 z) =
    (1 - 1) + z.re • 1 + z.im • circleQuaternionRep.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector (.inr 0)) := by
  ext1 v
  refine PiLp.ext fun i => ?_
  have hr := QuaternionicRepresentationFacts.circleQuaternionRepInfinitesimalActionEq (InfinitesimalGaugeAlgebra.basisVector (.inr 0)) v i
  simp only [basisVector_inr_apply_inr, if_true] at hr
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  change (QuaternionInnerProductSpace.rightMatrixAction _ v) 0 = _
  rw [QuaternionInnerProductSpace.rightMatrixAction_apply]
  ext <;> simp [hr, imaginaryUnits] <;> ring

theorem circleQuaternionRep_isUnitChargeBlock : circleQuaternionRep.IsUnitChargeBlock 0 1 :=
  isUnitChargeBlock_of_phase circleQuaternionRep QuaternionicRepresentationFacts.circleQuaternionRepIsQuaternionicUnitary 0 1 (one_mul 1) (fun _ _ => rfl)
    (fun _ => by rw [one_mul, mul_one]) (fun _ => by rw [one_mul, mul_one]) circleQuaternionRep_groupAction_mulSingle

theorem bifundamentalTrifundamentalRep_phase_mul_projInr (z : ℂ) : bifundamentalTrifundamentalRep.groupAction (1, Pi.mulSingle 0 z) * QuaternionInnerProductSpace.projInr = QuaternionInnerProductSpace.projInr := by
  have hp := isUnitChargeBlock_projInl.proj_mul_proj
  have hJ := isUnitChargeBlock_projInl.basisVector_mul_proj
  have e1 : QuaternionInnerProductSpace.projInl * (1 - QuaternionInnerProductSpace.projInl) = (0 : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 4) →L[ℝ] _) := by
    rw [mul_sub, mul_one, hp, sub_self]
  have e2 : bifundamentalTrifundamentalRep.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector (.inr 0)) * (1 - QuaternionInnerProductSpace.projInl) = 0 := by rw [mul_sub, mul_one, hJ, sub_self]
  have e3 : (1 - QuaternionInnerProductSpace.projInl) * (1 - QuaternionInnerProductSpace.projInl) = (1 - QuaternionInnerProductSpace.projInl : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 4) →L[ℝ] _) := by
    rw [sub_mul, one_mul, e1, sub_zero]
  rw [isUnitChargeBlock_projInl.groupAction_mulSingle_eq, projInr_eq_one_sub_projInl, add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, e1, e2, e3, smul_zero,
    smul_zero, add_zero, add_zero]

theorem gaugeAmbientAlgebra_three_one_eq_mulSingle_mul (h : GaugeAmbientAlgebra 3 1) : h = GaugeAmbientAlgebra.mulSingle 0 (h.1 0) * GaugeAmbientAlgebra.mulSingle 1 (h.1 1) * GaugeAmbientAlgebra.mulSingle 2 (h.1 2) *
    ((1 : Fin 3 → ℍ), Pi.mulSingle 0 (h.2 0)) := by
  refine Prod.ext (funext fun i => ?_) (funext fun b => ?_)
  · fin_cases i <;> simp [GaugeAmbientAlgebra.mulSingle]
  · fin_cases b; simp [GaugeAmbientAlgebra.mulSingle]

theorem gaugeAmbientAlgebra_three_zero_eq_mulSingle_mul (h : GaugeAmbientAlgebra 3 0) : h = GaugeAmbientAlgebra.mulSingle 0 (h.1 0) * GaugeAmbientAlgebra.mulSingle 1 (h.1 1) * GaugeAmbientAlgebra.mulSingle 2 (h.1 2) := by
  refine Prod.ext (funext fun i => ?_) (funext fun b => b.elim0)
  fin_cases i <;> simp [GaugeAmbientAlgebra.mulSingle]

theorem bifundamentalTrifundamentalRep_groupAction_mul_projInr (h : GaugeAmbientAlgebra 3 1) : bifundamentalTrifundamentalRep.groupAction h * QuaternionInnerProductSpace.projInr = bifundamentalTrifundamentalRep.groupAction (GaugeAmbientAlgebra.mulSingle 0 (h.1 0)) *
    bifundamentalTrifundamentalRep.groupAction (GaugeAmbientAlgebra.mulSingle 1 (h.1 1)) * bifundamentalTrifundamentalRep.groupAction (GaugeAmbientAlgebra.mulSingle 2 (h.1 2)) * QuaternionInnerProductSpace.projInr := by
  have hv := QuaternionicRepresentationFacts.bifundamentalTrifundamentalRepIsQuaternionicUnitary
  conv_lhs => rw [gaugeAmbientAlgebra_three_one_eq_mulSingle_mul h]
  rw [hv.groupAction_mul, hv.groupAction_mul, hv.groupAction_mul, mul_assoc _ (bifundamentalTrifundamentalRep.groupAction _) QuaternionInnerProductSpace.projInr, bifundamentalTrifundamentalRep_phase_mul_projInr]

theorem trifundamentalRep_groupAction_eq_mul_mulSingle (h : GaugeAmbientAlgebra 3 0) : trifundamentalRep.groupAction h = trifundamentalRep.groupAction (GaugeAmbientAlgebra.mulSingle 0 (h.1 0)) *
    trifundamentalRep.groupAction (GaugeAmbientAlgebra.mulSingle 1 (h.1 1)) * trifundamentalRep.groupAction (GaugeAmbientAlgebra.mulSingle 2 (h.1 2)) := by
  have hv := QuaternionicRepresentationFacts.trifundamentalRepValidAndMomentNormSq.1
  conv_lhs => rw [gaugeAmbientAlgebra_three_zero_eq_mulSingle_mul h]
  rw [hv.groupAction_mul, hv.groupAction_mul]

end MonopoleEquations.SpinorPairIsomorphism
