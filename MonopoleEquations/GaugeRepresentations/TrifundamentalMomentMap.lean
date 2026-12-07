import MonopoleEquations.GaugeRepresentations.UnitChargeBlocks
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentations
import MonopoleEquations.GaugeRepresentations.InfinitesimalActionIdentities
import MonopoleEquations.GaugeRepresentations.MomentMapFormula
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace BifundamentalSubrepresentations

theorem trifundamentalRep_isQuaternionicUnitary : trifundamentalRep.IsQuaternionicUnitary := (MatrixRepresentationCriterion.isMatrixRepresentation_trifundamentalHalfMatrix (r := 3) (s := 0) 0 1 2).ofMatrix_isQuaternionicUnitary

open RepresentationMatrixDeriv in
theorem trifundamentalRep_infinitesimalAction_apply (ξ : InfinitesimalGaugeAlgebra 3 0) (v : QuaternionInnerProductSpace (Fin 4)) (m : Fin 4) :
    trifundamentalRep.infinitesimalAction ξ v m = trifundamentalAction (ξ.spComponent 0) (ξ.spComponent 1) (ξ.spComponent 2) (fun n => v n) m := by
  have hM : DifferentiableAt ℝ (fun g : GaugeAmbientAlgebra 3 0 => trifundamentalHalfMatrix (g.1 0) (g.1 1) (g.1 2)) 1 :=
    (differentiable_trifundamentalHalfMatrix (differentiable_fst_apply 0) (differentiable_fst_apply 1) (differentiable_fst_apply 2)).differentiableAt
  have hD : HasDerivAt (fun t : ℝ => (fun g : GaugeAmbientAlgebra 3 0 => trifundamentalHalfMatrix (g.1 0) (g.1 1) (g.1 2))
      (1 + t • InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ)) (quaternionBlockDerivMatrix (ξ.spComponent 0) (ξ.spComponent 1) (ξ.spComponent 2)) 0 := by
    simp only [one_add_smul_toGaugeAlgebra_fst]; exact hasDerivAt_trifundamentalHalfMatrix _ _ _
  exact (infinitesimalAction_ofMatrix_apply _ hM ξ _ hD v m).trans (sum_mul_quaternionBlockDerivMatrix _ _ _ (star_spComponent ξ 0) (star_spComponent ξ 2) _ m)

theorem trifundamentalRep_momentMap_apply (v : QuaternionInnerProductSpace (Fin 4)) (k : Fin 3) (α : GaugeAlgebraBasisIndex 3 0) :
    trifundamentalRep.momentMap v k α = ∑ i, ⟪imaginaryUnits k * trifundamentalRep.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector α) v i, v i⟫ := MomentMapComponents.momentMap_ofMatrix _ v k α

open MomentMapComponents in
theorem trifundamentalRep_momentMap_eq (v : QuaternionInnerProductSpace (Fin 4)) (k j : Fin 3) :
    trifundamentalRep.momentMap v k (.inl (0, j)) = trifundamentalMomentFirst (fun m => v m) k j ∧
    trifundamentalRep.momentMap v k (.inl (1, j)) = trifundamentalMomentSecond (fun m => v m) k j ∧
    trifundamentalRep.momentMap v k (.inl (2, j)) = trifundamentalMomentThird (fun m => v m) k j := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [trifundamentalRep_momentMap_apply] <;> simp [trifundamentalRep_infinitesimalAction_apply, spComponent_basisVector_inl, sum_inner_trifundamentalAction_first, sum_inner_trifundamentalAction_second, sum_inner_trifundamentalAction_third]

end BifundamentalSubrepresentations
end MonopoleEquations
