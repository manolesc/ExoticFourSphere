import MonopoleEquations.RoundFourSphere.ClutchedBundleStatements

noncomputable section
namespace MonopoleEquations

theorem zeroRepresentation_isQuaternionicUnitary (r s : ℕ) : (zeroRepresentation r s).IsQuaternionicUnitary where
  quaternionMul_one := ContinuousLinearMap.ext fun _ => Subsingleton.elim _ _
  quaternionMul_mul _ _ := ContinuousLinearMap.ext fun _ => Subsingleton.elim _ _
  inner_quaternionMul_left _ v w := by rw [Subsingleton.elim v 0]; simp
  contDiff_groupAction := contDiff_const
  groupAction_one := ContinuousLinearMap.ext fun _ => Subsingleton.elim _ _
  groupAction_mul _ _ := ContinuousLinearMap.ext fun _ => Subsingleton.elim _ _
  inner_groupAction_left _ v w := by rw [Subsingleton.elim v 0]; simp
  groupAction_commute_quaternionMul _ _ := ContinuousLinearMap.ext fun _ => Subsingleton.elim _ _

end MonopoleEquations
