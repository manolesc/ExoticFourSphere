import MonopoleEquations.APrioriEstimates.UnitaryGaugeSolution
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentation
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations.TwistedChiralOperatorSquare
open MonopoleEquations

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}

theorem sum_adjointSymbol_sum_symbol (hP : P.IsQuaternionicUnitary) (C : Fin 4 → Fin 4 → V) :
    ∑ j, P.adjointSymbol j (∑ i, P.symbol i (C j i)) = ∑ i, C i i -
      (P.quaternionMul (imaginaryUnits 0) (C 0 1 - C 1 0 + (C 2 3 - C 3 2)) + P.quaternionMul (imaginaryUnits 1) (C 0 2 - C 2 0 + (C 3 1 - C 1 3)) +
        P.quaternionMul (imaginaryUnits 2) (C 0 3 - C 3 0 + (C 1 2 - C 2 1))) := by
  have key : ∀ j i v, P.adjointSymbol j (P.symbol i v) = P.quaternionMul (quaternionBasis j * star (quaternionBasis i)) v := by
    intro j i v; simp [QuaternionicRepresentation.adjointSymbol, QuaternionicRepresentation.symbol, hP.quaternionMul_mul]
  have h1 : ∀ j, quaternionBasis j * star (quaternionBasis j) = 1 := by
    intro j; fin_cases j <;> ext <;> simp [quaternionBasis]
  have t01 : quaternionBasis 0 * star (quaternionBasis 1) = -imaginaryUnits 0 := by ext <;> simp [quaternionBasis, imaginaryUnits]
  have t02 : quaternionBasis 0 * star (quaternionBasis 2) = -imaginaryUnits 1 := by ext <;> simp [quaternionBasis, imaginaryUnits]
  have t03 : quaternionBasis 0 * star (quaternionBasis 3) = -imaginaryUnits 2 := by ext <;> simp [quaternionBasis, imaginaryUnits]
  have t10 : quaternionBasis 1 * star (quaternionBasis 0) = imaginaryUnits 0 := by ext <;> simp [quaternionBasis, imaginaryUnits]
  have t12 : quaternionBasis 1 * star (quaternionBasis 2) = -imaginaryUnits 2 := by ext <;> simp [quaternionBasis, imaginaryUnits]
  have t13 : quaternionBasis 1 * star (quaternionBasis 3) = imaginaryUnits 1 := by ext <;> simp [quaternionBasis, imaginaryUnits]
  have t20 : quaternionBasis 2 * star (quaternionBasis 0) = imaginaryUnits 1 := by ext <;> simp [quaternionBasis, imaginaryUnits]
  have t21 : quaternionBasis 2 * star (quaternionBasis 1) = imaginaryUnits 2 := by ext <;> simp [quaternionBasis, imaginaryUnits]
  have t23 : quaternionBasis 2 * star (quaternionBasis 3) = -imaginaryUnits 0 := by ext <;> simp [quaternionBasis, imaginaryUnits]
  have t30 : quaternionBasis 3 * star (quaternionBasis 0) = imaginaryUnits 2 := by ext <;> simp [quaternionBasis, imaginaryUnits]
  have t31 : quaternionBasis 3 * star (quaternionBasis 1) = -imaginaryUnits 1 := by ext <;> simp [quaternionBasis, imaginaryUnits]
  have t32 : quaternionBasis 3 * star (quaternionBasis 2) = imaginaryUnits 0 := by ext <;> simp [quaternionBasis, imaginaryUnits]
  simp only [map_sum, key, Fin.sum_univ_four, h1, hP.quaternionMul_one, t01, t02, t03, t10, t12, t13, t20, t21,
    t23, t30, t31, t32, map_neg, map_add, map_sub, ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.one_apply]
  abel

theorem twistedConnection_apply_eq_add (e : Frame) (A : GaugePotential r s) (θ : RealFourSpace → RealFourSpace) (x : RealFourSpace) (j : Fin 4) :
    P.twistedConnection e A θ x j = P.positiveSpinorConnection e A x j + P.quaternionMul (θ x j • imaginaryUnits 0 - e.connectionFormJKPart x j) := by
  have hk : e.connectionFormJKPart x j = e.selfDualConnectionForm x j - e.connectionFormICoeff x j • imaginaryUnits 0 := rfl
  simp only [QuaternionicRepresentation.twistedConnection, QuaternionicRepresentation.positiveSpinorConnection, hk, map_sub, map_smul, add_smul]
  abel

theorem tensorAction_twistedConnection_eq (e : Frame) (A : GaugePotential r s) (θ : RealFourSpace → RealFourSpace) (x : RealFourSpace) (j : Fin 4) (w : CotangentTensor V) :
    (P.twistedConnection e A θ).cotangentTensor e x j w = (P.positiveSpinorConnection e A).cotangentTensor e x j w +
      WithLp.toLp 2 fun l => P.quaternionMul (θ x j • imaginaryUnits 0 - e.connectionFormJKPart x j) (w l) := by
  ext l
  simp only [Connection.cotangentTensor_apply, twistedConnection_apply_eq_add, ContinuousLinearMap.add_apply, PiLp.add_apply]
  simp
  abel

end MonopoleEquations.TwistedChiralOperatorSquare
