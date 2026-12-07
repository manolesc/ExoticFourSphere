import MonopoleEquations.ConnectionsAndCurvature.QuaternionBasisIdentities
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace ConnectionCurvatureIdentities
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem isParallelBilinear_infinitesimalAction {P : QuaternionicRepresentation r s V} (h : P.IsQuaternionicUnitary) {sp : RealFourSpace → Fin 4 → ℍ} (U : Set RealFourSpace) (A : GaugePotential r s) :
    IsParallelBilinear U (adjointConnection A) (fun y k => P.quaternionMul (sp y k) + P.infinitesimalAction (A y k))
      (fun y k => P.quaternionMul (sp y k) + P.infinitesimalAction (A y k)) P.infinitesimalAction := fun x _ i ξ v => by
  simp only [adjointConnection, add_apply, map_add, h.infinitesimalAction_bracket, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.mul_apply, QuaternionicActionDerivative.infinitesimalAction_quaternionMul_apply h]
  abel

def selfDualComponentInclusion (a : Fin 3) : InfinitesimalGaugeAlgebra r s →L[ℝ] SelfDualTensor (InfinitesimalGaugeAlgebra r s) :=
  piLpCLM fun b => if b = a then ContinuousLinearMap.id ℝ (InfinitesimalGaugeAlgebra r s) else 0

def couplingScaledPolarizedMomentMap (P : QuaternionicRepresentation r s V) (t : GaugeFactor r s → ℝ) : V →L[ℝ] V →L[ℝ] SelfDualTensor (InfinitesimalGaugeAlgebra r s) :=
  ∑ a, (ContinuousLinearMap.compL ℝ V (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s)) (selfDualComponentInclusion a ∘L InfinitesimalGaugeAlgebra.couplingScale t)) ∘L P.polarizedMomentMap a

theorem couplingScaledPolarizedMomentMap_apply (P : QuaternionicRepresentation r s V) (t : GaugeFactor r s → ℝ) (v w : V) : couplingScaledPolarizedMomentMap P t v w = P.scaledMomentMap t v w := by
  refine PiLp.ext fun b => ?_
  simp [couplingScaledPolarizedMomentMap, selfDualComponentInclusion, QuaternionicRepresentation.scaledMomentMap, piLpCLM_apply]
  rw [Finset.sum_eq_single b (fun c _ hc => by simp [Ne.symm hc]) (by simp)]
  simp

theorem isParallelBilinear_couplingScaledPolarizedMomentMap {P : QuaternionicRepresentation r s V} (h : P.IsQuaternionicUnitary) (e : Frame) (U : Set RealFourSpace) (A : GaugePotential r s)
    (t : GaugeFactor r s → ℝ) : IsParallelBilinear U (P.positiveSpinorConnection e A) (P.positiveSpinorConnection e A) ((adjointConnection A).selfDualTensor e) (couplingScaledPolarizedMomentMap P t) :=
  fun x _ i v w => by
  simp only [couplingScaledPolarizedMomentMap_apply]
  refine PiLp.ext fun a => ?_
  have e1 := h.polarizedMomentMap_infinitesimalAction (A x i) a v w
  have e2 := h.polarizedMomentMap_quaternionMul_add_of_star_eq_neg (e.star_selfDualConnectionForm x i) a v w
  have hs : P.polarizedMomentMap a (P.positiveSpinorConnection e A x i v) w + P.polarizedMomentMap a v (P.positiveSpinorConnection e A x i w) =
      ∑ b, imCoords (e.selfDualConnectionForm x i * imaginaryUnits b - imaginaryUnits b * e.selfDualConnectionForm x i) a • P.polarizedMomentMap b v w +
        InfinitesimalGaugeAlgebra.bracket (A x i) (P.polarizedMomentMap a v w) := by
    simp only [QuaternionicRepresentation.positiveSpinorConnection, add_apply, map_add]
    rw [← e1, ← e2]; abel
  simp only [Connection.selfDualTensor, QuaternionicConnectionTensor.imaginaryTensor_apply, PiLp.add_apply, QuaternionicRepresentation.scaledMomentMap, PiLp.toLp_apply, adjointConnection]
  rw [← map_add (InfinitesimalGaugeAlgebra.couplingScale t), hs, map_add, map_sum]
  simp only [map_smul, InfinitesimalGaugeAlgebra.couplingScale_bracket]
  abel

def polarizedInnerAction (P : QuaternionicRepresentation r s V) : V →L[ℝ] V →L[ℝ] InfinitesimalGaugeAlgebra r s :=
  ∑ α : GaugeAlgebraBasisIndex r s, ((ContinuousLinearMap.smulRightL ℝ V (InfinitesimalGaugeAlgebra r s)).flip (InfinitesimalGaugeAlgebra.basisVector α)) ∘L
    innerSL ℝ ∘L P.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector α)

theorem polarizedInnerAction_apply (P : QuaternionicRepresentation r s V) (v w : V) : polarizedInnerAction P v w = P.infinitesimalActionDual v w := by
  have : polarizedInnerAction P v w = ∑ β, ⟪P.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector β) v, w⟫ • InfinitesimalGaugeAlgebra.basisVector β := by
    simp [polarizedInnerAction, -Fintype.sum_sum_type]; rfl
  rw [this]; refine PiLp.ext fun α => ?_; rw [GaugeAlgebraCoordinates.sum_smul_basisVector_apply]; rfl

theorem inner_infinitesimalActionDual (P : QuaternionicRepresentation r s V) (v w : V) (ζ : InfinitesimalGaugeAlgebra r s) : ⟪P.infinitesimalActionDual v w, ζ⟫ = ⟪P.infinitesimalAction ζ v, w⟫ := by
  conv_lhs => rw [GaugeAlgebraCoordinates.eq_sum_smul_basisVector ζ]
  conv_rhs => rw [GaugeAlgebraCoordinates.eq_sum_smul_basisVector ζ]
  simp only [inner_sum, real_inner_smul_right, GaugeAlgebraCoordinates.inner_basisVector, map_sum, map_smul,
    ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply,
    sum_inner, real_inner_smul_left]
  rfl

theorem isParallelBilinear_polarizedInnerAction {P : QuaternionicRepresentation r s V} (h : P.IsQuaternionicUnitary) (e : Frame) (U : Set RealFourSpace) (A : GaugePotential r s) :
    IsParallelBilinear U (P.positiveSpinorConnection e A) (P.positiveSpinorConnection e A) (adjointConnection A) (polarizedInnerAction P) := fun x _ i v w => by
  simp only [polarizedInnerAction_apply, adjointConnection]
  refine ext_inner_right ℝ fun ζ => ?_
  rw [inner_add_left, inner_infinitesimalActionDual, inner_infinitesimalActionDual, InfinitesimalGaugeAlgebra.inner_bracket_eq_neg_inner_bracket, inner_infinitesimalActionDual, h.infinitesimalAction_bracket]
  have k1 : ⟪P.infinitesimalAction ζ v, P.quaternionMul (e.selfDualConnectionForm x i) w⟫ = -⟪P.quaternionMul (e.selfDualConnectionForm x i) (P.infinitesimalAction ζ v), w⟫ := by
    rw [QuaternionicActionDerivative.inner_quaternionMul_eq_inner_star h, e.star_selfDualConnectionForm, map_neg, ContinuousLinearMap.neg_apply, inner_neg_left]
  have k2 : ⟪P.infinitesimalAction ζ v, P.infinitesimalAction (A x i) w⟫ = -⟪P.infinitesimalAction (A x i) (P.infinitesimalAction ζ v), w⟫ := by
    rw [h.inner_infinitesimalAction_eq_neg (A x i) (P.infinitesimalAction ζ v) w]; ring
  simp only [QuaternionicRepresentation.positiveSpinorConnection, add_apply, map_add, inner_add_left, inner_add_right,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply, QuaternionicActionDerivative.infinitesimalAction_quaternionMul_apply h,
    inner_sub_left, k1, k2]
  ring

def selfDualQuaternionActionMul (P : QuaternionicRepresentation r s V) : SelfDualTensor (InfinitesimalGaugeAlgebra r s) →L[ℝ] V →L[ℝ] V :=
  ∑ a, (ContinuousLinearMap.compL ℝ V V V (P.quaternionMul (imaginaryUnits a))) ∘L P.infinitesimalAction ∘L piLpProj (InfinitesimalGaugeAlgebra r s) a

theorem selfDualQuaternionActionMul_apply (P : QuaternionicRepresentation r s V) (w : SelfDualTensor (InfinitesimalGaugeAlgebra r s)) (v : V) :
    selfDualQuaternionActionMul P w v = ∑ a, P.quaternionMul (imaginaryUnits a) (P.infinitesimalAction (w a) v) := by simp [selfDualQuaternionActionMul]

theorem selfDualQuaternionActionMul_eq_imQuaternionTensorAction (P : QuaternionicRepresentation r s V) (w : SelfDualTensor (InfinitesimalGaugeAlgebra r s)) (v : V) :
    selfDualQuaternionActionMul P w v = P.imQuaternionTensorAction (fun a => w a) v := by
  rw [selfDualQuaternionActionMul_apply]; simp [QuaternionicRepresentation.imQuaternionTensorAction, ContinuousLinearMap.mul_apply]

theorem mul_imaginaryUnits_sub_eq_sum_imCoords {p : ℍ} (hp : star p = -p) (a : Fin 3) :
    p * imaginaryUnits a - imaginaryUnits a * p = ∑ b, imCoords (p * imaginaryUnits a - imaginaryUnits a * p) b • imaginaryUnits b := by
  rw [← imaginaryQuaternion_eq_sum, imaginaryQuaternion_imCoords]
  rw [star_sub, star_mul, star_mul, hp, star_imaginaryUnits]; noncomm_ring

theorem quaternionMul_imaginaryUnits_comm_of_star_eq_neg {P : QuaternionicRepresentation r s V} (h : P.IsQuaternionicUnitary) {p : ℍ} (hp : star p = -p) (a : Fin 3) (u : V) :
    P.quaternionMul p (P.quaternionMul (imaginaryUnits a) u) = P.quaternionMul (imaginaryUnits a) (P.quaternionMul p u) +
      ∑ b, imCoords (p * imaginaryUnits a - imaginaryUnits a * p) b • P.quaternionMul (imaginaryUnits b) u := by
  have d' : p * imaginaryUnits a = imaginaryUnits a * p + ∑ b, imCoords (p * imaginaryUnits a - imaginaryUnits a * p) b • imaginaryUnits b := by
    rw [← mul_imaginaryUnits_sub_eq_sum_imCoords hp a]; abel
  rw [quaternionMul_apply_quaternionMul h, quaternionMul_apply_quaternionMul h]
  conv_lhs => rw [d']
  rw [map_add, add_apply, map_sum]
  simp [map_smul]

theorem isParallelBilinear_selfDualQuaternionActionMul {P : QuaternionicRepresentation r s V} (h : P.IsQuaternionicUnitary) (e : Frame) (U : Set RealFourSpace) (A : GaugePotential r s) :
    IsParallelBilinear U ((adjointConnection A).selfDualTensor e) (P.positiveSpinorConnection e A) (P.positiveSpinorConnection e A) (selfDualQuaternionActionMul P) := fun x _ i w v => by
  have hsw : ∑ a, ∑ b, imCoords (e.selfDualConnectionForm x i * imaginaryUnits b - imaginaryUnits b * e.selfDualConnectionForm x i) a • P.quaternionMul (imaginaryUnits a) (P.infinitesimalAction (w b) v) =
      ∑ a, ∑ b, imCoords (e.selfDualConnectionForm x i * imaginaryUnits a - imaginaryUnits a * e.selfDualConnectionForm x i) b • P.quaternionMul (imaginaryUnits b) (P.infinitesimalAction (w a) v) :=
    Finset.sum_comm
  simp only [selfDualQuaternionActionMul_apply, Connection.selfDualTensor, QuaternionicConnectionTensor.imaginaryTensor_apply, adjointConnection, QuaternionicRepresentation.positiveSpinorConnection, add_apply, map_add,
    map_sum, map_smul, h.infinitesimalAction_bracket, ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply,
    QuaternionicActionDerivative.infinitesimalAction_quaternionMul_apply h, quaternionMul_imaginaryUnits_comm_of_star_eq_neg h (e.star_selfDualConnectionForm x i), Finset.sum_add_distrib, map_sub,
    Finset.sum_sub_distrib,
    ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply, hsw]
  abel

def cotangentSymbolMul (P : QuaternionicRepresentation r s V) : CotangentTensor (InfinitesimalGaugeAlgebra r s) →L[ℝ] V →L[ℝ] V :=
  ∑ j, (ContinuousLinearMap.compL ℝ V V V (P.symbol j)) ∘L P.infinitesimalAction ∘L piLpProj (InfinitesimalGaugeAlgebra r s) j

theorem cotangentSymbolMul_apply (P : QuaternionicRepresentation r s V) (a : CotangentTensor (InfinitesimalGaugeAlgebra r s)) (v : V) :
    cotangentSymbolMul P a v = ∑ j, P.symbol j (P.infinitesimalAction (a j) v) := by simp [cotangentSymbolMul]

theorem isParallelBilinear_cotangentSymbolMul (hF : TwoFormDecomposition) {P : QuaternionicRepresentation r s V} (h : P.IsQuaternionicUnitary) (e : Frame) (U : Set RealFourSpace) (A : GaugePotential r s) :
    IsParallelBilinear U ((adjointConnection A).cotangentTensor e) (P.positiveSpinorConnection e A) (P.negativeSpinorConnection e A) (cotangentSymbolMul P) := fun x _ i a v => by
  have hsw := sum_connectionCoeff_smul_swap e x i (fun k j => P.quaternionMul (star (quaternionBasis k)) (P.infinitesimalAction (a j) v))
  simp only at hsw
  simp only [cotangentSymbolMul_apply, QuaternionicRepresentation.symbol, Connection.cotangentTensor_apply, adjointConnection, QuaternionicRepresentation.positiveSpinorConnection, QuaternionicRepresentation.negativeSpinorConnection, add_apply, map_add,
    map_sub, map_sum, map_smul, h.infinitesimalAction_bracket, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.mul_apply, QuaternionicActionDerivative.infinitesimalAction_quaternionMul_apply h, quaternionMul_antiSelfDualConnectionForm_star_quaternionBasis hF h, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ContinuousLinearMap.coe_sum', Finset.sum_apply,
    ContinuousLinearMap.coe_smul', Pi.smul_apply, hsw]
  abel

end ConnectionCurvatureIdentities
end MonopoleEquations
