import MonopoleEquations.ConnectionsAndCurvature.PrincipalSymbolCodifferentialEquivariance
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations.SymbolEquivarianceCoefficients
open MonopoleEquations

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}

theorem star_mul_self_components_of_mem_unitary {k : SpinGaugeMonoid r s} (hk : k ∈ unitary (SpinGaugeMonoid r s)) :
    star k.1 * k.1 = 1 ∧ star k.2.1 * k.2.1 = 1 ∧ k.2.2 ∈ unitary (GaugeAmbientAlgebra r s) := by
  rw [Unitary.mem_iff] at hk
  obtain ⟨h1, h2⟩ := hk
  exact ⟨congrArg Prod.fst h1, congrArg (fun x => x.2.1) h1,
    Unitary.mem_iff.2 ⟨congrArg (fun x => x.2.2) h1, congrArg (fun x => x.2.2) h2⟩⟩

theorem quaternionMul_quaternionMul (h : P.IsQuaternionicUnitary) (a b : ℍ) (v : V) : P.quaternionMul a (P.quaternionMul b v) = P.quaternionMul (a * b) v := by
  rw [h.quaternionMul_mul]; rfl

theorem groupAction_quaternionMul (h : P.IsQuaternionicUnitary) (g : GaugeAmbientAlgebra r s) (a : ℍ) (v : V) : P.groupAction g (P.quaternionMul a v) = P.quaternionMul a (P.groupAction g v) :=
  congrArg (fun L => L v) (h.groupAction_commute_quaternionMul g a)

theorem sum_leftRightMulMatrix_smul_quaternionMul_star (p q : ℍ) (j : Fin 4) (v : V) :
    ∑ i, leftRightMulMatrix (star p) (star q) j i • P.quaternionMul (star (quaternionBasis i)) v = P.quaternionMul (star (p * quaternionBasis j * star q)) v := by
  rw [← sum_leftRightMulMatrix_smul_star_quaternionBasis]; simp [map_sum, map_smul]

theorem sum_leftRightMulMatrix_smul_quaternionMul (p q : ℍ) (j : Fin 4) (v : V) :
    ∑ i, leftRightMulMatrix (star p) (star q) j i • P.quaternionMul (quaternionBasis i) v = P.quaternionMul (p * quaternionBasis j * star q) v := by
  rw [← sum_leftRightMulMatrix_smul_quaternionBasis]; simp [map_sum, map_smul]

theorem sum_leftRightMulMatrix_smul_star_quaternionMul_groupAction (h : P.IsQuaternionicUnitary) {p q : ℍ} (hp : star p * p = 1) (g : GaugeAmbientAlgebra r s) (j : Fin 4) (Z : V) :
    ∑ i, leftRightMulMatrix (star p) (star q) j i • P.quaternionMul (star (quaternionBasis i)) (P.quaternionMul p (P.groupAction g Z)) =
      P.quaternionMul q (P.groupAction g (P.quaternionMul (star (quaternionBasis j)) Z)) := by
  rw [sum_leftRightMulMatrix_smul_quaternionMul_star, quaternionMul_quaternionMul h, groupAction_quaternionMul h, quaternionMul_quaternionMul h]
  congr 1
  simp only [star_mul, star_star, mul_assoc, hp, mul_one]

theorem sum_leftRightMulMatrix_smul_quaternionMul_groupAction (h : P.IsQuaternionicUnitary) {p q : ℍ} (hq : star q * q = 1) (g : GaugeAmbientAlgebra r s) (j : Fin 4) (Z : V) :
    ∑ i, leftRightMulMatrix (star p) (star q) j i • P.quaternionMul (quaternionBasis i) (P.quaternionMul q (P.groupAction g Z)) =
      P.quaternionMul p (P.groupAction g (P.quaternionMul (quaternionBasis j) Z)) := by
  rw [sum_leftRightMulMatrix_smul_quaternionMul, quaternionMul_quaternionMul h, groupAction_quaternionMul h, quaternionMul_quaternionMul h]
  congr 1
  simp only [mul_assoc, hq, mul_one]

theorem principalSymbol_symbol_comp_cotangentTensorMap (h : P.IsQuaternionicUnitary) {k : SpinGaugeMonoid r s} (hk : k ∈ unitary (SpinGaugeMonoid r s)) :
    principalSymbol P.symbol ∘L pullbackTensorMap (leftRightMulCLM (star k.1) (star k.2.1)) (P.positiveAction k) = P.negativeAction k ∘L principalSymbol P.symbol := by
  ext1 w
  simp only [ContinuousLinearMap.comp_apply, principalSymbol_apply, cotangentTensorMap_apply, leftRightMulCLM_single, map_sum, map_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [QuaternionicRepresentation.symbol, QuaternionicRepresentation.positiveAction, QuaternionicRepresentation.negativeAction, ContinuousLinearMap.mul_apply]
  exact sum_leftRightMulMatrix_smul_star_quaternionMul_groupAction h (star_mul_self_components_of_mem_unitary hk).1 _ j _

theorem principalSymbol_adjointSymbol_comp_cotangentTensorMap (h : P.IsQuaternionicUnitary) {k : SpinGaugeMonoid r s} (hk : k ∈ unitary (SpinGaugeMonoid r s)) :
    principalSymbol P.adjointSymbol ∘L pullbackTensorMap (leftRightMulCLM (star k.1) (star k.2.1)) (P.negativeAction k) = P.positiveAction k ∘L principalSymbol P.adjointSymbol := by
  ext1 w
  simp only [ContinuousLinearMap.comp_apply, principalSymbol_apply, cotangentTensorMap_apply, leftRightMulCLM_single, map_sum, map_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [QuaternionicRepresentation.adjointSymbol, QuaternionicRepresentation.positiveAction, QuaternionicRepresentation.negativeAction, ContinuousLinearMap.mul_apply]
  exact sum_leftRightMulMatrix_smul_quaternionMul_groupAction h (star_mul_self_components_of_mem_unitary hk).2.1 _ j _

theorem inner_infinitesimalActionDual (v w : V) (ξ : InfinitesimalGaugeAlgebra r s) : ⟪P.infinitesimalActionDual v w, ξ⟫ = ⟪P.infinitesimalAction ξ v, w⟫ := by
  conv_rhs => rw [GaugeAlgebraCoordinates.eq_sum_smul_basisVector ξ]
  conv_lhs => rw [GaugeAlgebraCoordinates.eq_sum_smul_basisVector ξ]
  simp only [inner_sum, inner_smul_right, map_sum, map_smul, ContinuousLinearMap.coe_sum',
    Finset.sum_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply, sum_inner, inner_smul_left,
    GaugeAlgebraCoordinates.inner_basisVector]
  rfl

theorem infinitesimalAction_adjointAction_groupAction (h : P.IsQuaternionicUnitary) {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) (ξ : InfinitesimalGaugeAlgebra r s) (v : V) :
    P.infinitesimalAction (InfinitesimalGaugeAlgebra.adjointAction g ξ) (P.groupAction g v) = P.groupAction g (P.infinitesimalAction ξ v) :=
  (congrArg (fun L => L v) (h.groupAction_mul_infinitesimalAction hg ξ)).symm

theorem infinitesimalActionDual_quaternionMul_groupAction (h : P.IsQuaternionicUnitary) {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) {p : ℍ} (hp : ‖p‖ = 1)
    (v w : V) : P.infinitesimalActionDual (P.quaternionMul p (P.groupAction g v)) (P.quaternionMul p (P.groupAction g w)) = InfinitesimalGaugeAlgebra.adjointAction g (P.infinitesimalActionDual v w) := by
  refine ext_inner_right ℝ fun ξ => ?_
  have hAd : InfinitesimalGaugeAlgebra.adjointAction g (InfinitesimalGaugeAlgebra.adjointAction (star g) ξ) = ξ := by
    rw [← ContinuousLinearMap.mul_apply, ← InfinitesimalGaugeAlgebra.adjointAction_mul, Unitary.mul_star_self_of_mem hg, InfinitesimalGaugeAlgebra.adjointAction_one]; rfl
  have e1 : P.infinitesimalAction ξ (P.groupAction g v) = P.groupAction g (P.infinitesimalAction (InfinitesimalGaugeAlgebra.adjointAction (star g) ξ) v) := by
    rw [← infinitesimalAction_adjointAction_groupAction h hg, hAd]
  rw [inner_infinitesimalActionDual, InfinitesimalGaugeAlgebra.inner_adjointAction_eq_inner_star, inner_infinitesimalActionDual, QuaternionicActionDerivative.infinitesimalAction_quaternionMul_apply h, h.inner_quaternionMul_quaternionMul, hp, e1,
    h.inner_groupAction_groupAction hg]
  ring

theorem scaledMomentMap_quaternionMul_groupAction (h : P.IsQuaternionicUnitary) {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) (p : ℍ) (t : GaugeFactor r s → ℝ)
    (v w : V) : P.scaledMomentMap t (P.quaternionMul p (P.groupAction g v)) (P.quaternionMul p (P.groupAction g w)) = selfDualTensorMap p (InfinitesimalGaugeAlgebra.adjointAction g) (P.scaledMomentMap t v w) := by
  ext a : 1
  rw [selfDualTensorMap_apply]
  simp only [QuaternionicRepresentation.scaledMomentMap, h.polarizedMomentMap_quaternionMul, h.polarizedMomentMap_groupAction hg, map_sum, map_smul, InfinitesimalGaugeAlgebra.couplingScale_adjointAction]

theorem sum_symbol_infinitesimalAction_cotangentTensorMap (h : P.IsQuaternionicUnitary) {k : SpinGaugeMonoid r s} (hk : k ∈ unitary (SpinGaugeMonoid r s)) (a : CotangentTensor (InfinitesimalGaugeAlgebra r s)) (Φ : V) :
    ∑ i, P.symbol i (P.infinitesimalAction (pullbackTensorMap (leftRightMulCLM (star k.1) (star k.2.1)) (InfinitesimalGaugeAlgebra.adjointAction k.2.2) a i) (P.positiveAction k Φ)) =
      P.negativeAction k (∑ i, P.symbol i (P.infinitesimalAction (a i) Φ)) := by
  simp only [cotangentTensorMap_apply, leftRightMulCLM_single, map_sum, map_smul, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [QuaternionicRepresentation.symbol, QuaternionicRepresentation.positiveAction, QuaternionicRepresentation.negativeAction, ContinuousLinearMap.mul_apply, QuaternionicActionDerivative.infinitesimalAction_quaternionMul_apply h,
    infinitesimalAction_adjointAction_groupAction h (star_mul_self_components_of_mem_unitary hk).2.2]
  exact sum_leftRightMulMatrix_smul_star_quaternionMul_groupAction h (star_mul_self_components_of_mem_unitary hk).1 _ j _

end MonopoleEquations.SymbolEquivarianceCoefficients

namespace MonopoleEquations
open SymbolEquivarianceCoefficients

theorem zerothOrderDeformation_positiveAction {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {P : QuaternionicRepresentation r s V} {k : SpinGaugeMonoid r s} (t) (Φ : V) (a : CotangentTensor (InfinitesimalGaugeAlgebra r s)) (φ : V) (h : P.IsQuaternionicUnitary)
    (hk : k ∈ unitary (SpinGaugeMonoid r s)) :
    P.zerothOrderDeformation t (P.positiveAction k Φ) (WithLp.toLp 2
      (pullbackTensorMap (leftRightMulCLM (star k.1) (star k.2.1)) (InfinitesimalGaugeAlgebra.adjointAction k.2.2) a, P.positiveAction k φ)) =
    WithLp.toLp 2 (WithLp.toLp 2 (InfinitesimalGaugeAlgebra.adjointAction k.2.2 (P.zerothOrderDeformation t Φ (WithLp.toLp 2 (a, φ))).fst.fst,
      selfDualTensorMap k.1 (InfinitesimalGaugeAlgebra.adjointAction k.2.2) (P.zerothOrderDeformation t Φ (WithLp.toLp 2 (a, φ))).fst.snd),
      P.negativeAction k (P.zerothOrderDeformation t Φ (WithLp.toLp 2 (a, φ))).snd) := by
  obtain ⟨h1, -, hg⟩ := star_mul_self_components_of_mem_unitary hk
  have hp : ‖k.1‖ = 1 := (QuaternionStarNorm.quaternion_star_mul_self_eq_one_iff_norm _).1 h1
  refine orthogonalSum_ext (orthogonalSum_ext ?_ ?_) ?_
  · show -P.infinitesimalActionDual (P.positiveAction k Φ) (P.positiveAction k φ) = InfinitesimalGaugeAlgebra.adjointAction k.2.2 (-P.infinitesimalActionDual Φ φ)
    simp only [QuaternionicRepresentation.positiveAction, ContinuousLinearMap.mul_apply, map_neg, infinitesimalActionDual_quaternionMul_groupAction h hg hp]
  · show -(2 : ℝ) • P.scaledMomentMap t (P.positiveAction k Φ) (P.positiveAction k φ) = selfDualTensorMap k.1 (InfinitesimalGaugeAlgebra.adjointAction k.2.2) (-(2 : ℝ) • P.scaledMomentMap t Φ φ)
    simp only [QuaternionicRepresentation.positiveAction, ContinuousLinearMap.mul_apply, map_smul, scaledMomentMap_quaternionMul_groupAction h hg]
  · exact sum_symbol_infinitesimalAction_cotangentTensorMap h hk a Φ

theorem principalSymbolEquivariance : PrincipalSymbolEquivariance where
  symbol_equivariant := fun h hk => ⟨principalSymbol_symbol_comp_cotangentTensorMap h hk, principalSymbol_adjointSymbol_comp_cotangentTensorMap h hk⟩
  codiffSymbol_equivariant := fun κ hp hq => ⟨principalSymbol_codiffSelfDualSymbol_comp κ hp hq, principalSymbol_codiffSelfDualSymbolAdjoint_equivariant κ hp hq, principalSymbol_codiffAntiSelfDualSymbol_comp κ hp hq⟩
  zerothOrderDeformation_equivariant := fun t Φ a φ h hk => zerothOrderDeformation_positiveAction t Φ a φ h hk

instance instFactPrincipalSymbolEquivariance : Fact PrincipalSymbolEquivariance := ⟨principalSymbolEquivariance⟩

end MonopoleEquations
