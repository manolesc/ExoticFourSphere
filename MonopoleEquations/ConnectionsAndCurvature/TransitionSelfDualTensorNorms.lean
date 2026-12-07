import MonopoleEquations.ConnectionsAndCurvature.TransitionCovarianceAndDeformation
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentation
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace TransitionFieldEquations
variable {W W' W'' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W'] [NormedAddCommGroup W''] [InnerProductSpace ℝ W'']

theorem selfDualTensorMap_apply_eq_sum (p : ℍ) (κ : W →L[ℝ] W') (w : SelfDualTensor W) (a : Fin 3) :
    selfDualTensorMap p κ w a = ∑ b, conjImMatrix p a b • κ (w b) := by
  simp [selfDualTensorMap, piLpCLM_apply, piLpProj_apply]

theorem conjImMatrix_neg (p : ℍ) (a b : Fin 3) : conjImMatrix (-p) a b = conjImMatrix p a b := by
  simp [conjImMatrix, star_neg]

theorem selfDualTensorMap_comp (p q : ℍ) (κ : W' →L[ℝ] W'') (κ' : W →L[ℝ] W') :
    selfDualTensorMap p κ ∘L selfDualTensorMap q κ' = selfDualTensorMap (p * q) (κ ∘L κ') := by
  ext1 w; refine PiLp.ext fun a => ?_
  simp only [ContinuousLinearMap.comp_apply, selfDualTensorMap_apply_eq_sum, map_sum, map_smul, conjImMatrix_mul,
    Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]

theorem selfDualTensorMap_one : selfDualTensorMap 1 (1 : W →L[ℝ] W) = 1 := by
  ext1 w; refine PiLp.ext fun a => ?_
  simp [selfDualTensorMap_apply_eq_sum, conjImMatrix_one, ite_smul]

theorem selfDualTensorMap_neg (p : ℍ) (κ : W →L[ℝ] W') : selfDualTensorMap (-p) κ = selfDualTensorMap p κ := by
  ext1 w; refine PiLp.ext fun a => ?_
  simp only [selfDualTensorMap_apply_eq_sum, conjImMatrix_neg]

theorem inner_map_map_of_norm_map_eq {κ : W →L[ℝ] W'} (hκ : ∀ v, ‖κ v‖ = ‖v‖) (v w : W) : ⟪κ v, κ w⟫ = ⟪v, w⟫ := by
  let L : W →ₗᵢ[ℝ] W' := { toLinearMap := κ.toLinearMap, norm_map' := hκ }
  exact L.inner_map_map v w

theorem norm_selfDualTensorMap {p : ℍ} (hp : ‖p‖ = 1) {κ : W →L[ℝ] W'} (hκ : ∀ v, ‖κ v‖ = ‖v‖) (w : SelfDualTensor W) :
    ‖selfDualTensorMap p κ w‖ = ‖w‖ := by
  have o : ∀ b c, ∑ a, conjImMatrix p a b * conjImMatrix p a c = if b = c then 1 else 0 := QuaternionicActionDerivative.sum_conjImMatrix_mul_conjImMatrix_of_norm_eq_one hp
  have o00 := o 0 0; have o01 := o 0 1; have o02 := o 0 2
  have o10 := o 1 0; have o11 := o 1 1; have o12 := o 1 2
  have o20 := o 2 0; have o21 := o 2 1; have o22 := o 2 2
  simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, if_true, if_false] at o00 o01 o02 o10 o11 o12 o20 o21 o22
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  simp only [selfDualTensorMap_apply_eq_sum, ← real_inner_self_eq_norm_sq, Fin.sum_univ_three, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, inner_map_map_of_norm_map_eq hκ]
  linear_combination ⟪w 0, w 0⟫ * o00 + ⟪w 0, w 1⟫ * o01 + ⟪w 0, w 2⟫ * o02 + ⟪w 1, w 0⟫ * o10 +
    ⟪w 1, w 1⟫ * o11 + ⟪w 1, w 2⟫ * o12 + ⟪w 2, w 0⟫ * o20 + ⟪w 2, w 1⟫ * o21 + ⟪w 2, w 2⟫ * o22

theorem norm_components_of_mem_unitary {r s : ℕ} {k : SpinGaugeMonoid r s} (hk : k ∈ unitary (SpinGaugeMonoid r s)) :
    ‖k.1‖ = 1 ∧ ‖k.2.1‖ = 1 ∧ k.2.2 ∈ unitary (GaugeAmbientAlgebra r s) := by
  rw [Unitary.mem_iff] at hk
  obtain ⟨h1, h2⟩ := hk
  refine ⟨(QuaternionStarNorm.quaternion_star_mul_self_eq_one_iff_norm _).1 ?_, (QuaternionStarNorm.quaternion_star_mul_self_eq_one_iff_norm _).1 ?_, Unitary.mem_iff.2 ⟨?_, ?_⟩⟩
  · simpa using congrArg Prod.fst h1
  · simpa using congrArg (fun z => z.2.1) h1
  · simpa using congrArg (fun z => z.2.2) h1
  · simpa using congrArg (fun z => z.2.2) h2

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}

theorem norm_positiveAction (h : P.IsQuaternionicUnitary) {k : SpinGaugeMonoid r s} (hk : k ∈ unitary (SpinGaugeMonoid r s)) (v : V) :
    ‖P.positiveAction k v‖ = ‖v‖ := by
  obtain ⟨h1, -, h3⟩ := norm_components_of_mem_unitary hk
  simp only [QuaternionicRepresentation.positiveAction, ContinuousLinearMap.mul_apply, h.norm_quaternionMul, h1, one_mul, h.norm_groupAction h3]

theorem norm_negativeAction (h : P.IsQuaternionicUnitary) {k : SpinGaugeMonoid r s} (hk : k ∈ unitary (SpinGaugeMonoid r s)) (v : V) :
    ‖P.negativeAction k v‖ = ‖v‖ := by
  obtain ⟨-, h2, h3⟩ := norm_components_of_mem_unitary hk
  simp only [QuaternionicRepresentation.negativeAction, ContinuousLinearMap.mul_apply, h.norm_quaternionMul, h2, one_mul, h.norm_groupAction h3]

theorem weightedMomentMapNormSq_positiveAction (h : P.IsQuaternionicUnitary) {k : SpinGaugeMonoid r s} (hk : k ∈ unitary (SpinGaugeMonoid r s)) (t : GaugeFactor r s → ℝ) (v : V) :
    P.weightedMomentMapNormSq t (P.positiveAction k v) = P.weightedMomentMapNormSq t v := by
  obtain ⟨h1, -, h3⟩ := norm_components_of_mem_unitary hk
  simp only [QuaternionicRepresentation.positiveAction, ContinuousLinearMap.mul_apply, h.weightedMomentMapNormSq_quaternionMul h1, h.weightedMomentMapNormSq_groupAction h3]

theorem scaledMomentMap_positiveAction (h : P.IsQuaternionicUnitary) {k : SpinGaugeMonoid r s} (hk : k ∈ unitary (SpinGaugeMonoid r s)) (t : GaugeFactor r s → ℝ) (v w : V) :
    P.scaledMomentMap t (P.positiveAction k v) (P.positiveAction k w) = selfDualTensorMap k.1 (InfinitesimalGaugeAlgebra.adjointAction k.2.2) (P.scaledMomentMap t v w) := by
  obtain ⟨-, -, h3⟩ := norm_components_of_mem_unitary hk
  refine PiLp.ext fun a => ?_
  simp [QuaternionicRepresentation.scaledMomentMap, QuaternionicRepresentation.positiveAction, ContinuousLinearMap.mul_apply, h.polarizedMomentMap_quaternionMul, h.polarizedMomentMap_groupAction h3, selfDualTensorMap_apply_eq_sum,
    map_sum, map_smul, InfinitesimalGaugeAlgebra.couplingScale_adjointAction]

theorem sum_sq_factor_selfDualTensorMap {p : ℍ} (hp : ‖p‖ = 1) {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) (f : GaugeFactor r s)
    (w : SelfDualTensor (InfinitesimalGaugeAlgebra r s)) :
    ∑ a, ∑ α : GaugeAlgebraBasisIndex r s, (if α.factor = f then (selfDualTensorMap p (InfinitesimalGaugeAlgebra.adjointAction g) w a α) ^ 2 else 0) =
      ∑ a, ∑ α : GaugeAlgebraBasisIndex r s, (if α.factor = f then (w a α) ^ 2 else 0) := by
  set t : GaugeFactor r s → ℝ := fun f' => if f' = f then 1 else 0 with ht
  have key : ∀ ξ : InfinitesimalGaugeAlgebra r s, ∑ α : GaugeAlgebraBasisIndex r s, (if α.factor = f then ξ α ^ 2 else 0) = ⟪InfinitesimalGaugeAlgebra.couplingScale t ξ, ξ⟫ := by
    intro ξ; rw [InfinitesimalGaugeAlgebra.inner_couplingScale_self]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [ht]; split_ifs <;> simp
  simp only [key]
  have o : ∀ b c, ∑ a, conjImMatrix p a b * conjImMatrix p a c = if b = c then 1 else 0 := QuaternionicActionDerivative.sum_conjImMatrix_mul_conjImMatrix_of_norm_eq_one hp
  have o00 := o 0 0; have o01 := o 0 1; have o02 := o 0 2
  have o10 := o 1 0; have o11 := o 1 1; have o12 := o 1 2
  have o20 := o 2 0; have o21 := o 2 1; have o22 := o 2 2
  simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, if_true, if_false] at o00 o01 o02 o10 o11 o12 o20 o21 o22
  simp only [selfDualTensorMap_apply_eq_sum, Fin.sum_univ_three, map_add, map_smul, InfinitesimalGaugeAlgebra.couplingScale_adjointAction, inner_add_left,
    inner_add_right, real_inner_smul_left, real_inner_smul_right, InfinitesimalGaugeAlgebra.inner_adjointAction_adjointAction_of_mem_unitary hg]
  linear_combination ⟪InfinitesimalGaugeAlgebra.couplingScale t (w 0), w 0⟫ * o00 + ⟪InfinitesimalGaugeAlgebra.couplingScale t (w 0), w 1⟫ * o01 +
    ⟪InfinitesimalGaugeAlgebra.couplingScale t (w 0), w 2⟫ * o02 + ⟪InfinitesimalGaugeAlgebra.couplingScale t (w 1), w 0⟫ * o10 + ⟪InfinitesimalGaugeAlgebra.couplingScale t (w 1), w 1⟫ * o11 +
    ⟪InfinitesimalGaugeAlgebra.couplingScale t (w 1), w 2⟫ * o12 + ⟪InfinitesimalGaugeAlgebra.couplingScale t (w 2), w 0⟫ * o20 + ⟪InfinitesimalGaugeAlgebra.couplingScale t (w 2), w 1⟫ * o21 +
    ⟪InfinitesimalGaugeAlgebra.couplingScale t (w 2), w 2⟫ * o22
end

end TransitionFieldEquations
end MonopoleEquations
