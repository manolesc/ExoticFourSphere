import MonopoleEquations.ConnectionsAndCurvature.TransitionCovarianceAndDeformation
import MonopoleEquations.ConnectionsAndCurvature.AssociatedBundleStructure
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentation
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations.SmoothSectionOperators
open MonopoleEquations
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}

theorem selfDualTensorMap_apply {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] (q : ℍ) (κ : W →L[ℝ] W') (w : SelfDualTensor W)
    (a : Fin 3) : selfDualTensorMap q κ w a = ∑ b, conjImMatrix q a b • κ (w b) := by
  simp [selfDualTensorMap]

theorem sum_conjImMatrix_mul_self_eq {p : ℍ} (hp : ‖p‖ = 1) (x : Fin 3 → ℝ) :
    ∑ k, (∑ l, conjImMatrix p k l * x l) * (∑ l, conjImMatrix p k l * x l) = ∑ l, x l * x l := by
  have h := QuaternionicActionDerivative.sum_conjImMatrix_mul_conjImMatrix_of_norm_eq_one hp
  have h00 := h 0 0
  have h01 := h 0 1
  have h02 := h 0 2
  have h11 := h 1 1
  have h12 := h 1 2
  have h22 := h 2 2
  simp only [Fin.sum_univ_three] at h00 h01 h02 h11 h12 h22 ⊢
  simp at h00 h01 h02 h11 h12 h22
  linear_combination (x 0 * x 0) * h00 + (x 1 * x 1) * h11 + (x 2 * x 2) * h22 +
    (2 * x 0 * x 1) * h01 + (2 * x 0 * x 2) * h02 + (2 * x 1 * x 2) * h12

theorem factorInner_adjointAction_self {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) (f : GaugeFactor r s) (ξ : InfinitesimalGaugeAlgebra r s) :
    factorInner f (InfinitesimalGaugeAlgebra.adjointAction g ξ) (InfinitesimalGaugeAlgebra.adjointAction g ξ) = factorInner f ξ ξ := by
  obtain ⟨h1, h2⟩ := (mem_unitary_iff g).1 hg
  unfold factorInner
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hf : (Sum.inl a : GaugeFactor r s) = f
    · subst hf
      simp only [GaugeAlgebraBasisIndex.factor, Sum.map_inl, if_true, InfinitesimalGaugeAlgebra.adjointAction_inl]
      exact sum_conjImMatrix_mul_self_eq (h1 a) (fun l => ξ (Sum.inl (a, l)))
    · simp [GaugeAlgebraBasisIndex.factor, hf]
  · refine Finset.sum_congr rfl fun b _ => ?_
    simp [InfinitesimalGaugeAlgebra.adjointAction_inr, h2 b]

theorem factorNormSq_eq_sum (f : GaugeFactor r s) (w : SelfDualTensor (InfinitesimalGaugeAlgebra r s)) :
    factorNormSq f w = ∑ α : GaugeAlgebraBasisIndex r s, if α.factor = f then ∑ a, w a α * w a α else 0 := by
  unfold factorNormSq factorInner
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  split_ifs <;> simp

theorem factorNormSq_selfDualTensorMap {p : ℍ} (hp : ‖p‖ = 1) {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s))
    (f : GaugeFactor r s) (w : SelfDualTensor (InfinitesimalGaugeAlgebra r s)) : factorNormSq f (selfDualTensorMap p (InfinitesimalGaugeAlgebra.adjointAction g) w) = factorNormSq f w := by
  have key : factorNormSq f (selfDualTensorMap p (InfinitesimalGaugeAlgebra.adjointAction g) w) =
      ∑ b, factorInner f (InfinitesimalGaugeAlgebra.adjointAction g (w b)) (InfinitesimalGaugeAlgebra.adjointAction g (w b)) := by
    rw [factorNormSq_eq_sum]
    unfold factorInner
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    split_ifs
    · simp only [selfDualTensorMap_apply]
      have := sum_conjImMatrix_mul_self_eq hp (fun b => InfinitesimalGaugeAlgebra.adjointAction g (w b) α)
      simpa using this
    · simp
  rw [key]
  unfold factorNormSq
  simp only [factorInner_adjointAction_self hg]

theorem imQuaternionTensorAction_apply (P : QuaternionicRepresentation r s V) (η : Fin 3 → InfinitesimalGaugeAlgebra r s) (v : V) :
    P.imQuaternionTensorAction η v = ∑ a, P.quaternionMul (imaginaryUnits a) (P.infinitesimalAction (η a) v) := by
  simp [QuaternionicRepresentation.imQuaternionTensorAction, ContinuousLinearMap.sum_apply]

theorem quaternionMul_imQuaternionTensorAction (hP : P.IsQuaternionicUnitary) {p : ℍ} (hp : ‖p‖ = 1) (η : Fin 3 → InfinitesimalGaugeAlgebra r s) (u : V) :
    P.quaternionMul p (P.imQuaternionTensorAction η u) = P.imQuaternionTensorAction (fun c => ∑ a, conjImMatrix p c a • η a) (P.quaternionMul p u) := by
  have hpp : star p * p = 1 := (QuaternionStarNorm.quaternion_star_mul_self_eq_one_iff_norm p).2 hp
  have hq : ∀ a : Fin 3, ∀ y, P.quaternionMul (p * imaginaryUnits a) y = ∑ c, conjImMatrix p c a • P.quaternionMul (imaginaryUnits c) (P.quaternionMul p y) := by
    intro a y
    have : p * imaginaryUnits a = (∑ c, conjImMatrix p c a • imaginaryUnits c) * p := by
      rw [← mul_imaginaryUnits_mul_star, mul_assoc (p * imaginaryUnits a), hpp, mul_one]
    rw [this, hP.quaternionMul_mul, ContinuousLinearMap.mul_apply, map_sum]
    simp [ContinuousLinearMap.sum_apply]
  have hr : ∀ (ξ : InfinitesimalGaugeAlgebra r s) (a : ℍ) (y : V), P.quaternionMul a (P.infinitesimalAction ξ y) = P.infinitesimalAction ξ (P.quaternionMul a y) := by
    intro ξ a y
    have := congrArg (fun L : V →L[ℝ] V => L y) (hP.infinitesimalAction_mul_quaternionMul_comm ξ a)
    simpa using this.symm
  have hm : ∀ (a : Fin 3) (y : V), P.quaternionMul p (P.quaternionMul (imaginaryUnits a) y) = P.quaternionMul (p * imaginaryUnits a) y := by
    intro a y
    rw [hP.quaternionMul_mul]
    rfl
  rw [imQuaternionTensorAction_apply, imQuaternionTensorAction_apply, map_sum]
  simp only [hm, hq, hr, map_sum, map_smul, ContinuousLinearMap.coe_sum', Finset.sum_apply,
    ContinuousLinearMap.coe_smul', Pi.smul_apply]
  rw [Finset.sum_comm]

theorem imQuaternionTensorAction_equivariant (hP : P.IsQuaternionicUnitary) {p : ℍ} (hp : ‖p‖ = 1) {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s))
    (w : SelfDualTensor (InfinitesimalGaugeAlgebra r s)) (v : V) :
    P.imQuaternionTensorAction (fun b => selfDualTensorMap p (InfinitesimalGaugeAlgebra.adjointAction g) w b) (P.quaternionMul p (P.groupAction g v)) =
      P.quaternionMul p (P.groupAction g (P.imQuaternionTensorAction (fun b => w b) v)) := by
  have h1 : P.groupAction g (P.imQuaternionTensorAction (fun b => w b) v) = P.imQuaternionTensorAction (fun b => InfinitesimalGaugeAlgebra.adjointAction g (w b)) (P.groupAction g v) := by
    have := congrArg (fun L : V →L[ℝ] V => L v) (hP.groupAction_mul_imQuaternionTensorAction hg (fun b => w b))
    simpa using this
  rw [h1, quaternionMul_imQuaternionTensorAction hP hp]
  simp only [selfDualTensorMap_apply]

theorem infinitesimalAction_equivariant (hP : P.IsQuaternionicUnitary) {p : ℍ} {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s))
    (ξ : InfinitesimalGaugeAlgebra r s) (v : V) :
    P.infinitesimalAction (InfinitesimalGaugeAlgebra.adjointAction g ξ) (P.quaternionMul p (P.groupAction g v)) = P.quaternionMul p (P.groupAction g (P.infinitesimalAction ξ v)) := by
  have h1 := congrArg (fun L : V →L[ℝ] V => L (P.groupAction g v)) (hP.infinitesimalAction_mul_quaternionMul_comm (InfinitesimalGaugeAlgebra.adjointAction g ξ) p)
  have h2 := congrArg (fun L : V →L[ℝ] V => L v) (hP.groupAction_mul_infinitesimalAction hg ξ)
  simp only [ContinuousLinearMap.mul_apply] at h1 h2
  rw [h1, h2]

theorem infinitesimalActionDual_positiveAction (hS : PrincipalSymbolEquivariance) (hP : P.IsQuaternionicUnitary) {k : SpinGaugeMonoid r s} (hk : k ∈ unitary (SpinGaugeMonoid r s))
    (v w : V) : P.infinitesimalActionDual (P.positiveAction k v) (P.positiveAction k w) = InfinitesimalGaugeAlgebra.adjointAction k.2.2 (P.infinitesimalActionDual v w) := by
  have h := congrArg (fun z => z.fst.fst) (hS.zerothOrderDeformation_equivariant 1 v 0 w hP hk)
  simp only [QuaternionicRepresentation.zerothOrderDeformation, map_zero, WithLp.toLp_fst, WithLp.toLp_snd] at h
  simpa using h

theorem continuous_topologicalChargeDensity (f : GaugeFactor r s) : Continuous (topologicalChargeDensity f) := by
  unfold topologicalChargeDensity
  exact continuous_finset_sum _ fun a _ => continuous_finset_sum _ fun α _ => by
    split_ifs <;> fun_prop

theorem continuous_factorNormSq (f : GaugeFactor r s) : Continuous (factorNormSq (r := r) (s := s) f) := by
  unfold factorNormSq factorInner
  exact continuous_finset_sum _ fun a _ => continuous_finset_sum _ fun α _ => by
    split_ifs <;> fun_prop

end MonopoleEquations.SmoothSectionOperators
