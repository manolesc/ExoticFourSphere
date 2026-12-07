import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentation
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace FirstRepSeedStabilizer
variable {r s : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}

theorem momentMap_quaternionMul_groupAction (h : P.IsQuaternionicUnitary) (p : ℍ) {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) (v : V) (k : Fin 3) :
    P.momentMap (P.quaternionMul p (P.groupAction g v)) k = ∑ b, conjImMatrix p k b • InfinitesimalGaugeAlgebra.adjointAction g (P.momentMap v b) := by
  simp only [QuaternionicRepresentation.momentMap, h.polarizedMomentMap_quaternionMul, h.polarizedMomentMap_groupAction hg]

theorem quaternionMul_add_infinitesimalAction_transport_eq_zero (h : P.IsQuaternionicUnitary) (t : GaugeFactor r s → ℝ) {p : ℍ} (hp : ‖p‖ = 1) {g : GaugeAmbientAlgebra r s}
    (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) (v : V) (w : Fin 3 → ℍ)
    (hw : ∀ k, P.quaternionMul (w k) v + P.infinitesimalAction (InfinitesimalGaugeAlgebra.couplingScale t (P.momentMap v k)) v = 0) (k : Fin 3) :
    P.quaternionMul (∑ b, conjImMatrix p k b • (p * w b * star p)) (P.quaternionMul p (P.groupAction g v)) +
      P.infinitesimalAction (InfinitesimalGaugeAlgebra.couplingScale t (P.momentMap (P.quaternionMul p (P.groupAction g v)) k)) (P.quaternionMul p (P.groupAction g v)) = 0 := by
  have hq : ∀ a b (x : V), P.quaternionMul (a * b) x = P.quaternionMul a (P.quaternionMul b x) := fun a b x => by rw [h.quaternionMul_mul]; rfl
  have hrq : ∀ ξ a (x : V), P.infinitesimalAction ξ (P.quaternionMul a x) = P.quaternionMul a (P.infinitesimalAction ξ x) := fun ξ a x =>
    congrArg (fun f => f x) (h.infinitesimalAction_mul_quaternionMul_comm ξ a)
  have har : ∀ ξ (x : V), P.infinitesimalAction (InfinitesimalGaugeAlgebra.adjointAction g ξ) (P.groupAction g x) = P.groupAction g (P.infinitesimalAction ξ x) := fun ξ x =>
    (congrArg (fun f => f x) (h.groupAction_mul_infinitesimalAction hg ξ)).symm
  have haq : ∀ a (x : V), P.groupAction g (P.quaternionMul a x) = P.quaternionMul a (P.groupAction g x) := fun a x =>
    congrArg (fun f => f x) (h.groupAction_commute_quaternionMul g a)
  have hpp : star p * p = 1 := (QuaternionStarNorm.quaternion_star_mul_self_eq_one_iff_norm p).2 hp
  rw [momentMap_quaternionMul_groupAction h p hg]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro b _
  rw [← smul_add, InfinitesimalGaugeAlgebra.couplingScale_adjointAction, hrq, har, ← hq, mul_assoc, hpp, mul_one]
  rw [eq_neg_of_add_eq_zero_right (hw b), map_neg, haq, map_neg, ← hq, add_neg_cancel, smul_zero]

theorem sum_conjImMatrix_mul_conjImMatrix {p : ℍ} (hp : ‖p‖ = 1) (l b : Fin 3) :
    ∑ k, conjImMatrix p k l * conjImMatrix p k b = if l = b then 1 else 0 := by
  have hpp : star p * p = 1 := (QuaternionStarNorm.quaternion_star_mul_self_eq_one_iff_norm p).2 hp
  rw [← conjImMatrix_one, ← hpp, conjImMatrix_mul]
  simp only [conjImMatrix_star_apply_swap]

theorem sum_conjImMatrix_smul_sum_conjImMatrix_smul {p : ℍ} (hp : ‖p‖ = 1) (X : Fin 3 → ℍ) (l : Fin 3) :
    ∑ k, conjImMatrix p k l • ∑ b, conjImMatrix p k b • X b = X l := by
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, sum_conjImMatrix_mul_conjImMatrix hp, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

end FirstRepSeedStabilizer
end MonopoleEquations
