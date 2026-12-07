import MonopoleEquations.RadialAndCylinderGauges.SymmetryGroupActionBasic
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace SymmetryGroupAction
open PlanarFieldEquations

theorem conjugate_apply (k : SpinGaugeMonoid 2 2) (e : BoundedPolynomialMap) (d : Fin 6) (m : Fin d → MatterSpace) :
    e.conjugate k d m = equationSymmetryAction k (e d fun i => bifundamentalDoubletFirstRep.positiveAction (star k) (m i)) := rfl

theorem conjugate_mul (k k' : SpinGaugeMonoid 2 2) (e : BoundedPolynomialMap) : e.conjugate (k * k') = (e.conjugate k').conjugate k := by
  funext d; ext m
  rw [conjugate_apply, conjugate_apply, conjugate_apply, equationSymmetryAction_mul, star_mul]
  simp only [positiveAction_mul]; rfl

theorem conjugate_one (e : BoundedPolynomialMap) : e.conjugate 1 = e := by
  funext d; ext m
  rw [conjugate_apply, equationSymmetryAction_one, star_one, positiveAction_one]; rfl

theorem eval_conjugate {k : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (e : BoundedPolynomialMap) (v : MatterSpace) :
    (e.conjugate k).eval (bifundamentalDoubletFirstRep.positiveAction k v) = equationSymmetryAction k (e.eval v) := by
  simp only [BoundedPolynomialMap.eval, map_sum, conjugate_apply, positiveAction_star_apply_positiveAction hk]

theorem conjugate_eq_conjugate_one_of_isEquivariant {e : BoundedPolynomialMap} (he : e.IsEquivariant) (a b : ℍ) {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) :
    e.conjugate (a, b, g) = e.conjugate (a, b, 1) := by
  have : ((a, b, g) : SpinGaugeMonoid 2 2) = (a, b, 1) * (1, 1, g) := by
    ext <;> simp
  rw [this, conjugate_mul, he g hg]

theorem isEquivariant_conjugate_and_eq_of_isEquivariant {k : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) {e : BoundedPolynomialMap} (he : e.IsEquivariant) :
    (e.conjugate k).IsEquivariant ∧ e.conjugate k = e.conjugate (k.1, k.2.1, 1) := by
  obtain ⟨-, -, h3⟩ := mem_unitary_spinGaugeMonoid_iff.1 hk
  have hs : e.conjugate k = e.conjugate (k.1, k.2.1, 1) := conjugate_eq_conjugate_one_of_isEquivariant he k.1 k.2.1 h3
  refine ⟨fun g hg => ?_, hs⟩
  have : ((1, 1, g) : SpinGaugeMonoid 2 2) * k = (k.1, k.2.1, g * k.2.2) := by
    ext <;> simp
  rw [← conjugate_mul, this, conjugate_eq_conjugate_one_of_isEquivariant he _ _ (mul_mem hg h3), hs]

theorem couplingWeightedNormSq_eq_sum (t : GaugeFactor 2 2 → ℝ) (η : SelfDualTensor GaugeAlgebra) :
    couplingWeightedNormSq t η = ∑ a, ((innerSL ℝ).comp (InfinitesimalGaugeAlgebra.couplingScale fun f => (t f)⁻¹)) (η a) (η a) := by
  unfold couplingWeightedNormSq
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, InfinitesimalGaugeAlgebra.inner_couplingScale_self]
  exact Finset.sum_congr rfl fun α _ => by rw [div_eq_inv_mul]

theorem couplingWeightedNormSq_selfDualTensorMap {k : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (t : GaugeFactor 2 2 → ℝ) (η : SelfDualTensor GaugeAlgebra) :
    couplingWeightedNormSq t (selfDualTensorMap k.1 (InfinitesimalGaugeAlgebra.adjointAction k.2.2) η) = couplingWeightedNormSq t η := by
  obtain ⟨h1, -, h3⟩ := mem_unitary_spinGaugeMonoid_iff.1 hk
  rw [couplingWeightedNormSq_eq_sum, couplingWeightedNormSq_eq_sum]
  simp only [selfDualTensorMap_apply]
  rw [sum_bilin_orthogonal_sum_smul _ (conjImMatrix k.1) (fun b c => QuaternionicActionDerivative.sum_conjImMatrix_mul_conjImMatrix_of_norm_eq_one (norm_eq_one_of_mem_unitary h1) b c)]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, InfinitesimalGaugeAlgebra.couplingScale_adjointAction, InfinitesimalGaugeAlgebra.inner_adjointAction_adjointAction_of_mem_unitary h3]

theorem equationWeightedNormSq_equationSymmetryAction {k : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (t : GaugeFactor 2 2 → ℝ) (y : EquationSpace) :
    equationWeightedNormSq t (equationSymmetryAction k y) = equationWeightedNormSq t y := by
  unfold equationWeightedNormSq
  rw [equationSymmetryAction_snd, equationSymmetryAction_fst, norm_negativeAction hk, couplingWeightedNormSq_selfDualTensorMap hk]

theorem doubletFirstDefect_positiveAction {k : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (t₀ t' : ℝ) (v : MatterSpace) :
    doubletFirstDefect t₀ t' (bifundamentalDoubletFirstRep.positiveAction k v) = doubletFirstDefect t₀ t' v := by
  obtain ⟨h1, -, h3⟩ := mem_unitary_spinGaugeMonoid_iff.1 hk
  have e1 := (QuaternionicRepresentationFacts.doubletFirstMomentNormSqDecomp t₀ t' (bifundamentalDoubletFirstRep.positiveAction k v)).1
  have e2 := (QuaternionicRepresentationFacts.doubletFirstMomentNormSqDecomp t₀ t' v).1
  rw [positiveAction_apply, bifundamentalDoubletFirstRep_isQuaternionicUnitary.weightedMomentMapNormSq_quaternionMul (norm_eq_one_of_mem_unitary h1), bifundamentalDoubletFirstRep_isQuaternionicUnitary.weightedMomentMapNormSq_groupAction h3] at e1
  have hn : ‖bifundamentalDoubletFirstRep.quaternionMul k.1 (bifundamentalDoubletFirstRep.groupAction k.2.2 v)‖ = ‖v‖ := norm_positiveAction hk v
  rw [hn] at e1
  rw [positiveAction_apply]
  linarith

end SymmetryGroupAction
end MonopoleEquations
