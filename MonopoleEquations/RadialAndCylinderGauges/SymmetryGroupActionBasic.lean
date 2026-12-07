import MonopoleEquations.RadialAndCylinderGauges.MetricAndCovarianceProperties
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
import MonopoleEquations.ConnectionsAndCurvature.GeometricHypothesisInstances
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace SymmetryGroupAction
open PlanarFieldEquations

theorem bifundamentalDoubletFirstRep_isQuaternionicUnitary : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary

theorem mem_unitary_spinGaugeMonoid_iff {k : SpinGaugeMonoid 2 2} :
    k ∈ unitary (SpinGaugeMonoid 2 2) ↔ k.1 ∈ unitary ℍ ∧ k.2.1 ∈ unitary ℍ ∧ k.2.2 ∈ unitary (GaugeAmbientAlgebra 2 2) := by
  simp only [Unitary.mem_iff, Prod.ext_iff, Prod.fst_mul, Prod.snd_mul, Prod.fst_star, Prod.snd_star,
    Prod.fst_one, Prod.snd_one]
  tauto

theorem norm_eq_one_of_mem_unitary {p : ℍ} (h : p ∈ unitary ℍ) : ‖p‖ = 1 :=
  (QuaternionStarNorm.quaternion_star_mul_self_eq_one_iff_norm p).1 (Unitary.mem_iff.1 h).1

theorem mem_unitary_of_norm_eq_one {p : ℍ} (h : ‖p‖ = 1) : p ∈ unitary ℍ :=
  Unitary.mem_iff.2 ⟨(QuaternionStarNorm.quaternion_star_mul_self_eq_one_iff_norm p).2 h, (QuaternionStarNorm.quaternion_mul_star_self_eq_one_iff_norm p).2 h⟩

theorem positiveAction_apply (k : SpinGaugeMonoid 2 2) (v : MatterSpace) : bifundamentalDoubletFirstRep.positiveAction k v = bifundamentalDoubletFirstRep.quaternionMul k.1 (bifundamentalDoubletFirstRep.groupAction k.2.2 v) := rfl
theorem negativeAction_apply (k : SpinGaugeMonoid 2 2) (v : MatterSpace) : bifundamentalDoubletFirstRep.negativeAction k v = bifundamentalDoubletFirstRep.quaternionMul k.2.1 (bifundamentalDoubletFirstRep.groupAction k.2.2 v) := rfl

theorem quaternionMul_mul_groupAction_mul (a a' : ℍ) (g g' : GaugeAmbientAlgebra 2 2) :
    bifundamentalDoubletFirstRep.quaternionMul (a * a') * bifundamentalDoubletFirstRep.groupAction (g * g') = bifundamentalDoubletFirstRep.quaternionMul a * bifundamentalDoubletFirstRep.groupAction g * (bifundamentalDoubletFirstRep.quaternionMul a' * bifundamentalDoubletFirstRep.groupAction g') := by
  rw [bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_mul, bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_mul, mul_assoc, mul_assoc, ← mul_assoc (bifundamentalDoubletFirstRep.quaternionMul a'), ← bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_commute_quaternionMul,
    mul_assoc]

theorem positiveAction_mul (k k' : SpinGaugeMonoid 2 2) : bifundamentalDoubletFirstRep.positiveAction (k * k') = bifundamentalDoubletFirstRep.positiveAction k * bifundamentalDoubletFirstRep.positiveAction k' :=
  quaternionMul_mul_groupAction_mul _ _ _ _
theorem negativeAction_mul (k k' : SpinGaugeMonoid 2 2) : bifundamentalDoubletFirstRep.negativeAction (k * k') = bifundamentalDoubletFirstRep.negativeAction k * bifundamentalDoubletFirstRep.negativeAction k' :=
  quaternionMul_mul_groupAction_mul _ _ _ _
theorem positiveAction_one : bifundamentalDoubletFirstRep.positiveAction (1 : SpinGaugeMonoid 2 2) = 1 := by
  simp [QuaternionicRepresentation.positiveAction, bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_one, bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_one]
theorem negativeAction_one : bifundamentalDoubletFirstRep.negativeAction (1 : SpinGaugeMonoid 2 2) = 1 := by
  simp [QuaternionicRepresentation.negativeAction, bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_one, bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_one]
theorem positiveAction_star_apply_positiveAction {k : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (v : MatterSpace) :
    bifundamentalDoubletFirstRep.positiveAction (star k) (bifundamentalDoubletFirstRep.positiveAction k v) = v := by
  show (bifundamentalDoubletFirstRep.positiveAction (star k) * bifundamentalDoubletFirstRep.positiveAction k) v = v
  rw [← positiveAction_mul, Unitary.star_mul_self_of_mem hk, positiveAction_one]; rfl
theorem norm_positiveAction {k : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (v : MatterSpace) : ‖bifundamentalDoubletFirstRep.positiveAction k v‖ = ‖v‖ := by
  obtain ⟨h1, -, h3⟩ := mem_unitary_spinGaugeMonoid_iff.1 hk
  rw [positiveAction_apply, bifundamentalDoubletFirstRep_isQuaternionicUnitary.norm_quaternionMul, norm_eq_one_of_mem_unitary h1, one_mul, bifundamentalDoubletFirstRep_isQuaternionicUnitary.norm_groupAction h3]
theorem norm_negativeAction {k : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (v : MatterSpace) : ‖bifundamentalDoubletFirstRep.negativeAction k v‖ = ‖v‖ := by
  obtain ⟨-, h2, h3⟩ := mem_unitary_spinGaugeMonoid_iff.1 hk
  rw [negativeAction_apply, bifundamentalDoubletFirstRep_isQuaternionicUnitary.norm_quaternionMul, norm_eq_one_of_mem_unitary h2, one_mul, bifundamentalDoubletFirstRep_isQuaternionicUnitary.norm_groupAction h3]

theorem sum_bilin_orthogonal_sum_smul {ι W : Type} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (B : W →L[ℝ] W →L[ℝ] ℝ) (M : ι → ι → ℝ)
    (hM : ∀ b c, ∑ a, M a b * M a c = if b = c then 1 else 0) (x : ι → W) :
    ∑ a, B (∑ b, M a b • x b) (∑ c, M a c • x c) = ∑ b, B (x b) (x b) := by
  have e : ∀ a, B (∑ b, M a b • x b) (∑ c, M a c • x c) =
      ∑ b, ∑ c, M a b * M a c * B (x c) (x b) := by
    intro a
    simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
  simp only [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  have : ∀ c, ∑ a, M a b * M a c * B (x c) (x b) = (if b = c then 1 else 0) * B (x c) (x b) := by
    intro c; rw [← hM b c, Finset.sum_mul]
  simp only [this, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem sum_norm_sq_orthogonal_sum_smul {ι W : Type} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (M : ι → ι → ℝ) (hM : ∀ b c, ∑ a, M a b * M a c = if b = c then 1 else 0) (x : ι → W) :
    ∑ a, ‖∑ b, M a b • x b‖ ^ 2 = ∑ b, ‖x b‖ ^ 2 := by
  have := sum_bilin_orthogonal_sum_smul (innerSL ℝ) M hM x
  have h2 : ∀ y : W, (innerSL ℝ y) y = ‖y‖ ^ 2 := fun y => real_inner_self_eq_norm_sq y
  simpa only [h2] using this

section
variable {W W' W'' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W'] [NormedAddCommGroup W''] [InnerProductSpace ℝ W'']

theorem cotangentTensorMap_leftRightMulCLM_apply (p q : ℍ) (κ : W →L[ℝ] W') (w : CotangentTensor W) (i : Fin 4) :
    pullbackTensorMap (leftRightMulCLM p q) κ w i = ∑ j, leftRightMulMatrix p q j i • κ (w j) := by
  simp only [pullbackTensorMap, piLpCLM_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, piLpProj_apply, LeftRightQuaternionMul.leftRightMulCLM_single_apply]

theorem selfDualTensorMap_apply (q : ℍ) (κ : W →L[ℝ] W') (w : SelfDualTensor W) (a : Fin 3) :
    selfDualTensorMap q κ w a = ∑ b, conjImMatrix q a b • κ (w b) := by
  simp only [selfDualTensorMap, piLpCLM_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, piLpProj_apply]

theorem cotangentTensorMap_leftRightMulCLM_comp (p q p' q' : ℍ) (κ : W' →L[ℝ] W'') (κ' : W →L[ℝ] W') (w : CotangentTensor W) :
    pullbackTensorMap (leftRightMulCLM p q) κ (pullbackTensorMap (leftRightMulCLM p' q') κ' w) = pullbackTensorMap (leftRightMulCLM (p' * p) (q' * q)) (κ ∘L κ') w := by
  ext i
  simp only [cotangentTensorMap_leftRightMulCLM_apply, map_sum, map_smul, Finset.smul_sum, smul_smul, leftRightMulMatrix_mul,
    Finset.sum_smul, ContinuousLinearMap.comp_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]

theorem selfDualTensorMap_comp (q q' : ℍ) (κ : W' →L[ℝ] W'') (κ' : W →L[ℝ] W') (w : SelfDualTensor W) :
    selfDualTensorMap q κ (selfDualTensorMap q' κ' w) = selfDualTensorMap (q * q') (κ ∘L κ') w := by
  ext a
  simp only [selfDualTensorMap_apply, map_sum, map_smul, Finset.smul_sum, smul_smul, conjImMatrix_mul,
    Finset.sum_smul, ContinuousLinearMap.comp_apply]
  rw [Finset.sum_comm]

theorem cotangentTensorMap_leftRightMulCLM_of_eq_one {p q : ℍ} {κ : W →L[ℝ] W} (hp : p = 1) (hq : q = 1) (hκ : κ = 1) (w : CotangentTensor W) :
    pullbackTensorMap (leftRightMulCLM p q) κ w = w := by
  subst hp hq
  ext i
  rw [cotangentTensorMap_leftRightMulCLM_apply]
  simp [leftRightMulMatrix_one, hκ]

theorem selfDualTensorMap_of_eq_one {q : ℍ} {κ : W →L[ℝ] W} (hq : q = 1) (hκ : κ = 1) (w : SelfDualTensor W) : selfDualTensorMap q κ w = w := by
  subst hq
  ext a
  simp [selfDualTensorMap_apply, conjImMatrix_one, hκ]

theorem leftRightMulMatrix_rows_orthonormal {p q : ℍ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (b c : Fin 4) :
    ∑ a, leftRightMulMatrix p q b a * leftRightMulMatrix p q c a = if b = c then 1 else 0 := by
  have e : ∀ a, leftRightMulMatrix p q c a = leftRightMulMatrix (star p) (star q) a c := fun a => (leftRightMulMatrix_star p q a c).symm
  simp only [e]
  rw [← leftRightMulMatrix_mul, (QuaternionStarNorm.quaternion_mul_star_self_eq_one_iff_norm p).2 hp, (QuaternionStarNorm.quaternion_mul_star_self_eq_one_iff_norm q).2 hq, leftRightMulMatrix_one]

theorem norm_cotangentTensorMap {p q : ℍ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (κ : W →L[ℝ] W')
    (hκ : ∀ x, ‖κ x‖ = ‖x‖) (w : CotangentTensor W) : ‖pullbackTensorMap (leftRightMulCLM p q) κ w‖ = ‖w‖ := by
  have h : ‖pullbackTensorMap (leftRightMulCLM p q) κ w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp only [cotangentTensorMap_leftRightMulCLM_apply]
    rw [sum_norm_sq_orthogonal_sum_smul (fun i j => leftRightMulMatrix p q j i) (fun b c => leftRightMulMatrix_rows_orthonormal hp hq b c) (fun j => κ (w j))]
    simp only [hκ]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

theorem norm_selfDualTensorMap {q : ℍ} (hq : ‖q‖ = 1) (κ : W →L[ℝ] W')
    (hκ : ∀ x, ‖κ x‖ = ‖x‖) (w : SelfDualTensor W) : ‖selfDualTensorMap q κ w‖ = ‖w‖ := by
  have h : ‖selfDualTensorMap q κ w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp only [selfDualTensorMap_apply]
    rw [sum_norm_sq_orthogonal_sum_smul (conjImMatrix q) (fun b c => QuaternionicActionDerivative.sum_conjImMatrix_mul_conjImMatrix_of_norm_eq_one hq b c) (fun j => κ (w j))]
    simp only [hκ]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h
end

theorem fieldSpace_ext {v w : FieldSpace} (h1 : v.fst = w.fst) (h2 : v.snd = w.snd) : v = w :=
  (WithLp.ext_iff 2).2 (Prod.ext h1 h2)
theorem equationSpace_ext {v w : EquationSpace} (h1 : v.fst = w.fst) (h2 : v.snd = w.snd) : v = w :=
  (WithLp.ext_iff 2).2 (Prod.ext h1 h2)
theorem fieldSymmetryAction_fst (k : SpinGaugeMonoid 2 2) (v : FieldSpace) :
    (fieldSymmetryAction k v).fst = pullbackTensorMap (leftRightMulCLM (star k.1) (star k.2.1)) (InfinitesimalGaugeAlgebra.adjointAction k.2.2) v.fst := rfl
theorem fieldSymmetryAction_snd (k : SpinGaugeMonoid 2 2) (v : FieldSpace) : (fieldSymmetryAction k v).snd = bifundamentalDoubletFirstRep.positiveAction k v.snd := rfl
theorem equationSymmetryAction_fst (k : SpinGaugeMonoid 2 2) (y : EquationSpace) : (equationSymmetryAction k y).fst = selfDualTensorMap k.1 (InfinitesimalGaugeAlgebra.adjointAction k.2.2) y.fst := rfl
theorem equationSymmetryAction_snd (k : SpinGaugeMonoid 2 2) (y : EquationSpace) : (equationSymmetryAction k y).snd = bifundamentalDoubletFirstRep.negativeAction k y.snd := rfl

theorem fieldSymmetryAction_mul (k k' : SpinGaugeMonoid 2 2) (v : FieldSpace) : fieldSymmetryAction (k * k') v = fieldSymmetryAction k (fieldSymmetryAction k' v) := by
  refine fieldSpace_ext ?_ ?_
  · rw [fieldSymmetryAction_fst, fieldSymmetryAction_fst, fieldSymmetryAction_fst, cotangentTensorMap_leftRightMulCLM_comp, Prod.fst_mul, Prod.snd_mul, Prod.fst_mul,
      Prod.snd_mul, star_mul, star_mul, InfinitesimalGaugeAlgebra.adjointAction_mul]; rfl
  · rw [fieldSymmetryAction_snd, fieldSymmetryAction_snd, fieldSymmetryAction_snd, positiveAction_mul]; rfl
theorem equationSymmetryAction_mul (k k' : SpinGaugeMonoid 2 2) (y : EquationSpace) : equationSymmetryAction (k * k') y = equationSymmetryAction k (equationSymmetryAction k' y) := by
  refine equationSpace_ext ?_ ?_
  · rw [equationSymmetryAction_fst, equationSymmetryAction_fst, equationSymmetryAction_fst, selfDualTensorMap_comp, Prod.fst_mul, Prod.snd_mul, Prod.snd_mul,
      InfinitesimalGaugeAlgebra.adjointAction_mul]; rfl
  · rw [equationSymmetryAction_snd, equationSymmetryAction_snd, equationSymmetryAction_snd, negativeAction_mul]; rfl
theorem fieldSymmetryAction_one (v : FieldSpace) : fieldSymmetryAction 1 v = v := by
  refine fieldSpace_ext ?_ ?_
  · rw [fieldSymmetryAction_fst]
    exact cotangentTensorMap_leftRightMulCLM_of_eq_one (by simp) (by simp) (by simp [InfinitesimalGaugeAlgebra.adjointAction_one]) _
  · rw [fieldSymmetryAction_snd, positiveAction_one]; rfl
theorem equationSymmetryAction_one (y : EquationSpace) : equationSymmetryAction 1 y = y := by
  refine equationSpace_ext ?_ ?_
  · rw [equationSymmetryAction_fst]
    exact selfDualTensorMap_of_eq_one (by simp) (by simp [InfinitesimalGaugeAlgebra.adjointAction_one]) _
  · rw [equationSymmetryAction_snd, negativeAction_one]; rfl
theorem norm_fieldSymmetryAction {k : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (v : FieldSpace) : ‖fieldSymmetryAction k v‖ = ‖v‖ := by
  obtain ⟨h1, h2, h3⟩ := mem_unitary_spinGaugeMonoid_iff.1 hk
  have h : ‖fieldSymmetryAction k v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, fieldSymmetryAction_fst, fieldSymmetryAction_snd,
      norm_cotangentTensorMap (by rw [norm_star, norm_eq_one_of_mem_unitary h1]) (by rw [norm_star, norm_eq_one_of_mem_unitary h2]) _ (InfinitesimalGaugeAlgebra.norm_adjointAction_of_mem_unitary h3),
      norm_positiveAction hk]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h
theorem norm_equationSymmetryAction {k : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (y : EquationSpace) : ‖equationSymmetryAction k y‖ = ‖y‖ := by
  obtain ⟨h1, h2, h3⟩ := mem_unitary_spinGaugeMonoid_iff.1 hk
  have h : ‖equationSymmetryAction k y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, equationSymmetryAction_fst, equationSymmetryAction_snd,
      norm_selfDualTensorMap (norm_eq_one_of_mem_unitary h1) _ (InfinitesimalGaugeAlgebra.norm_adjointAction_of_mem_unitary h3), norm_negativeAction hk]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

end SymmetryGroupAction
end MonopoleEquations
