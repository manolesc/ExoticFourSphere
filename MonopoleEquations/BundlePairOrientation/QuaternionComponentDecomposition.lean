import MonopoleEquations.BundlePairOrientation.DiagonalCocycleIndexSign
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
import MonopoleEquations.GaugeRepresentations.QuaternionCoordinates
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
namespace DiagonalCocycleIndex

theorem selfDualTensorMap_apply_eq_sum {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] (q : ℍ) (κ : W →L[ℝ] W') (w : SelfDualTensor W)
    (a : Fin 3) : selfDualTensorMap q κ w a = ∑ b, conjImMatrix q a b • κ (w b) := by
  simp [selfDualTensorMap]

theorem snd_snd_mem_unitary_of_mem_unitary {r s : ℕ} {k : SpinGaugeMonoid r s} (hk : k ∈ unitary (SpinGaugeMonoid r s)) : k.2.2 ∈ unitary (GaugeAmbientAlgebra r s) := by
  have h := Unitary.mem_iff.1 hk
  exact Unitary.mem_iff.2 ⟨congrArg (fun z : SpinGaugeMonoid r s => z.2.2) h.1, congrArg (fun z : SpinGaugeMonoid r s => z.2.2) h.2⟩

section
variable {r s : ℕ}

def ofComponents : OrthogonalSum (PiLpPower r (SelfDualTensor ℝ)) (PiLpPower s ℝ) →L[ℝ] InfinitesimalGaugeAlgebra r s :=
  piLpCLM fun α : GaugeAlgebraBasisIndex r s => match α with
    | .inl p => piLpProj ℝ p.2 ∘L piLpProj (SelfDualTensor ℝ) p.1 ∘L orthogonalSumFst (PiLpPower r (SelfDualTensor ℝ)) (PiLpPower s ℝ)
    | .inr j => piLpProj ℝ j ∘L orthogonalSumSnd (PiLpPower r (SelfDualTensor ℝ)) (PiLpPower s ℝ)

def toComponents : InfinitesimalGaugeAlgebra r s →L[ℝ] OrthogonalSum (PiLpPower r (SelfDualTensor ℝ)) (PiLpPower s ℝ) :=
  orthogonalSumProd (piLpCLM fun i => piLpCLM fun k => piLpProj ℝ (Sum.inl (i, k) : GaugeAlgebraBasisIndex r s)) (piLpCLM fun j => piLpProj ℝ (Sum.inr j : GaugeAlgebraBasisIndex r s))

theorem ofComponents_inl (v : OrthogonalSum (PiLpPower r (SelfDualTensor ℝ)) (PiLpPower s ℝ)) (i : Fin r) (k : Fin 3) :
    ofComponents v (Sum.inl (i, k)) = v.fst i k := rfl
theorem ofComponents_inr (v : OrthogonalSum (PiLpPower r (SelfDualTensor ℝ)) (PiLpPower s ℝ)) (j : Fin s) : ofComponents v (Sum.inr j) = v.snd j := rfl

theorem ofComponents_isInvertible : (ofComponents (r := r) (s := s)).IsInvertible :=
  ⟨ContinuousLinearEquiv.equivOfInverse ofComponents toComponents
    (fun v => orthogonalSum_ext (by ext i k; rfl) (by ext j; rfl))
    (fun ξ => by ext (⟨i, k⟩ | j) <;> rfl), rfl⟩
end

def quaternionOfReIm : OrthogonalSum ℝ (SelfDualTensor ℝ) →L[ℝ] ℍ :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (1 : ℍ) ∘L orthogonalSumFst ℝ (SelfDualTensor ℝ) +
    ∑ l, (ContinuousLinearMap.id ℝ ℝ).smulRight (imaginaryUnits l) ∘L (piLpProj ℝ l ∘L orthogonalSumSnd ℝ (SelfDualTensor ℝ))

theorem quaternionOfReIm_apply (v : OrthogonalSum ℝ (SelfDualTensor ℝ)) : quaternionOfReIm v = v.fst • (1 : ℍ) + ∑ l, v.snd l • imaginaryUnits l := by
  simp [quaternionOfReIm]; rfl

def reImOfQuaternion : ℍ →L[ℝ] OrthogonalSum ℝ (SelfDualTensor ℝ) := LinearMap.toContinuousLinearMap
  { toFun := fun p => WithLp.toLp 2 (p.re, WithLp.toLp 2 (imCoords p))
    map_add' := fun p q => orthogonalSum_ext rfl (by ext k; fin_cases k <;> simp [imCoords])
    map_smul' := fun c p => orthogonalSum_ext (by simp) (by ext k; fin_cases k <;> simp [imCoords]) }

theorem isInvertible_quaternionOfReIm : quaternionOfReIm.IsInvertible :=
  ⟨ContinuousLinearEquiv.equivOfInverse quaternionOfReIm reImOfQuaternion
    (fun v => by
      apply orthogonalSum_ext
      · show (quaternionOfReIm v).re = v.fst
        rw [quaternionOfReIm_apply]; simp [imaginaryUnits, Fin.sum_univ_three]
      · ext k; show imCoords (quaternionOfReIm v) k = v.snd k
        rw [quaternionOfReIm_apply]; fin_cases k <;> simp [imCoords, imaginaryUnits, Fin.sum_univ_three])
    (fun p => by
      rw [quaternionOfReIm_apply]
      ext <;> simp [reImOfQuaternion, imCoords, imaginaryUnits, Fin.sum_univ_three]), rfl⟩

theorem mul_star_eq_one_of_norm_eq_one {q : ℍ} (hq1 : ‖q‖ = 1) : q * star q = 1 := by
  rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hq1]; simp

theorem quaternionOfReIm_selfDualTensorMap_eq_conj {q : ℍ} (hq1 : ‖q‖ = 1) (v : OrthogonalSum ℝ (SelfDualTensor ℝ)) :
    quaternionOfReIm (WithLp.toLp 2 (v.fst, selfDualTensorMap q 1 v.snd)) = q * quaternionOfReIm v * star q := by
  rw [quaternionOfReIm_apply, quaternionOfReIm_apply]
  have e1 : (WithLp.toLp 2 (v.fst, selfDualTensorMap q 1 v.snd) : OrthogonalSum ℝ (SelfDualTensor ℝ)).fst = v.fst := rfl
  have e2 : (WithLp.toLp 2 (v.fst, selfDualTensorMap q 1 v.snd) : OrthogonalSum ℝ (SelfDualTensor ℝ)).snd = selfDualTensorMap q 1 v.snd := rfl
  rw [e1, e2]
  simp only [selfDualTensorMap_apply_eq_sum, smul_eq_mul]
  simp only [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, mul_one,
    mul_star_eq_one_of_norm_eq_one hq1, mul_imaginaryUnits_mul_star, Finset.smul_sum, Finset.sum_smul, smul_smul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm]; rfl

end DiagonalCocycleIndex
end MonopoleEquations
