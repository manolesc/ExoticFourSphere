import MonopoleEquations.ConnectionsAndCurvature.QuaternionIdentificationFlatSpace
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace ConstantCurvatureFrames

theorem cotangentTensorMap_apply_eq_sum {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] (O : RealFourSpace →L[ℝ] RealFourSpace) (κ : W →L[ℝ] W') (w : CotangentTensor W)
    (i : Fin 4) : pullbackTensorMap O κ w i = ∑ a, O (EuclideanSpace.single i 1) a • κ (w a) := by
  simp [pullbackTensorMap]

theorem sum_smul_apply {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (c : Fin 4 → ℝ) (X : Fin 4 → CotangentTensor W) (j : Fin 4) : (∑ a, c a • X a) j = ∑ a, c a • X a j := by
  simp

theorem sum_apply_mul_apply_eq_ite_of_norm_eq {O : RealFourSpace →L[ℝ] RealFourSpace} (hO : ∀ v, ‖O v‖ = ‖v‖) (i l : Fin 4) :
    ∑ a, O (EuclideanSpace.single i 1) a * O (EuclideanSpace.single l 1) a =
      if i = l then 1 else 0 := by
  let L : RealFourSpace →ₗᵢ[ℝ] RealFourSpace := { toLinearMap := (O : RealFourSpace →ₗ[ℝ] RealFourSpace), norm_map' := hO }
  have h := L.inner_map_map (EuclideanSpace.single i 1) (EuclideanSpace.single l 1)
  simp [L, PiLp.inner_apply] at h
  rw [← h]; exact Finset.sum_congr rfl fun a _ => mul_comm _ _

theorem sum_mul_constCurvatureTensor_eq (M : Fin 4 → Fin 4 → ℝ) (K : ℝ) (i j k l : Fin 4) :
    ∑ a, M a i * ∑ b, M b j * ∑ c, M c k * ∑ d, M d l * (K * ((if b = c ∧ a = d then 1 else 0) -
      if a = c ∧ b = d then 1 else 0)) =
    K * ((∑ a, M a i * M a l) * (∑ b, M b j * M b k) - (∑ a, M a i * M a k) * (∑ b, M b j * M b l)) := by
  simp only [Fin.sum_univ_four]
  simp
  ring

theorem hasConstSectionalCurvature_of_isLocalIsometry [Fact NaturalUnderLocalIsometry] {e e' : Frame} {U U' : Set RealFourSpace} {ψ O} {K : ℝ}
    (h : e.IsLocalIsometry U e' U' ψ O) (h' : e'.HasConstSectionalCurvature U' K) : e.HasConstSectionalCurvature U K := by
  intro x hx i j k l
  have hr := ((Fact.out : NaturalUnderLocalIsometry).curvatureAsTensor_eq_and_scalarCurvature_eq h x hx).1
  have h1 : e.curvatureTensor x i j k l = e.curvatureAsTensor x i j k l := by simp [Frame.curvatureAsTensor]
  rw [h1, hr]
  simp only [cotangentTensorMap_apply_eq_sum, sum_smul_apply]
  have hR : ∀ a b c d, ((((e'.curvatureAsTensor (ψ x)) a) b) c) d =
      K * ((if b = c ∧ a = d then 1 else 0) - if a = c ∧ b = d then 1 else 0) := fun a b c d => by
    simpa [Frame.curvatureAsTensor] using h' _ (h.mapsTo hx) a b c d
  simp only [hR, ContinuousLinearMap.one_apply, smul_eq_mul]
  refine (sum_mul_constCurvatureTensor_eq (fun a b => O x (EuclideanSpace.single b 1) a) K i j k l).trans ?_
  simp only [sum_apply_mul_apply_eq_ite_of_norm_eq (h.norm_frameChange_apply x hx)]
  simp only [ite_and]
  split_ifs <;> ring

end ConstantCurvatureFrames
end MonopoleEquations
