import MonopoleEquations.BubblingCompactness.AffineCovariantDerivativeChainRule
import MonopoleEquations.BubblingCompactness.AffineFrameVolumeDensity
open scoped ContDiff Topology RealInnerProductSpace
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace AffineRescalingCovariantDeriv

variable {e : Frame} {z : RealFourSpace} {lam : ℝ} {L O : RealFourSpace →L[ℝ] RealFourSpace} {U : Set RealFourSpace}

theorem differentiableAt_apply_of_isSmoothOn (he : e.IsSmoothOn U) {x : RealFourSpace} (hx : x ∈ U) (v : RealFourSpace) :
    DifferentiableAt ℝ (fun x => e x v) x :=
  ((he.contDiffOn.differentiableOn (by simp) x hx).differentiableAt (he.isOpen.mem_nhds hx)).clm_apply
    (differentiableAt_const v)

theorem apply_sum_transpose_smul_single_of_norm_map (hO : ∀ v, ‖O v‖ = ‖v‖) (γ : Fin 4 → ℝ) :
    O (∑ k, (∑ m, matrixEntry O m k * γ m) • EuclideanSpace.single k (1 : ℝ)) =
      ∑ m, γ m • EuclideanSpace.single m (1 : ℝ) := by
  rw [map_sum]
  simp_rw [map_smul, apply_single_eq_sum_matrixEntry_smul]
  ext n
  simp [Pi.single_apply]
  calc ∑ x, (∑ m, matrixEntry O m x * γ m) * matrixEntry O n x = ∑ m, γ m * ∑ x, matrixEntry O m x * matrixEntry O n x := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun x _ => by ring
    _ = γ n := by simp_rw [sum_matrixEntry_mul_row_eq_ite_of_norm_map hO]; simp

theorem vectorFieldBracket_basisVector_eq_structureCoeff (he : e.IsSmoothOn U) {x : RealFourSpace} (hx : x ∈ U) (a b : Fin 4) :
    VectorField.lieBracket ℝ (e.basisVector a) (e.basisVector b) x =
      e x (∑ m, e.structureCoeff a b m x • EuclideanSpace.single m (1 : ℝ)) := by
  simp only [Frame.structureCoeff, Frame.coframe]
  rw [← eq_sum_smul_single, (he.isInvertible x hx).self_apply_inverse]

theorem vectorFieldBracket_comp_eq_sum_matrixEntry_mul (he : e.IsSmoothOn U) {x : RealFourSpace} (hx : x ∈ U) (i j : Fin 4) :
    VectorField.lieBracket ℝ (fun x => e x (O (EuclideanSpace.single i 1)))
      (fun x => e x (O (EuclideanSpace.single j 1))) x =
      ∑ a, ∑ b, (matrixEntry O a i * matrixEntry O b j) • VectorField.lieBracket ℝ (e.basisVector a) (e.basisVector b) x := by
  have hA : ∀ i, (fun x => e x (O (EuclideanSpace.single i 1))) =
      fun x => ∑ a, matrixEntry O a i • e.basisVector a x := fun i => by
    funext x; rw [apply_single_eq_sum_matrixEntry_smul, map_sum]; simp [map_smul, Frame.basisVector]
  have hD : ∀ i, HasFDerivAt (fun x => ∑ a, matrixEntry O a i • e.basisVector a x)
      (∑ a, matrixEntry O a i • fderiv ℝ (e.basisVector a) x) x := fun i =>
    HasFDerivAt.fun_sum fun a _ =>
      (differentiableAt_apply_of_isSmoothOn he hx (EuclideanSpace.single a 1) :
        DifferentiableAt ℝ (e.basisVector a) x).hasFDerivAt.const_smul (matrixEntry O a i)
  rw [hA i, hA j]
  simp only [VectorField.lieBracket, (hD i).fderiv, (hD j).fderiv]
  simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.coe_smul',
    Pi.smul_apply, map_sum, map_smul, Finset.smul_sum, smul_sub, Finset.sum_sub_distrib, smul_smul]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [mul_comm]

theorem vectorFieldBracket_basisVector_comp_affine (he : e.IsSmoothOn U) (hL : L.IsInvertible) {y : RealFourSpace} (hy : z + lam • L y ∈ U)
    (i j : Fin 4) :
    VectorField.lieBracket ℝ (Frame.basisVector (fun y => L.inverse ∘L e (z + lam • L y) ∘L O) i)
      (Frame.basisVector (fun y => L.inverse ∘L e (z + lam • L y) ∘L O) j) y =
      lam • L.inverse (VectorField.lieBracket ℝ (fun x => e x (O (EuclideanSpace.single i 1)))
      (fun x => e x (O (EuclideanSpace.single j 1))) (z + lam • L y)) := by
  have hd : ∀ i, HasFDerivAt (Frame.basisVector (fun y => L.inverse ∘L e (z + lam • L y) ∘L O) i)
      (L.inverse ∘L (fderiv ℝ (fun x => e x (O (EuclideanSpace.single i 1))) (z + lam • L y) ∘L
        (lam • L))) y := fun i => by
    have h := L.inverse.hasFDerivAt.comp y
      (((differentiableAt_apply_of_isSmoothOn he hy (O (EuclideanSpace.single i 1))).hasFDerivAt).comp y
      (hasFDerivAt_add_smul_apply z lam L y))
    exact h
  simp only [VectorField.lieBracket, (hd i).fderiv, (hd j).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, Frame.basisVector,
    hL.self_apply_inverse, map_smul, map_sub, smul_sub]

theorem structureCoeff_comp_affine (he : e.IsSmoothOn U) (hL : L.IsInvertible) (hO : ∀ v, ‖O v‖ = ‖v‖) {y : RealFourSpace}
    (hy : z + lam • L y ∈ U) (i j k : Fin 4) :
    Frame.structureCoeff (fun y => L.inverse ∘L e (z + lam • L y) ∘L O) i j k y =
      lam * ∑ a, ∑ b, ∑ m, matrixEntry O a i * matrixEntry O b j * matrixEntry O m k * e.structureCoeff a b m (z + lam • L y) := by
  set x := z + lam • L y with hx
  set γ : Fin 4 → ℝ := fun m => ∑ a, ∑ b, matrixEntry O a i * matrixEntry O b j * e.structureCoeff a b m x with hγ
  have h1 : VectorField.lieBracket ℝ (Frame.basisVector (fun y => L.inverse ∘L e (z + lam • L y) ∘L O) i)
      (Frame.basisVector (fun y => L.inverse ∘L e (z + lam • L y) ∘L O) j) y =
      (L.inverse ∘L e x ∘L O) (lam • ∑ k, (∑ m, matrixEntry O m k * γ m) • EuclideanSpace.single k (1 : ℝ)) := by
    rw [vectorFieldBracket_basisVector_comp_affine he hL hy, vectorFieldBracket_comp_eq_sum_matrixEntry_mul he hy]
    simp only [ContinuousLinearMap.comp_apply, map_smul, apply_sum_transpose_smul_single_of_norm_map hO]
    congr 2
    simp only [vectorFieldBracket_basisVector_eq_structureCoeff he hy, hγ, ← map_smul, ← map_sum]
    congr 1
    simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    conv_rhs => rw [Finset.sum_comm]
  have hinv := (frame_isSmoothOn_comp_affine (z := z) (lam := lam) he hL hO).isInvertible y hy
  rw [show Frame.structureCoeff (fun y => L.inverse ∘L e (z + lam • L y) ∘L O) i j k y =
    (L.inverse ∘L e x ∘L O).inverse (VectorField.lieBracket ℝ
      (Frame.basisVector (fun y => L.inverse ∘L e (z + lam • L y) ∘L O) i)
      (Frame.basisVector (fun y => L.inverse ∘L e (z + lam • L y) ∘L O) j) y) k from rfl]
  rw [h1, hinv.inverse_apply_self]
  simp [hγ, Pi.single_apply]
  left
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun m _ => by ring

end AffineRescalingCovariantDeriv
end MonopoleEquations
