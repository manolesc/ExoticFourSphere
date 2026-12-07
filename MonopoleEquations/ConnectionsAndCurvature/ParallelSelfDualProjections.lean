import MonopoleEquations.ConnectionsAndCurvature.QuaternionSelfDualForms
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace SelfDualFormAlgebra
open QuaternionicConnectionTensor

theorem eq_quaternionCoords_of_skew (om : Fin 4 → Fin 4 → ℝ) (hom : ∀ j k, om k j = -om j k) (j k : Fin 4) :
    om j k = quaternionCoords ((∑ j, ∑ k, (om j k / 4) • (quaternionBasis k * star (quaternionBasis j))) * quaternionBasis j -
      quaternionBasis j * -∑ j, ∑ k, (om j k / 4) • (star (quaternionBasis j) * quaternionBasis k)) k := by
  obtain ⟨a, b, c, d, f, g, rfl⟩ : ∃ a b c d f g, om = skewMatrixOfEntries a b c d f g :=
    ⟨_, _, _, _, _, _, eq_skewMatrixOfEntries_of_skew om hom⟩
  rw [sum_skewMatrixOfEntries_smul_basis_mul_star, neg_sum_skewMatrixOfEntries_smul_star_mul_basis]
  exact skewMatrixOfEntries_eq_quaternionCoords a b c d f g j k

theorem connectionCoeff_eq_quaternionCoords (e : Frame) (x : RealFourSpace) (i j k : Fin 4) :
    e.connectionCoeff i j k x = quaternionCoords (e.selfDualConnectionForm x i * quaternionBasis j - quaternionBasis j * e.antiSelfDualConnectionForm x i) k :=
  eq_quaternionCoords_of_skew (fun j k => e.connectionCoeff i j k x) (fun j k => e.connectionCoeff_swap_right i j k x) j k

theorem exists_connectionCoeff_eq_skewMatrixOfEntries (e : Frame) (x : RealFourSpace) (i : Fin 4) : ∃ A B C D F G : ℝ,
    (∀ j k, e.connectionCoeff i j k x = skewMatrixOfEntries A B C D F G j k) ∧
    e.selfDualConnectionForm x i = quaternionMk 0 ((A + G) / 2) ((B - F) / 2) ((C + D) / 2) ∧
    e.antiSelfDualConnectionForm x i = quaternionMk 0 ((G - A) / 2) ((-B - F) / 2) ((D - C) / 2) := by
  have hom := eq_skewMatrixOfEntries_of_skew (fun j k => e.connectionCoeff i j k x) (fun j k => e.connectionCoeff_swap_right i j k x)
  refine ⟨_, _, _, _, _, _, fun j k => congrFun (congrFun hom j) k, ?_, ?_⟩
  · rw [← sum_skewMatrixOfEntries_smul_basis_mul_star, ← hom]; rfl
  · rw [← neg_sum_skewMatrixOfEntries_smul_star_mul_basis, ← hom]; rfl

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem connection_selfDualTensor_apply (e : Frame) (Γ : Connection W) (x : RealFourSpace) (i : Fin 4) (w : SelfDualTensor W) (a : Fin 3) :
    Γ.selfDualTensor e x i w a = Γ x i (w a) + ∑ b, imCoords (e.selfDualConnectionForm x i * imaginaryUnits b - imaginaryUnits b * e.selfDualConnectionForm x i) a • w b :=
  imaginaryTensor_apply Γ e.selfDualConnectionForm x i w a

theorem connection_antiSelfDualTensor_apply (e : Frame) (Γ : Connection W) (x : RealFourSpace) (i : Fin 4) (w : SelfDualTensor W) (a : Fin 3) :
    Γ.antiSelfDualTensor e x i w a = Γ x i (w a) + ∑ b, imCoords (e.antiSelfDualConnectionForm x i * imaginaryUnits b - imaginaryUnits b * e.antiSelfDualConnectionForm x i) a • w b :=
  imaginaryTensor_apply Γ e.antiSelfDualConnectionForm x i w a

theorem isParallel_selfDualInclusion (e : Frame) (U : Set RealFourSpace) (Γ : Connection W) :
    IsParallel e U (Γ.selfDualTensor e) ((Γ.cotangentTensor e).cotangentTensor e) (fun _ => selfDualToTwoTensor W) := by
  refine ⟨contDiffOn_const, fun x _ i => ?_⟩
  obtain ⟨A, B, C, D, F, G, hl, hs, -⟩ := exists_connectionCoeff_eq_skewMatrixOfEntries e x i
  rw [Frame.directionalDeriv_const, zero_add]
  refine ContinuousLinearMap.ext fun w => PiLp.ext fun j => PiLp.ext fun k => ?_
  simp only [ContinuousLinearMap.comp_apply, connection_selfDualTensor_apply, Connection.cotangentTensor_apply, hs, hl,
    WithLp.ofLp_sub, WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply]
  simp only [Connection.cotangentTensor_apply, selfDualInclusion_apply]
  fin_cases j <;> fin_cases k <;>
    simp [Fin.sum_univ_four, Fin.sum_univ_three, skewMatrixOfEntries, quaternionBasis_zero, quaternionBasis_one, quaternionBasis_two, quaternionBasis_three, imaginaryUnits_zero, imaginaryUnits_one, imaginaryUnits_two, quaternionMk_star,
      quaternionMk_mul, quaternionMk_sub, imCoords_quaternionMk, connection_selfDualTensor_apply, hs] <;> module

theorem isParallel_antiSelfDualInclusion (e : Frame) (U : Set RealFourSpace) (Γ : Connection W) :
    IsParallel e U (Γ.antiSelfDualTensor e) ((Γ.cotangentTensor e).cotangentTensor e) (fun _ => antiSelfDualInclusion W) := by
  refine ⟨contDiffOn_const, fun x _ i => ?_⟩
  obtain ⟨A, B, C, D, F, G, hl, -, hs⟩ := exists_connectionCoeff_eq_skewMatrixOfEntries e x i
  rw [Frame.directionalDeriv_const, zero_add]
  refine ContinuousLinearMap.ext fun w => PiLp.ext fun j => PiLp.ext fun k => ?_
  simp only [ContinuousLinearMap.comp_apply, connection_antiSelfDualTensor_apply, Connection.cotangentTensor_apply, hs, hl,
    WithLp.ofLp_sub, WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply]
  simp only [antiSelfDualInclusion_apply]
  fin_cases j <;> fin_cases k <;>
    simp [Fin.sum_univ_four, Fin.sum_univ_three, skewMatrixOfEntries, quaternionBasis_zero, quaternionBasis_one, quaternionBasis_two, quaternionBasis_three, imaginaryUnits_zero, imaginaryUnits_one, imaginaryUnits_two, quaternionMk_star,
      quaternionMk_mul, quaternionMk_sub, imCoords_quaternionMk, connection_antiSelfDualTensor_apply, hs] <;> module

theorem selfDualPart_apply_zero (F : CotangentTensor (CotangentTensor W)) : selfDualComponents W F 0 = F 0 1 + F 2 3 := (selfDualPart_apply F).1
theorem selfDualPart_apply_one (F : CotangentTensor (CotangentTensor W)) : selfDualComponents W F 1 = F 0 2 + F 3 1 := (selfDualPart_apply F).2.1
theorem selfDualPart_apply_two (F : CotangentTensor (CotangentTensor W)) : selfDualComponents W F 2 = F 0 3 + F 1 2 := (selfDualPart_apply F).2.2
theorem antiSelfDualPart_apply_zero (F : CotangentTensor (CotangentTensor W)) : antiSelfDualComponents W F 0 = F 0 1 - F 2 3 := (antiSelfDualPart_apply F).1
theorem antiSelfDualPart_apply_one (F : CotangentTensor (CotangentTensor W)) : antiSelfDualComponents W F 1 = F 0 2 - F 3 1 := (antiSelfDualPart_apply F).2.1
theorem antiSelfDualPart_apply_two (F : CotangentTensor (CotangentTensor W)) : antiSelfDualComponents W F 2 = F 0 3 - F 1 2 := (antiSelfDualPart_apply F).2.2

theorem isParallel_selfDualPart_comp_antisymmetrize (e : Frame) (U : Set RealFourSpace) (Γ : Connection W) :
    IsParallel e U ((Γ.cotangentTensor e).cotangentTensor e) (Γ.selfDualTensor e) (fun _ => selfDualComponents W ∘L antisymmetrize W) := by
  refine ⟨contDiffOn_const, fun x _ i => ?_⟩
  obtain ⟨A, B, C, D, F, G, hl, hs, -⟩ := exists_connectionCoeff_eq_skewMatrixOfEntries e x i
  rw [Frame.directionalDeriv_const, zero_add]
  refine ContinuousLinearMap.ext fun Bt => PiLp.ext fun a => ?_
  simp only [ContinuousLinearMap.comp_apply, connection_selfDualTensor_apply, hs]
  fin_cases a <;>
    simp [Fin.sum_univ_four, Fin.sum_univ_three, selfDualPart_apply_zero, selfDualPart_apply_one, selfDualPart_apply_two, antisymmetrize_apply, Connection.cotangentTensor_apply,
      WithLp.ofLp_sub, WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.sub_apply, Finset.sum_apply,
      Pi.smul_apply, hl, skewMatrixOfEntries, imaginaryUnits_zero, imaginaryUnits_one, imaginaryUnits_two, quaternionMk_mul, quaternionMk_sub, imCoords_quaternionMk] <;> module

theorem isParallel_antiSelfDualPart_comp_antisymmetrize (e : Frame) (U : Set RealFourSpace) (Γ : Connection W) :
    IsParallel e U ((Γ.cotangentTensor e).cotangentTensor e) (Γ.antiSelfDualTensor e) (fun _ => antiSelfDualComponents W ∘L antisymmetrize W) := by
  refine ⟨contDiffOn_const, fun x _ i => ?_⟩
  obtain ⟨A, B, C, D, F, G, hl, -, hs⟩ := exists_connectionCoeff_eq_skewMatrixOfEntries e x i
  rw [Frame.directionalDeriv_const, zero_add]
  refine ContinuousLinearMap.ext fun Bt => PiLp.ext fun a => ?_
  simp only [ContinuousLinearMap.comp_apply, connection_antiSelfDualTensor_apply, hs]
  fin_cases a <;>
    simp [Fin.sum_univ_four, Fin.sum_univ_three, antiSelfDualPart_apply_zero, antiSelfDualPart_apply_one, antiSelfDualPart_apply_two, antisymmetrize_apply, Connection.cotangentTensor_apply,
      WithLp.ofLp_sub, WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.sub_apply, Finset.sum_apply,
      Pi.smul_apply, hl, skewMatrixOfEntries, imaginaryUnits_zero, imaginaryUnits_one, imaginaryUnits_two, quaternionMk_mul, quaternionMk_sub, imCoords_quaternionMk] <;> module

end SelfDualFormAlgebra
end MonopoleEquations
