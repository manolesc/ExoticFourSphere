import MonopoleEquations.BubblingCompactness.ConcentrationCompactnessStatements
import MonopoleEquations.BubblingCompactness.SmoothLocalConvergenceFrameQuantities
import MonopoleEquations.BubblingCompactness.UniformContDiffBoundOperations
import MonopoleEquations.BubblingCompactness.UniformContDiffBoundComp
import MonopoleEquations.BubblingCompactness.SmoothLocalConvergenceProperties
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace FieldStrengthEnergyBounds

section
theorem bracket_anticomm {r s : ℕ} (ξ η : InfinitesimalGaugeAlgebra r s) : InfinitesimalGaugeAlgebra.bracket ξ η = -InfinitesimalGaugeAlgebra.bracket η ξ := by
  simp only [InfinitesimalGaugeAlgebra.bracket, ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.mul_apply']
  rw [← map_neg, neg_sub]

theorem structureCoeff_antisymm (e : Frame) (i j k : Fin 4) (x : RealFourSpace) : e.structureCoeff j i k x = -e.structureCoeff i j k x := by
  simp only [Frame.structureCoeff]
  rw [VectorField.lieBracket_swap, map_neg]
  rfl

theorem fieldStrength_antisymm {r s : ℕ} (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) (i j : Fin 4) :
    fieldStrength e A x j i = -fieldStrength e A x i j := by
  simp only [fieldStrength, PiLp.toLp_apply]
  rw [bracket_anticomm (A x j) (A x i)]
  have : ∀ k, e.structureCoeff j i k x • A x k = -(e.structureCoeff i j k x • A x k) := fun k => by
    rw [structureCoeff_antisymm, neg_smul]
  simp only [this, Finset.sum_neg_distrib]
  abel

theorem piLp_norm_sq_eq_sum {κ W : Type} [Fintype κ] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (w : PiLp 2 (fun _ : κ => W)) : ‖w‖ ^ 2 = ∑ i, ‖w i‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]

theorem sum_norm_sq_eq_selfDual_add_antiSelfDual {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (F : CotangentTensor (CotangentTensor W))
    (hF : ∀ i j, F j i = -F i j) :
    ∑ i, ∑ j, ‖F i j‖ ^ 2 = ‖selfDualComponents W F‖ ^ 2 + ‖antiSelfDualComponents W F‖ ^ 2 := by
  have hd : ∀ i, F i i = 0 := fun i => by
    have := hF i i
    have h2 : (2 : ℝ) • F i i = 0 := by rw [two_smul]; nth_rewrite 1 [this]; exact neg_add_cancel _
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  rw [piLp_norm_sq_eq_sum, piLp_norm_sq_eq_sum]
  have p0 : selfDualComponents W F 0 = F 0 1 + F 2 3 := rfl
  have p1 : selfDualComponents W F 1 = F 0 2 + F 3 1 := rfl
  have p2 : selfDualComponents W F 2 = F 0 3 + F 1 2 := rfl
  have m0 : antiSelfDualComponents W F 0 = F 0 1 - F 2 3 := rfl
  have m1 : antiSelfDualComponents W F 1 = F 0 2 - F 3 1 := rfl
  have m2 : antiSelfDualComponents W F 2 = F 0 3 - F 1 2 := rfl
  simp only [Fin.sum_univ_four, Fin.sum_univ_three, p0, p1, p2, m0, m1, m2]
  rw [hF 1 0, hF 2 0, hF 3 0, hF 2 1, hF 3 2, hd 0, hd 1, hd 2, hd 3, hF 3 1]
  simp only [norm_neg, norm_zero, norm_add_sq_real, norm_sub_sq_real, inner_neg_right, neg_neg]
  ring

theorem sum_factorNormSq_eq_norm_sq {r s : ℕ} (w : SelfDualTensor (InfinitesimalGaugeAlgebra r s)) : ∑ f, factorNormSq f w = ‖w‖ ^ 2 := by
  rw [piLp_norm_sq_eq_sum]
  simp only [factorNormSq, factorInner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [EuclideanSpace.norm_sq_eq]
  simp [sq]

theorem factorNormSq_nonneg {r s : ℕ} (f : GaugeFactor r s) (w : SelfDualTensor (InfinitesimalGaugeAlgebra r s)) : 0 ≤ factorNormSq f w := by
  have _e1 := @MonopoleEquations.iteratedCovariantDerivAlong.eq_1
  have _e2 := @MonopoleEquations.iteratedCovariantDerivAlong.eq_2
  have _e3 := @MonopoleEquations.LocalConfiguration.jetNormSq.eq_1
  unfold factorNormSq factorInner
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun α _ => ?_
  split_ifs
  · exact mul_self_nonneg _
  · exact le_rfl
end

end FieldStrengthEnergyBounds
end MonopoleEquations
