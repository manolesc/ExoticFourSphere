import MonopoleEquations.BubblingCompactness.GaugeConvergenceStatements
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace EnergyAtomQuantization

variable {r s : ℕ}

theorem bracket_swap (ξ η : InfinitesimalGaugeAlgebra r s) : InfinitesimalGaugeAlgebra.bracket η ξ = -InfinitesimalGaugeAlgebra.bracket ξ η := by
  simp only [InfinitesimalGaugeAlgebra.bracket, ContinuousLinearMap.coe_comp', Function.comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.flip_apply]
  rw [← map_neg]; congr 1; abel

theorem structureCoeff_swap (e : Frame) (i j k : Fin 4) (x : RealFourSpace) : e.structureCoeff j i k x = -e.structureCoeff i j k x := by
  unfold Frame.structureCoeff
  rw [VectorField.lieBracket_swap]
  simp

theorem fieldStrength_swap (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) (i j : Fin 4) :
    fieldStrength e A x j i = -fieldStrength e A x i j := by
  show _ - _ + _ - ∑ k, e.structureCoeff j i k x • A x k = -(_ - _ + _ - ∑ k, e.structureCoeff i j k x • A x k)
  simp only [structureCoeff_swap e i j, neg_smul, Finset.sum_neg_distrib, bracket_swap (A x i)]
  abel

theorem sum_norm_sq_eq_selfDualPart_add_antiSelfDualPart (F : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s))) (hF : ∀ i j, F j i = -F i j) :
    ∑ i, ∑ j, ‖F i j‖ ^ 2 = ‖selfDualComponents _ F‖ ^ 2 + ‖antiSelfDualComponents _ F‖ ^ 2 := by
  have h0 : ∀ i, F i i = 0 := fun i => by
    have := hF i i; have h2 : (2 : ℝ) • F i i = 0 := by rw [two_smul]; nth_rw 1 [this]; abel
    exact (smul_eq_zero.1 h2).resolve_left (by norm_num)
  have hn : ∀ i j, ‖F j i‖ = ‖F i j‖ := fun i j => by rw [hF, norm_neg]
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  simp only [Fin.sum_univ_four, selfDualComponents, antiSelfDualComponents, piLpCLM_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, cotangentTensorEntry,
    ContinuousLinearMap.coe_comp', Function.comp_apply, piLpProj_apply]
  simp only [Fin.sum_univ_three, piLpCLM_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.coe_comp', Function.comp_apply, piLpProj_apply]
  have p : ∀ u v : InfinitesimalGaugeAlgebra r s, ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := fun u v => by
    rw [norm_add_sq_real, norm_sub_sq_real]; ring
  have h1 := p (F 0 1) (F 2 3); have h2 := p (F 0 2) (F 3 1); have h3 := p (F 0 3) (F 1 2)
  simp only [h0, norm_zero, hn 0 1, hn 0 2, hn 0 3, hn 1 2, hn 2 3, hn 1 3] at h1 h2 h3 ⊢
  linarith

theorem factorInner_self_nonneg (f : GaugeFactor r s) (ξ : InfinitesimalGaugeAlgebra r s) : 0 ≤ factorInner f ξ ξ := by
  unfold factorInner
  refine Finset.sum_nonneg fun α _ => ?_
  split_ifs
  · exact mul_self_nonneg _
  · exact le_rfl

theorem sum_factorInner_self (ξ : InfinitesimalGaugeAlgebra r s) : ∑ f, factorInner f ξ ξ = ‖ξ‖ ^ 2 := by
  unfold factorInner
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [sq]

theorem factorNormSq_nonneg (f : GaugeFactor r s) (w : SelfDualTensor (InfinitesimalGaugeAlgebra r s)) : 0 ≤ factorNormSq f w :=
  Finset.sum_nonneg fun a _ => factorInner_self_nonneg f (w a)

theorem sum_factorNormSq (w : SelfDualTensor (InfinitesimalGaugeAlgebra r s)) : ∑ f, factorNormSq f w = ‖w‖ ^ 2 := by
  unfold factorNormSq
  rw [Finset.sum_comm, PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun a _ => sum_factorInner_self (w a)

theorem factorNormSq_le_norm_sq (f : GaugeFactor r s) (w : SelfDualTensor (InfinitesimalGaugeAlgebra r s)) : factorNormSq f w ≤ ‖w‖ ^ 2 := by
  rw [← sum_factorNormSq]
  exact Finset.single_le_sum (f := fun f => factorNormSq f w) (fun f _ => factorNormSq_nonneg f w)
    (Finset.mem_univ f)

theorem sum_norm_sq_fieldStrength_eq_sum_factorNormSq (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) :
    ∑ i, ∑ j, ‖fieldStrength e A x i j‖ ^ 2 =
      ∑ f, (factorNormSq f (selfDualFieldStrength e A x) + factorNormSq f (antiSelfDualFieldStrength e A x)) := by
  rw [sum_norm_sq_eq_selfDualPart_add_antiSelfDualPart _ (fieldStrength_swap e A x), Finset.sum_add_distrib, sum_factorNormSq, sum_factorNormSq]
  rfl

theorem factorNormSq_selfDualFieldStrength_le (f : GaugeFactor r s) (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) :
    factorNormSq f (selfDualFieldStrength e A x) ≤ ∑ i, ∑ j, ‖fieldStrength e A x i j‖ ^ 2 := by
  rw [sum_norm_sq_eq_selfDualPart_add_antiSelfDualPart _ (fieldStrength_swap e A x)]
  have := factorNormSq_le_norm_sq f (selfDualFieldStrength e A x)
  have : 0 ≤ ‖antiSelfDualComponents _ (fieldStrength e A x)‖ ^ 2 := by positivity
  unfold selfDualFieldStrength at *; linarith

theorem factorNormSq_antiSelfDualFieldStrength_le (f : GaugeFactor r s) (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) :
    factorNormSq f (antiSelfDualFieldStrength e A x) ≤ ∑ i, ∑ j, ‖fieldStrength e A x i j‖ ^ 2 := by
  rw [sum_norm_sq_eq_selfDualPart_add_antiSelfDualPart _ (fieldStrength_swap e A x)]
  have := factorNormSq_le_norm_sq f (antiSelfDualFieldStrength e A x)
  have : 0 ≤ ‖selfDualComponents _ (fieldStrength e A x)‖ ^ 2 := by positivity
  unfold antiSelfDualFieldStrength at *; linarith

theorem topologicalChargeDensity_eq_sub [Fact TopologicalChargeDensityFormulas] (f : GaugeFactor r s) (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) :
    topologicalChargeDensity f (fieldStrength e A x) = factorNormSq f (selfDualFieldStrength e A x) - factorNormSq f (antiSelfDualFieldStrength e A x) :=
  (@Fact.out TopologicalChargeDensityFormulas _ _ _ f (fieldStrength e A x) (fieldStrength_swap e A x)).1

theorem norm_sq_fieldStrength_le_sum (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) (i j : Fin 4) :
    ‖fieldStrength e A x i j‖ ^ 2 ≤ ∑ i, ∑ j, ‖fieldStrength e A x i j‖ ^ 2 := by
  have h1 : ‖fieldStrength e A x i j‖ ^ 2 ≤ ∑ j, ‖fieldStrength e A x i j‖ ^ 2 :=
    Finset.single_le_sum (f := fun j => ‖fieldStrength e A x i j‖ ^ 2) (fun _ _ => by positivity)
      (Finset.mem_univ j)
  exact h1.trans (Finset.single_le_sum (f := fun i => ∑ j, ‖fieldStrength e A x i j‖ ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ i))

end EnergyAtomQuantization
end MonopoleEquations
