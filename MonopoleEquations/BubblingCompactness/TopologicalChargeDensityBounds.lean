import MonopoleEquations.BubblingCompactness.LocalConfigurationEnergy
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace AnnulusChargeEstimates

variable {r s : ℕ}

theorem bracket_skew (ξ η : InfinitesimalGaugeAlgebra r s) : InfinitesimalGaugeAlgebra.bracket η ξ = -InfinitesimalGaugeAlgebra.bracket ξ η := by
  simp only [InfinitesimalGaugeAlgebra.bracket, ContinuousLinearMap.coe_comp', Function.comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.flip_apply]
  rw [← map_neg]; congr 1; abel

theorem structureCoeff_skew (e : Frame) (i j k : Fin 4) (x : RealFourSpace) : e.structureCoeff j i k x = -e.structureCoeff i j k x := by
  unfold Frame.structureCoeff
  rw [VectorField.lieBracket_swap]
  simp

theorem fieldStrength_skew (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) (i j : Fin 4) :
    fieldStrength e A x j i = -fieldStrength e A x i j := by
  show _ - _ + _ - ∑ k, e.structureCoeff j i k x • A x k = -(_ - _ + _ - ∑ k, e.structureCoeff i j k x • A x k)
  simp only [structureCoeff_skew e i j, neg_smul, Finset.sum_neg_distrib, bracket_skew (A x i)]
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

theorem sum_topologicalChargeDensity (F : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s))) :
    ∑ f, topologicalChargeDensity f F = ‖selfDualComponents _ F‖ ^ 2 - ‖antiSelfDualComponents _ F‖ ^ 2 := by
  unfold topologicalChargeDensity
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (γ := GaugeFactor r s), Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, ← Finset.sum_sub_distrib]

theorem abs_topologicalChargeDensity_le (f : GaugeFactor r s) (F : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s))) :
    |topologicalChargeDensity f F| ≤ ‖selfDualComponents _ F‖ ^ 2 + ‖antiSelfDualComponents _ F‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, ← Finset.sum_add_distrib]
  unfold topologicalChargeDensity
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun a _ => ?_)
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, ← Finset.sum_add_distrib]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun α _ => ?_)
  split_ifs
  · rw [abs_le]; constructor <;> nlinarith [sq_nonneg (selfDualComponents _ F a α), sq_nonneg (antiSelfDualComponents _ F a α)]
  · simp; positivity

theorem norm_scaledMomentMap_le {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (P : QuaternionicRepresentation r s V)
    (τ : GaugeFactor r s → ℝ) (a : Fin 3) (v : V) :
    ‖P.scaledMomentMap τ v v a‖ ≤ ‖InfinitesimalGaugeAlgebra.couplingScale τ‖ * ‖P.polarizedMomentMap a‖ * ‖v‖ ^ 2 := by
  show ‖InfinitesimalGaugeAlgebra.couplingScale τ (P.polarizedMomentMap a v v)‖ ≤ _
  calc _ ≤ ‖InfinitesimalGaugeAlgebra.couplingScale τ‖ * ‖P.polarizedMomentMap a v v‖ := (InfinitesimalGaugeAlgebra.couplingScale τ).le_opNorm _
    _ ≤ ‖InfinitesimalGaugeAlgebra.couplingScale τ‖ * (‖P.polarizedMomentMap a‖ * ‖v‖ * ‖v‖) := by
        gcongr; exact (P.polarizedMomentMap a).le_opNorm₂ v v
    _ = _ := by ring

theorem det_eq_det_matrixEntry (O : RealFourSpace →L[ℝ] RealFourSpace) : O.det = (Matrix.of fun m i => matrixEntry O m i).det := by
  show LinearMap.det (O : RealFourSpace →ₗ[ℝ] RealFourSpace) = _
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis]
  congr 1

theorem abs_matrixEntry_le_norm (O : RealFourSpace →L[ℝ] RealFourSpace) (m i : Fin 4) : |matrixEntry O m i| ≤ ‖O‖ := by
  unfold matrixEntry
  calc |O (EuclideanSpace.single i 1) m| ≤ ‖O (EuclideanSpace.single i 1)‖ := by
        simpa using PiLp.norm_apply_le (O (EuclideanSpace.single i 1)) m
    _ ≤ ‖O‖ * ‖(EuclideanSpace.single i (1 : ℝ) : RealFourSpace)‖ := O.le_opNorm _
    _ = ‖O‖ := by simp

theorem abs_det_le (O : RealFourSpace →L[ℝ] RealFourSpace) : |O.det| ≤ 24 * ‖O‖ ^ 4 := by
  rw [det_eq_det_matrixEntry]
  have := Matrix.det_le (A := Matrix.of fun m i => matrixEntry O m i) (abv := AbsoluteValue.abs)
    (x := ‖O‖) (fun m i => by simpa using abs_matrixEntry_le_norm O m i)
  simpa [Nat.factorial] using this

theorem det_coframe_mul_det (e : Frame) (x : RealFourSpace) (h : (e x).IsInvertible) :
    (e.coframe x).det * (e x).det = 1 := by
  have : e.coframe x ∘L e x = ContinuousLinearMap.id ℝ RealFourSpace :=
    ContinuousLinearMap.IsInvertible.inverse_comp_self h
  have h2 : ((e.coframe x : RealFourSpace →ₗ[ℝ] RealFourSpace) ∘ₗ (e x : RealFourSpace →ₗ[ℝ] RealFourSpace)) = LinearMap.id := by
    exact LinearMap.ext fun v => by simpa using congrArg (fun f => f v) this
  show LinearMap.det (e.coframe x : RealFourSpace →ₗ[ℝ] RealFourSpace) * LinearMap.det (e x : RealFourSpace →ₗ[ℝ] RealFourSpace) = 1
  rw [← LinearMap.det_comp, h2, LinearMap.det_id]

end AnnulusChargeEstimates
end MonopoleEquations
