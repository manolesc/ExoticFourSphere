import MonopoleEquations.ConnectionsAndCurvature.TransgressionCurvatureContraction
import MonopoleEquations.ConnectionsAndCurvature.TransitionCovarianceAndDeformation
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace TransgressionLocalFormula
open _root_.MonopoleEquations.InfinitesimalGaugeAlgebra

variable {r s : ℕ}

section
variable {W W' W'' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W'] [NormedAddCommGroup W''] [InnerProductSpace ℝ W'']

theorem norm_toLp_le_of_forall_norm_le {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {c : ℝ}
    (hc : 0 ≤ c) (f : Fin 4 → W'') (w : CotangentTensor V) (h : ∀ j, ‖f j‖ ≤ c * ‖w j‖) :
    ‖(WithLp.toLp 2 f : CotangentTensor W'')‖ ≤ c * ‖w‖ := by
  have h2 : ‖(WithLp.toLp 2 f : CotangentTensor W'')‖ ^ 2 ≤ (c * ‖w‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← mul_pow]
    simpa using pow_le_pow_left₀ (norm_nonneg _) (h j) 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2

def componentwiseLeft (β : W →L[ℝ] W' →L[ℝ] W'') : CotangentTensor W →L[ℝ] W' →L[ℝ] CotangentTensor W'' :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun (w : CotangentTensor W) (v : W') => (WithLp.toLp 2 fun j => β (w j) v : CotangentTensor W''))
      (fun w₁ w₂ v => PiLp.ext fun j => by simp)
      (fun c w v => PiLp.ext fun j => by simp)
      (fun w v₁ v₂ => PiLp.ext fun j => by simp)
      (fun c w v => PiLp.ext fun j => by simp))
    ‖β‖ fun w v => by
      refine (norm_toLp_le_of_forall_norm_le (c := ‖β‖ * ‖v‖) (by positivity) _ w fun j => ?_).trans (le_of_eq (by ring))
      exact (β.le_opNorm₂ _ _).trans (le_of_eq (by ring))

def componentwiseRight (β : W →L[ℝ] W' →L[ℝ] W'') : W →L[ℝ] CotangentTensor W' →L[ℝ] CotangentTensor W'' :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun (u : W) (w : CotangentTensor W') => (WithLp.toLp 2 fun j => β u (w j) : CotangentTensor W''))
      (fun u₁ u₂ w => PiLp.ext fun j => by simp)
      (fun c u w => PiLp.ext fun j => by simp)
      (fun u w₁ w₂ => PiLp.ext fun j => by simp)
      (fun c u w => PiLp.ext fun j => by simp))
    ‖β‖ fun u w => by
      refine (norm_toLp_le_of_forall_norm_le (c := ‖β‖ * ‖u‖) (by positivity) _ w fun j => ?_).trans (le_of_eq (by ring))
      exact (β.le_opNorm₂ _ _).trans (le_of_eq (by ring))

@[simp] theorem componentwiseLeft_apply (β : W →L[ℝ] W' →L[ℝ] W'') (w : CotangentTensor W) (v : W') (j : Fin 4) :
    componentwiseLeft β w v j = β (w j) v := rfl
@[simp] theorem componentwiseRight_apply (β : W →L[ℝ] W' →L[ℝ] W'') (u : W) (w : CotangentTensor W') (j : Fin 4) :
    componentwiseRight β u w j = β u (w j) := rfl
end

def bracketTensor : CotangentTensor (InfinitesimalGaugeAlgebra r s) →L[ℝ] CotangentTensor (InfinitesimalGaugeAlgebra r s) →L[ℝ] CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s)) := componentwiseLeft (componentwiseRight InfinitesimalGaugeAlgebra.bracket)
@[simp] theorem bracketTensor_apply (u v : CotangentTensor (InfinitesimalGaugeAlgebra r s)) (k l : Fin 4) : bracketTensor u v k l = InfinitesimalGaugeAlgebra.bracket (u k) (v l) := rfl

def factorInnerTripleTensor (f : GaugeFactor r s) : CotangentTensor (InfinitesimalGaugeAlgebra r s) →L[ℝ] CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s)) →L[ℝ] CotangentTensor (CotangentTensor (CotangentTensor ℝ)) :=
  componentwiseLeft (componentwiseRight (componentwiseRight (factorInnerCLM f)))
@[simp] theorem factorInnerTripleTensor_apply (f : GaugeFactor r s) (u : CotangentTensor (InfinitesimalGaugeAlgebra r s)) (v : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s))) (j k l : Fin 4) :
    factorInnerTripleTensor f u v j k l = factorInner f (u j) (v k l) := factorInnerCLM_apply f _ _

def alternatingContractionToVector : CotangentTensor (CotangentTensor (CotangentTensor ℝ)) →L[ℝ] RealFourSpace :=
  piLpCLM fun i => ∑ j, ∑ k, ∑ l, alternatingSymbolFour i j k l • (piLpProj ℝ l ∘L piLpProj (CotangentTensor ℝ) k ∘L piLpProj (CotangentTensor (CotangentTensor ℝ)) j)
@[simp] theorem alternatingContraction_apply (t : CotangentTensor (CotangentTensor (CotangentTensor ℝ))) (i : Fin 4) :
    alternatingContractionToVector t i = ∑ j, ∑ k, ∑ l, alternatingSymbolFour i j k l * t j k l := by
  simp [alternatingContractionToVector, piLpCLM_apply]

theorem bracket_bracket_eq_add (a u v : InfinitesimalGaugeAlgebra r s) : bracket a (bracket u v) = bracket (bracket a u) v + bracket u (bracket a v) := by
  apply toGaugeAlgebra_injective; simp only [map_add, toGaugeAlgebra_bracket]; noncomm_ring

theorem sum_skew_mul_alternatingSymbolFour_contraction (Y : Fin 4 → Fin 4 → ℝ) (t : Fin 4 → Fin 4 → Fin 4 → ℝ) (i' : Fin 4) :
    ∑ m, (Y i' m - Y m i') * ∑ j, ∑ k, ∑ l, alternatingSymbolFour m j k l * t j k l =
    ∑ j, ∑ k, ∑ l, alternatingSymbolFour i' j k l * ∑ m, ((Y l m - Y m l) * t j k m + (Y k m - Y m k) * t j m l +
      (Y j m - Y m j) * t m k l) := by
  fin_cases i' <;> simp [Fin.sum_univ_four, alternatingSymbolFour] <;> ring

theorem isParallel_alternatingContraction (e : Frame) (U : Set RealFourSpace) :
    IsParallel e U ((((0 : Connection ℝ).cotangentTensor e).cotangentTensor e).cotangentTensor e) ((0 : Connection ℝ).cotangentTensor e) (fun _ => alternatingContractionToVector) := by
  refine ⟨contDiffOn_const, fun x _ i => ?_⟩
  have hd : e.directionalDeriv i (fun _ : RealFourSpace => (alternatingContractionToVector : CotangentTensor (CotangentTensor (CotangentTensor ℝ)) →L[ℝ] RealFourSpace)) x = 0 := by
    simp [Frame.directionalDeriv]
  rw [hd, zero_add]
  refine ContinuousLinearMap.ext fun t => PiLp.ext fun i' => ?_
  have hX : ∀ p q, e.connectionCoeff i p q x = e.connectionCoeff i p q x / 2 - e.connectionCoeff i q p x / 2 := fun p q => by
    rw [e.connectionCoeff_swap_right i p q x]; ring
  have key := sum_skew_mul_alternatingSymbolFour_contraction (fun p q => e.connectionCoeff i p q x / 2) (fun j k l => t j k l) i'
  simp only [← hX] at key
  simp only [ContinuousLinearMap.comp_apply, Connection.cotangentTensor_apply, alternatingContraction_apply, Pi.zero_apply,
    ContinuousLinearMap.zero_apply, zero_sub, PiLp.sub_apply, WithLp.ofLp_sum, Finset.sum_apply,
    smul_eq_mul, WithLp.ofLp_smul, Pi.smul_apply]
  rw [key, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Finset.sum_add_distrib, mul_add]
  ring

theorem isParallelBilinear_bracketTensor (U : Set RealFourSpace) (A : GaugePotential r s) (e : Frame) :
    IsParallelBilinear U ((adjointConnection A).cotangentTensor e) ((adjointConnection A).cotangentTensor e) (((adjointConnection A).cotangentTensor e).cotangentTensor e) bracketTensor := by
  intro x _ i u v
  refine PiLp.ext fun k => PiLp.ext fun l => ?_
  simp only [Connection.cotangentTensor_apply, bracketTensor_apply, adjointConnection, PiLp.add_apply, PiLp.sub_apply, WithLp.ofLp_sum,
    Finset.sum_apply, PiLp.smul_apply, map_sub, map_sum, map_smul, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.coe_sum', ContinuousLinearMap.smul_apply]
  rw [bracket_bracket_eq_add]; abel

theorem isParallelBilinear_factorInnerTripleTensor (f : GaugeFactor r s) (U : Set RealFourSpace) (A : GaugePotential r s) (e : Frame) :
    IsParallelBilinear U ((adjointConnection A).cotangentTensor e) (((adjointConnection A).cotangentTensor e).cotangentTensor e) ((((0 : Connection ℝ).cotangentTensor e).cotangentTensor e).cotangentTensor e) (factorInnerTripleTensor f) := by
  intro x _ i u v
  refine PiLp.ext fun j => PiLp.ext fun k => PiLp.ext fun l => ?_
  simp only [Connection.cotangentTensor_apply, factorInnerTripleTensor_apply, adjointConnection, PiLp.add_apply, PiLp.sub_apply, WithLp.ofLp_sum,
    Finset.sum_apply, PiLp.smul_apply, Pi.zero_apply, ContinuousLinearMap.zero_apply, smul_eq_mul,
    factorInner_sub_left, factorInner_sub_right, factorInner_sum_smul_left, factorInner_sum_smul_right]
  rw [factorInner_bracket_left, factorInner_bracket_right_swap]; ring

end TransgressionLocalFormula
end MonopoleEquations
