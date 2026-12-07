import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
import MonopoleEquations.WeightedAnalysis.MollifiersAndCoercivity
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace FirstOrderOperatorEstimates
open WeightedPuncturedPlane

variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W']

theorem adjoint_apply_apply_eq_ite (γ : Fin 2 → W →L[ℝ] W') (γs : Fin 2 → W' →L[ℝ] W)
    (horth : ∀ i j, γs i ∘L γ j = if i = j then 1 else 0) (i j : Fin 2) (v : W) :
    γs i (γ j v) = if i = j then v else 0 := by
  have := congrArg (fun T => T v) (horth i j)
  by_cases h : i = j
  · simp only [ContinuousLinearMap.comp_apply, h, if_true] at this ⊢; simpa using this
  · simp only [ContinuousLinearMap.comp_apply, h, if_false] at this ⊢; simpa using this

theorem inner_apply_apply_eq_ite (γ : Fin 2 → W →L[ℝ] W') (γs : Fin 2 → W' →L[ℝ] W)
    (hadj : ∀ i, IsAdjointPair (γ i) (γs i)) (horth : ∀ i j, γs i ∘L γ j = if i = j then 1 else 0)
    (i j : Fin 2) (v w : W) : ⟪γ i v, γ j w⟫ = if i = j then ⟪v, w⟫ else 0 := by
  rw [hadj i v (γ j w), adjoint_apply_apply_eq_ite γ γs horth i j w]
  split_ifs <;> simp

theorem isOrthonormalAnticommuting_of_adjoint_comp_eq_ite (γ : Fin 2 → W →L[ℝ] W') (γs : Fin 2 → W' →L[ℝ] W)
    (hadj : ∀ i, IsAdjointPair (γ i) (γs i)) (horth : ∀ i j, γs i ∘L γ j = if i = j then 1 else 0) :
    IsOrthonormalAnticommuting γ := by
  intro i j v w
  rw [inner_apply_apply_eq_ite γ γs hadj horth i j v w, inner_apply_apply_eq_ite γ γs hadj horth j i v w]
  by_cases h : i = j
  · subst h; simp only [if_true]; rw [real_inner_comm w v]; ring
  · simp [h, Ne.symm h]

theorem norm_adjoint_sq_add_norm_adjoint_sq_le (γ : Fin 2 → W →L[ℝ] W') (γs : Fin 2 → W' →L[ℝ] W)
    (hadj : ∀ i, IsAdjointPair (γ i) (γs i)) (horth : ∀ i j, γs i ∘L γ j = if i = j then 1 else 0)
    (τ : W') : ‖γs 0 τ‖ ^ 2 + ‖γs 1 τ‖ ^ 2 ≤ ‖τ‖ ^ 2 := by
  have h1 : ⟪τ, γ 0 (γs 0 τ)⟫ = ‖γs 0 τ‖ ^ 2 := by
    rw [real_inner_comm, hadj 0 _ τ, real_inner_self_eq_norm_sq]
  have h2 : ⟪τ, γ 1 (γs 1 τ)⟫ = ‖γs 1 τ‖ ^ 2 := by
    rw [real_inner_comm, hadj 1 _ τ, real_inner_self_eq_norm_sq]
  have h00 := inner_apply_apply_eq_ite γ γs hadj horth 0 0 (γs 0 τ) (γs 0 τ)
  have h11 := inner_apply_apply_eq_ite γ γs hadj horth 1 1 (γs 1 τ) (γs 1 τ)
  have h01 := inner_apply_apply_eq_ite γ γs hadj horth 0 1 (γs 0 τ) (γs 1 τ)
  rw [if_pos rfl, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h00 h11
  rw [if_neg (by decide)] at h01
  have key : 0 ≤ ‖τ - (γ 0 (γs 0 τ) + γ 1 (γs 1 τ))‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, norm_add_sq_real, inner_add_right, h1, h2, h00, h11, h01] at key
  linarith

theorem norm_smul_adjoint_add_smul_adjoint_le (γ : Fin 2 → W →L[ℝ] W') (γs : Fin 2 → W' →L[ℝ] W)
    (hadj : ∀ i, IsAdjointPair (γ i) (γs i)) (horth : ∀ i j, γs i ∘L γ j = if i = j then 1 else 0)
    (x y : ℝ) (hxy : x ^ 2 + y ^ 2 = 1) (τ : W') : ‖x • γs 0 τ + y • γs 1 τ‖ ≤ ‖τ‖ := by
  have hb := norm_adjoint_sq_add_norm_adjoint_sq_le γ γs hadj horth τ
  have h1 := norm_add_le (x • γs 0 τ) (y • γs 1 τ)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at h1
  have hx : |x| ^ 2 = x ^ 2 := sq_abs x
  have hy : |y| ^ 2 = y ^ 2 := sq_abs y
  have hn := norm_nonneg (x • γs 0 τ + y • γs 1 τ)
  have h2 : ‖x • γs 0 τ + y • γs 1 τ‖ ^ 2 ≤ (|x| * ‖γs 0 τ‖ + |y| * ‖γs 1 τ‖) ^ 2 :=
    pow_le_pow_left₀ hn h1 2
  have h3 : (|x| * ‖γs 0 τ‖ + |y| * ‖γs 1 τ‖) ^ 2 ≤ ‖γs 0 τ‖ ^ 2 + ‖γs 1 τ‖ ^ 2 := by
    nlinarith [sq_nonneg (|x| * ‖γs 1 τ‖ - |y| * ‖γs 0 τ‖)]
  nlinarith [norm_nonneg τ]

end FirstOrderOperatorEstimates
end MonopoleEquations
